import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s28364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 917515) (lf 57349) (lf 57349)) (node (lf 129205167022243) (lf 14630649946) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027399367) (lf 7896107289032050409536) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 7969687075554907602964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 105562176880704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 9150638988642703196188) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 8634112172065223917654) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089087) (lf 7305703371390492999706) (lf 2089087) (lf 2089087))) (node (node (lf 954862087049461892) (lf 10469900316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 1117015860944044072) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882133) (lf 90170288537626) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 8781623061066245931070) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880453079196) (lf 139650191573046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6644359235) (lf 8043645206227906461748) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 111063962566726) (lf 7181475939) (lf 7181475939)) (lf 3506539))) (node (node (node (lf 1204363) (lf 1144000076588236828) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 136355146301546) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 9371954901322555981888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712696983726) (lf 7969741118750436147220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1433759) (lf 1144030862645379156) (lf 1433759) (lf 1433759)) (node (lf 101716973740181) (lf 918833285130780712) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698586323) (lf 1144037459111051360) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 15704342568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532077) (lf 9150395803058917769260) (lf 1532077) (lf 1532077)) (node (lf 136903762043081) (lf 114359947362336) (lf 136903762043081) (lf 136903762043081)) (lf 3244351)) (node (node (lf 15235080355) (lf 117660629778496) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 9371954894725486215220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 7969660049559096819724) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 864785695515344940) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 8634112164368642523208) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 1116994970222805032) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522401300) (lf 101164465455116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195157) (lf 7010528451209908797478) (lf 3195157) (lf 3195157))) (node (node (lf 10805813397) (lf 128654404042796) (lf 10805813397) (lf 10805813397)) (node (lf 140200686117051) (lf 9371810775139363586092) (lf 140200686117051) (lf 140200686117051)) (node (lf 14698569883) (lf 108862791794726) (lf 14698569883) (lf 14698569883)) (lf 3440973)) (node (node (lf 810742502000967812) (lf 128656283091016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 7305631306099873546252) (lf 15504007335) (lf 15504007335)) (lf 12080701492))) (node (node (node (lf 1400971) (lf 963870384875814966) (lf 1400971) (lf 1400971)) (node (lf 62125695639569) (lf 864776897878818844) (lf 62125695639569) (lf 62125695639569)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 7969885235038023893014) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1144050654123114616) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 954875276826345512) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 108861583835156) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244321) (lf 7674737340853250474026) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 12080513076) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 17114521759) (lf 118759067680816) (lf 17114521759) (lf 17114521759)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 126458065109076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 900822187572265018) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16644882632) (lf 7231952416195958210572) (lf 16644882632) (lf 16644882632)) (lf 14228217940)))) (node (node (node (node (lf 155659) (lf 16644137080) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 126458870415456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564335817) (lf 8043735284817523802176) (lf 14564335817) (lf 14564335817)) (node (lf 69826572574823) (lf 6789122476433113088020) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 963880280480464968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 837764092583575592) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 1008926170815397978) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718399) (lf 7969822186842263846938) (lf 17114718399) (lf 17114718399))) (node (node (lf 10256777031044682629126) (lf 12080021544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 128650377510952) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 101165404979226) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 7896107282434980642868) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 118760812511306) (lf 15369789635) (lf 15369789635)) (lf 3441009))) (node (node (node (lf 1597587) (lf 98965375057960) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 139654620758136) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1144019866925006912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 7674611227969055965204) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187857) (lf 1144031962157006934) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 98963563118632) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1144039658134306916) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 1581213) (lf 819749697698054188) (lf 1581213) (lf 1581213)) (node (lf 136904298930377) (lf 96768029491236) (lf 136904298930377) (lf 136904298930377)) (lf 3178821)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 9372062981116543303732) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 6051225687487578062860) (lf 125909316706469) (lf 125909316706469)) (lf 94567060045835))) (node (node (node (lf 319495) (lf 94567329038380) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 6862999529118679597084) (lf 16040468655) (lf 16040468655)) (node (lf 114362968260748) (lf 9371999941716876279880) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 6272586621870053474326) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1008911876090232872) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 114358605185036) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 7896161321232462676012) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101288655) (lf 96768432144426) (lf 15101288655) (lf 15101288655)) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 116561923440716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8634085132875273601078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7010501415318493364236) (lf 15503777959) (lf 15503777959)) (lf 12214951990))) (node (node (node (lf 80999653353768227677749252) (lf 1144014369970962486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 7822338307344378200092) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 1035944470044786772) (lf 16040714439) (lf 16040714439)) (node (lf 17114783959) (lf 6789122479731647971354) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 1008922871206674472) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384919) (lf 130851816718356) (lf 14564384919) (lf 14564384919)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575585) (lf 1116987273641852972) (lf 12953575585) (lf 12953575585)) (node (lf 1144037465285836958) (lf 114361557975096) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3375461)) (node (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 7896161328929044070458) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 8781478918390379118604) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 14630838362)))) (node (node (node (node (lf 1106053) (lf 85764591550475) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 8043744292016778559552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 7969714097152671875092) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433745) (lf 112159515082828) (lf 1433745) (lf 1433745)) (node (lf 31339638464533) (lf 1026915279751708712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1026943867859796064) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040481) (lf 7969822190140798730272) (lf 1040481) (lf 1040481))) (node (node (lf 819742003734659206) (lf 13422362664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325099) (lf 6715425585324827770924) (lf 12819325099) (lf 12819325099)) (node (lf 103972048137830297584173128) (lf 114359544709146) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3359031)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 954862084565925940) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3473779))) (node (node (node (lf 2483134469) (lf 125353386082344) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 954848888546983964) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8265105225299742343240) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 7969786154746709934100) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 1144034161180262490) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1026920777309929512) (lf 34638441930791) (lf 34638441930791)) (node (lf 8043744303020015894674) (lf 81373255860236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260685) (lf 7010591500505180471332) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 109962706092076) (lf 18143888187405) (lf 18143888187405)) (node (lf 864793395117523100) (lf 8412553061706957799468) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1117015867454570696) (lf 108862657576996) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260743)) (node (node (lf 55528894308389) (lf 139650862661696) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 7010456379322219577356) (lf 56631493189671) (lf 56631493189671)) (lf 10469212171))) (node (node (node (lf 1630343) (lf 837768496066019380) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 810733702350274588) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 8265105227498765598796) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 6272631657866327261206) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 1117021358502264843) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 1116998268757737512) (lf 105015642841239) (lf 105015642841239)) (node (lf 117112082825364) (lf 87970862596116) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 6789194546121779052586) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 112162266251316) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 9371900847131911159852) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101255839) (lf 118758665027626) (lf 15101255839) (lf 15101255839)) (lf 3539285)) (node (node (lf 56628540153895) (lf 126457528238156) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 1144014369366868022) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999717) (lf 6272640659568023879692) (lf 16711999717) (lf 16711999717)) (lf 12885426187))) (node (node (node (lf 81000834017453136196747268) (lf 102263641997370) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105564995944592) (lf 954848890426392604) (lf 105564995944592) (lf 105564995944592)) (node (lf 62127843434569) (lf 1144030862041284692) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 7969714100451206758426) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 1144030862041055272) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134471) (lf 91269531746326) (lf 14430134471) (lf 14430134471)) (node (lf 3457321) (lf 7969849224932702535736) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209168) (lf 117659958689846) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953526449) (lf 819754095744565300) (lf 12953526449) (lf 12953526449)) (node (lf 6510288929) (lf 114361960628286) (lf 6510288929) (lf 6510288929)) (lf 3539301)) (node (node (lf 10920724719606218145828) (lf 126458199326806) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933703852103) (lf 8412679170193105797178) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962059) (lf 6051207677487115059220) (lf 131407411962059) (lf 131407411962059)) (lf 15033171979)))) (node (node (node (node (lf 1597573) (lf 85769423388683) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 15435956326) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 8412724209487914467392) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695883) (lf 116555749425163) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1144008871808172072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (node (lf 991297) (lf 7305658340891777351716) (lf 991297) (lf 991297))) (node (node (lf 50031738724379) (lf 14630469672) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 7896017206044386557996) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 96767761055776) (lf 123709622509781) (lf 123709622509781)) (lf 3440955)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 9150566944242804670516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 9329049640) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 85769423487004) (lf 3154468903) (lf 3154468903)) (node (lf 1495237412451287052) (lf 9371909869724328706120) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 7453367392674450538516) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 123154362925152) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 864793387331960872) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 90169349013516) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7969849213937586257956) (lf 3244303) (lf 3244303))) (node (node (lf 10805813403) (lf 119858310889516) (lf 10805813403) (lf 10805813403)) (node (lf 69823350956087) (lf 8412580083304722071596) (lf 69823350956087) (lf 69823350956087)) (node (lf 190221619183642) (lf 93469628776486) (lf 190221619183642) (lf 190221619183642)) (lf 3457353)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400238163494748198) (lf 6051252709085342334988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1138728))) (node (node (node (lf 352267) (lf 98963563118603) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 8412553052910864777244) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 1026932872743518284) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7010528442413815775254) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 139647037456496) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 963880277192015912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 96766955749396) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473693) (lf 8781478934883053535274) (lf 3473693) (lf 3473693))) (node (node (lf 1319071) (lf 123157382692916) (lf 1319071) (lf 1319071)) (node (lf 9371810785588751548574) (lf 8412724198492798189612) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14698602655) (lf 107763951239216) (lf 14698602655) (lf 14698602655)) (lf 3359067)) (node (node (lf 100617059360931) (lf 117661971955796) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 8265006138411358617658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136354878750920) (lf 7969759128750899150860) (lf 136354878750920) (lf 136354878750920)) (lf 13691314252))) (node (node (node (lf 112711552835717) (lf 900825487650652224) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 8412724221582542372950) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130777) (lf 6493992588950267789338) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136283269) (lf 123155772080156) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 1026943867054456872) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076770979996205891734) (lf 108861718052886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375405) (lf 7969885253729721565240) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 8633913994989921583156) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709622460577) (lf 111063828348996) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 90067113590792198824411146) (lf 139652339056726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1026922977138868282) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139978) (lf 6789095454835348815892) (lf 130857656139978) (lf 130857656139978)) (lf 15301959780))))) (node (node (node (node (node (lf 90117) (lf 1138800) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 136354072559706) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 900825486107148352) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 8781343814799604269076) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 105560632983563) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 1116978477548830748) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 1035945569556414550) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783983) (lf 7969786158045244817434) (lf 17114783983) (lf 17114783983))) (node (node (lf 7822230220957683957892) (lf 136349911810076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261814) (lf 125351842578472) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 91269800181786) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309873) (lf 7969930297422576746566) (lf 3309873) (lf 3309873))) (node (node (lf 8265006124671624773776) (lf 105565599039546) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 8265006135112823734324) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 114362497499206) (lf 7181492323) (lf 7181492323)) (lf 3539307))) (node (node (node (lf 1335435) (lf 94567060045864) (lf 1335435) (lf 1335435)) (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 1026926275673751616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 6494019607249497178132) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 117656804786262) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 963869282075574312) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916739) (lf 9372063005305799114848) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 917544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532061) (lf 9371756731943835041836) (lf 1532061) (lf 1532061)) (node (lf 123709622493385) (lf 118757993938976) (lf 123709622493385) (lf 123709622493385)) (lf 3309887)) (node (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 1026919678603984948) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848296484) (lf 8781316788803793485836) (lf 195719848296484) (lf 195719848296484)) (lf 3416479))) (node (node (node (lf 882795696851353733) (lf 1053936879865249836) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 1035937872975020104) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7969930269934786052116) (lf 2023651) (lf 2023651))) (node (node (lf 936845490254913676) (lf 125351842578443) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957927) (lf 954868679756480552) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 107761535320076) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 7453250308979743342630) (lf 3227925) (lf 3227925))) (node (node (lf 10805813389) (lf 11543642156) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372719) (lf 7822320301741961707564) (lf 106115691372719) (lf 106115691372719)) (node (lf 14698504347) (lf 111061815083046) (lf 14698504347) (lf 14698504347)) (lf 3457357)) (node (node (lf 1026919682631049378) (lf 13422690376) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 954863184077553718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 7674566187574735667212) (lf 16040911047) (lf 16040911047)) (lf 12080734260))) (node (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 9150449837458353291292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1695947) (lf 9371954912317672259668) (lf 1695947) (lf 1695947)) (node (lf 16712130775) (lf 6051252716781923729434) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 1026932871938015272) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 111060607123476) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277089) (lf 7010591507102250238000) (lf 3277089) (lf 3277089))) (node (node (lf 1302679) (lf 136351522422836) (lf 1302679) (lf 1302679)) (node (lf 35738356162593) (lf 8634103141776224976940) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465285902542) (lf 104465953177656) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3539291)) (node (node (lf 1035927981061849222) (lf 128657088397396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 9150485882748046737466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644866248) (lf 7453313345080875483148) (lf 16644866248) (lf 16644866248)) (lf 14362402902)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 8633913991695749628042) (lf 128657893703776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 972891882211819716) (lf 8265096213702441074752) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856897103) (lf 7010483405318030360596) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 981894678989979720) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 864785690750451752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8265082710607389065360) (lf 9150593986731289870426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140204243271870) (lf 7305766421785276301338) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 12214255656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 1117021358502264872) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 104463939911706) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 900818889037381684) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 118761215164496) (lf 15369789603) (lf 15369789603)) (lf 3482023))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 774704900767809564) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 9372062987713613070400) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 7969759133148945661972) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731789) (lf 119854284357643) (lf 2214731789) (lf 2214731789)) (node (lf 12148056213) (lf 1144013269854748712) (lf 12148056213) (lf 12148056213)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 100067101294636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482925) (lf 9371765739143089799212) (lf 1482925) (lf 1482925)) (node (lf 1008925627905638600) (lf 101166076067876) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3227973)) (node (node (lf 55528357404707) (lf 128655746220096) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311491) (lf 7379535399074901999670) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 6125012663782550487052) (lf 15369543845) (lf 15369543845)) (lf 117656804573195))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 7084360458003596869660) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 1144024264971518024) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 6493947550754970746902) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 1144039659006836836) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1026926274868150312) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551708356) (lf 118756651761676) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 8412670155297269645356) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603739) (lf 101166478721066) (lf 17114603739) (lf 17114603739)) (lf 3424597)) (node (node (lf 1026919682631049348) (lf 117661435084876) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167501956) (lf 1008906379606097974) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 7231862344203410636812) (lf 131407143526599) (lf 131407143526599)) (lf 12482723851))) (node (node (node (lf 81000833945388945089052676) (lf 864793392096739386) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 7896161312436369653788) (lf 97318457409680) (lf 97318457409680)) (node (lf 1958095) (lf 1053958868554301524) (lf 1958095) (lf 1958095)) (node (lf 17114783927) (lf 7010483408616565243930) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182836931262867980292) (lf 102265050841116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 1026937269984591912) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 84672461881366) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309863) (lf 7969885249331675054128) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 109963377180726) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 1144008871808729132) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465017401502) (lf 118759604551736) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3391845)) (node (node (lf 31338833174565) (lf 119861129461846) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8412670162993851039802) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098538) (lf 7231979437793722482700) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14630469643)))) (node (node (node (node (lf 1138821) (lf 819740897712504843) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 15301738596) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 8634040102376557953088) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 8781370836397368541204) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 1117004865827602443) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 1053936877918584872) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 1040449) (lf 7969849211738563002400) (lf 1040449) (lf 1040449))) (node (node (lf 963857191810515078) (lf 13690830888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325083) (lf 6862999537914772619308) (lf 12819325083) (lf 12819325083)) (node (lf 12691792317210438565960) (lf 118757591285786) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3408183)) (node (node (lf 6644097059) (lf 126456320278586) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 963869283820683316) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 1008892084880736284) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 8486466154184659615816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 7305739396888977145876) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1144034161448697946) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1053942375476805672) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 7231952429390097743908) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 112161729380396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 111061680865316) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342663)) (node (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 8043645207327418089526) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231)) (lf 10470121500))) (node (node (node (lf 1138699) (lf 864790093830291508) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 9150395794262824747036) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 963882477960216652) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 6493992586751244533782) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 1144019866924613672) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551593620) (lf 90169885884436) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244315) (lf 7010555475006696325162) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 8265105209906579554348) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603727) (lf 130853293113386) (lf 17114603727) (lf 17114603727)) (lf 3359063)) (node (node (lf 56628540203047) (lf 13691125836) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 7379562422871689527354) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023753) (lf 6789167508031340363788) (lf 15504023753) (lf 15504023753)) (lf 12886040640))) (node (node (node (lf 112709673787525) (lf 102262098051083) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 8043744272225569259548) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 9372062998708729348180) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 8781370839695903424538) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 981902372551442472) (lf 66524279119913) (lf 66524279119913)) (node (lf 14430134423) (lf 96767089967126) (lf 14430134423) (lf 14430134423)) (node (lf 3522857) (lf 8781505964177399201848) (lf 3522857) (lf 3522857))) (node (node (lf 123705863954589) (lf 119858981978166) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526433) (lf 7084387492795500675124) (lf 12953526433) (lf 12953526433)) (node (lf 15101272273) (lf 118760007204926) (lf 15101272273) (lf 15101272273)) (lf 3359079)) (node (node (lf 1333096279248805924) (lf 128657222615126) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 48933703852101) (lf 963872582355566650) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 6051225691885624573972) (lf 131407411962027) (lf 131407411962027)) (lf 15033524320)))) (node (node (node (node (lf 1204359) (lf 85771236016156) (lf 1204359) (lf 1204359)) (node (lf 1351104630041640972) (lf 136354877866086) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 8634085138372831739968) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452495) (lf 7305649324896429572116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302663) (lf 116557561593940) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 819754091852234792) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839151171) (lf 1053965465624068192) (lf 5839151171) (lf 5839151171)) (node (lf 925793) (lf 7969741127546529169444) (lf 925793) (lf 925793))) (node (node (lf 50031738707987) (lf 15033172008) (lf 50031738707987) (lf 50031738707987)) (node (lf 855786745484361882) (lf 8043591158634331406380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311441764553) (lf 101165807632416) (lf 119311441764553) (lf 119311441764553)) (lf 3473723)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 8412724202890844700724) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542276) (lf 7305577262904345001996) (lf 195719848542276) (lf 195719848542276)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 6641602571436743295004) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920055308) (lf 981894677446475848) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 7674728321559367811092) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 123152819290123) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 954865381221548072) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531272257522516036) (lf 91268860657676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260687) (lf 7674728330355460833316) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 123156845821996) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 8633941012189639344172) (lf 69823216705591) (lf 69823216705591)) (node (lf 190221619118106) (lf 96768163708966) (lf 190221619118106) (lf 190221619118106)) (lf 3490121)) (node (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 900819988549009462) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 6272613637970259607564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 11543830572))) (node (node (node (lf 614411) (lf 98965375549492) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 837755300114546716) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 1144026463994773580) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 7453250300183650320406) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 139646433361931) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1026930672914726952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 101165002326036) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 7453340383171314171946) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8486511174787770613804) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114554575) (lf 108863462883376) (lf 17114554575) (lf 17114554575)) (lf 3391835)) (node (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 864793390553235514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16644882660) (lf 7010555458514021908492) (lf 16644882660) (lf 16644882660)) (lf 13691347020))) (node (node (node (lf 112711552966797) (lf 1008911878976176192) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 8634085118581622439964) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 8634085150467459645526) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130745) (lf 6789140494130157486106) (lf 16712130745) (lf 16712130745))) (node (node (lf 810733704834072708) (lf 125354795368476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 1035951066443415592) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 114359276273686) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 7674755362948341383224) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454609) (lf 128655075131446) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 837768494254080052) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 114362363281476) (lf 123709555343520) (lf 123709555343520)) (lf 3359083)) (node (node (lf 90068884478223274941366282) (lf 123159932829786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 1116994970223247418) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857656139946) (lf 7010456383720266088468) (lf 130857656139946) (lf 130857656139946)) (lf 15436144742))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 139652607492186) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 9371846814931498893376) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 6051252713483388846100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 1116998270033264704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 1144000075715706908) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1053959968065929302) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310388927) (lf 7305739400187512029210) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954862087519248516) (lf 139648446742556) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136352328261812) (lf 1144039658134208552) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526963769431) (lf 93468823470106) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375413) (lf 8781587036667273412678) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079184) (lf 109963645616186) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 8412580087702768582708) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 118760544075846) (lf 15504023779) (lf 15504023779)) (lf 3285391))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 16643981424) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 1053947873438023744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144045712696787118) (lf 6789167512429386874900) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1695919) (lf 117657073221718) (lf 1695919) (lf 1695919)) (node (lf 12416622757) (lf 981883680853491752) (lf 12416622757) (lf 12416622757)) (node (lf 14295916691) (lf 1053967664647323748) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7969759141945038684196) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 16643981352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581237) (lf 6863008545114027376684) (lf 1581237) (lf 1581237)) (node (lf 136904298930389) (lf 91270471270436) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 1116991671688364084) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 5682272791614206427148) (lf 15369789637) (lf 15369789637)) (lf 3383707))) (node (node (node (lf 1105927) (lf 1053936880133685292) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 8633850931400998748188) (lf 11879702695) (lf 11879702695)) (node (lf 114362968260804) (lf 9371981927318366765128) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 963875879145439272) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 108861046964236) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 7969822193439333613606) (lf 3162391) (lf 3162391))) (node (node (lf 10537312397) (lf 136350985551916) (lf 10537312397) (lf 10537312397)) (node (lf 106115691372703) (lf 7896107278036934131756) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 114360350015526) (lf 120410617757850) (lf 120410617757850)) (lf 3490125)) (node (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 8634040096878999814198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 7969714092754625363980) (lf 16040911015) (lf 16040911015)) (lf 12214919222))) (node (node (node (lf 1155085) (lf 100063074762763) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 900805694897848348) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1026937270790029396) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 6125039693076896153626) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 963886874261880872) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384967) (lf 114359142055956) (lf 14564384967) (lf 14564384967)) (node (lf 3293473) (lf 7674674293757002055728) (lf 3293473) (lf 3293473))) (node (node (lf 1564831) (lf 139650057355316) (lf 1564831) (lf 1564831)) (node (lf 12953575609) (lf 1026915280557473836) (lf 12953575609) (lf 12953575609)) (node (lf 1008926177661403294) (lf 107764488110136) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3318163)) (node (node (lf 1035927981531652230) (lf 14227996756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 9371846811632964010042) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 7674674273965792755724) (lf 1925227) (lf 1925227)) (lf 14362001419)))) (node (node (node (node (lf 548883) (lf 17046683659) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 15033303136) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 954868681635692608) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 7305631310497920057364) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 109960223391816) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 981879282806915112) (lf 1482805) (lf 1482805)) (node (lf 941365585509941392) (lf 1026940569324912730) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040505) (lf 7969849208440028119066) (lf 1040505) (lf 1040505))) (node (node (lf 100615985488019) (lf 12482723880) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629402) (lf 136347495825448) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 107762474844186) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 9371846808334429126708) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 130855843250256) (lf 15772475619) (lf 15772475619)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 105562176487464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 810733698323644444) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921925) (lf 9150503904843137646664) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 8781415872393642328084) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 119856096477274) (lf 3288473613) (lf 3288473613)) (node (lf 828761849185206420) (lf 954863182198259752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569923) (lf 1144040757645934694) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7453277329477995986980) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 102266124582956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482909) (lf 7084387488397454164012) (lf 1482909) (lf 1482909)) (node (lf 1117015867454570708) (lf 104464611000356) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 29140078370853) (lf 12885819456) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182403) (lf 8264979114614571089974) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 6272586616372495335436) (lf 125909249589412) (lf 125909249589412)) (lf 123154362793995))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 7822230220953321111580) (lf 12819226795) (lf 12819226795)) (node (lf 114362968211596) (lf 8043735291414593568844) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 7010456384819777716246) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 128651921064042) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1053947873035026472) (lf 135802102669479) (lf 135802102669479)) (node (lf 118761551708308) (lf 82473304375316) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 7969930279830390702118) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 8634031084182186917932) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101288607) (lf 104465013653546) (lf 15101288607) (lf 15101288607)) (lf 3473749)) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631)) (lf 12483387450))) (node (node (node (lf 81000834017446539126980612) (lf 963872583899070522) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 8043735265026314502172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 9371999948313946046548) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 7305631313796454940698) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 105563585773596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 1053958868151468072) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 87970996813846) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375401) (lf 8781541988576371720240) (lf 3375401) (lf 3375401))) (node (node (lf 10625756950164884652048) (lf 112162400469046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 7896026217641687826484) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144034166482518174) (lf 107764890763326) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3457381)) (node (node (lf 31339370061863) (lf 123159664394326) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453701) (lf 954865383100809274) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545428901930) (lf 8781623033578455236620) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 14630871130)))) (node (node (node (node (lf 1204357) (lf 837755296490422283) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 136354743648356) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 963875880890449984) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 6272631656766815633428) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1117004867103031372) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 94565516541992) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839167571) (lf 9371972933313251541088) (lf 5839167571) (lf 5839167571)) (node (lf 991345) (lf 6272640672762163413028) (lf 991345) (lf 991345))) (node (node (lf 963870385950048390) (lf 14227767336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 7084360466799689891884) (lf 12550758555) (lf 12550758555)) (node (lf 12691900407449987498068) (lf 90170691190816) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3359035)) (node (node (lf 11208532131) (lf 12483166266) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8412697181293080428596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 6789068428839538032652) (lf 15772442787) (lf 15772442787)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1026906483658653724) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 963880278936961096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 7969822183543728963604) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1026943869671735392) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 100063074762792) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 84671790792716) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162383) (lf 7674674287159932289060) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 116559775957036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 114360215797796) (lf 1794139) (lf 1794139)) (lf 3408201)) (node (node (lf 55528357404677) (lf 116561655005256) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 7674539165976971395084) (lf 65427854647335) (lf 65427854647335)) (lf 1105960))) (node (node (node (lf 106507) (lf 1026919680415924276) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 8264961085922410414108) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7969732112650693017622) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 136347495825419) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 918844280247222312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 91269397528596) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 7969786166841337839658) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 117659824472116) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 963864885774172204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114603679) (lf 101166881374256) (lf 17114603679) (lf 17114603679)) (lf 3178841)) (node (node (lf 88858040197222780681601030) (lf 136353133035596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687883331) (lf 7822284280641524072506) (lf 56630687883331) (lf 56630687883331)) (node (lf 16711999689) (lf 7010528436916257636364) (lf 16711999689) (lf 16711999689)) (lf 13422878792))) (node (node (node (lf 112710479126669) (lf 102263910432826) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 8634040082585348653084) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 981902374027870294) (lf 62127843418185) (lf 62127843418185)) (node (lf 8120901689) (lf 6125057707475405668378) (lf 8120901689) (lf 8120901689))) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023593) (lf 1008923970718318632) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 101165136543766) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162411) (lf 7453367412465659838520) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460897) (lf 7527109350565335220276) (lf 12953460897) (lf 12953460897)) (node (lf 15101272225) (lf 130854635290686) (lf 15101272225) (lf 15101272225)) (lf 3408231)) (node (node (lf 1400875) (lf 14362214486) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 1008908578629353530) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411765419) (lf 6125012668180596998164) (lf 131407411765419) (lf 131407411765419)) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 139653412798566) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 1008911877164236864) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773452463) (lf 7453223277486374420500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433735) (lf 1117009263874179083) (lf 1433735) (lf 1433735)) (node (lf 12416622771) (lf 837768490630152232) (lf 12416622771) (lf 12416622771)) (node (lf 5839151123) (lf 9150639026026098540640) (lf 5839151123) (lf 5839151123)) (node (lf 925761) (lf 6494019616045590200356) (lf 925761) (lf 925761))) (node (node (lf 85231410240267290920763402) (lf 15301640232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581243) (lf 8264952087519248678956) (lf 1581243) (lf 1581243)) (node (lf 136903762043093) (lf 107762877497376) (lf 136903762043093) (lf 136903762043093)) (lf 3506491)) (node (node (lf 11476983971) (lf 112163071557696) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1008905280094470196) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848542244) (lf 7453151215494289850380) (lf 195719848542244) (lf 195719848542244)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 810742500255236140) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 9150566955237920948296) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7969876226739257507860) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 123154631360608) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1026922976333217832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522515988) (lf 93467883945996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 7969885242734605287460) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 125355869110316) (lf 10537361549) (lf 10537361549)) (node (lf 96114251522628260181950494) (lf 864785693971841068) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558295504352788506) (lf 101166210285606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244363)) (node (node (lf 125905692565637) (lf 125357748158536) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9371846809433940754486) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 6789122472035066576908) (lf 16040911075) (lf 16040911075)) (lf 11543085067))) (node (node (node (lf 1155211) (lf 1116991671687872523) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 9371783744745506291740) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712335) (lf 963886876006727764) (lf 1712335) (lf 1712335)) (node (lf 7986798647) (lf 7969822184643240591382) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 139647305891952) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 109958679560232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788998) (lf 104463537258516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178785) (lf 7969849217236121141290) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 126455917625396) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 8634085127377715462188) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114554527) (lf 111062486171696) (lf 17114554527) (lf 17114554527)) (lf 3440987)) (node (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 7822320309438543102010) (lf 127008023060679) (lf 127008023060679)) (node (lf 15436906696) (lf 7969786150348663422988) (lf 15436906696) (lf 15436906696)) (lf 14228185172))) (node (node (node (lf 6346382602072256233604) (lf 1026926277485690944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 1008892085954936860) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1008923971792142422) (lf 123709085573325) (lf 123709085573325)) (node (lf 16711884985) (lf 6272640667264605274138) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184565) (lf 1053965465221333032) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348821) (lf 118757322850326) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457325) (lf 7969885257028256448574) (lf 3457325) (lf 3457325))) (node (node (lf 864779649745649808) (lf 12214730806) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 9150422829054728552500) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 118760409858116) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 90068884532267569981440010) (lf 125358956118106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 1144016568390123578) (lf 13490512069) (lf 13490512069)) (node (lf 130857655943338) (lf 7305604288900155785236) (lf 130857655943338) (lf 130857655943338)) (lf 15704612970))))) (node (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 8633913991695816810634) (lf 125359358771296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270277) (lf 7896161332227578953792) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574827) (lf 6272613642368306118676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 1144019867529101376) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 819749693805658152) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1144031961552912470) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783935) (lf 7453313352777456877594) (lf 17114783935) (lf 17114783935))) (node (node (lf 10256632915856606773254) (lf 11543085096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 126451354222632) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 96767358402586) (lf 66526426882121) (lf 66526426882121)) (lf 3391797)) (node (node (lf 1008911880453062800) (lf 112162668904506) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 864790092018352180) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 130855172161606) (lf 15772459235) (lf 15772459235)) (lf 3309935))) (node (node (node (lf 1335443) (lf 98965106622504) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 17046683760) (lf 11611234445) (lf 11611234445)) (node (lf 8634058123378647646346) (lf 1116998268758130752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144045712428351662) (lf 7453250299084138692628) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581133446) (lf 1117010364392734806) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416622741) (lf 1008905279020367912) (lf 12416622741) (lf 12416622741)) (node (lf 14698602707) (lf 9150639028225121796196) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 6789194542823244169252) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 17046683688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581229) (lf 7084369473998944649260) (lf 1581229) (lf 1581229)) (node (lf 136903762026697) (lf 93469494558756) (lf 136903762026697) (lf 136903762026697)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1144013269855240244) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789605) (lf 6272568601973985820684) (lf 15369789605) (lf 15369789605)) (lf 1105931))) (node (node (node (lf 188423) (lf 94567060602924) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 774704905331245084) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 9150639012831959007304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 6051225692985136201750) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1117018059967332363) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 981890277923356712) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 111060070252556) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 7969849215037097885734) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 139649520484396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117047) (lf 918828889500385324) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101288663) (lf 118758396592166) (lf 15101288663) (lf 15101288663)) (lf 3375445)) (node (node (lf 1026919682161262724) (lf 139651399532616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 963870383332311094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959)) (lf 12214255627))) (node (node (node (lf 42334217805837) (lf 100064887177270) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 9371846795140289593372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695943) (lf 8634112170965712289876) (lf 1695943) (lf 1695943)) (node (lf 17114783975) (lf 6272613645666841002010) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 981901273039798312) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577667287) (lf 118757188632596) (lf 16577667287) (lf 16577667287)) (node (lf 3227941) (lf 8781478938181588418608) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (node (lf 12953575601) (lf 1053936878321745964) (lf 12953575601) (lf 12953575601)) (node (lf 1144037465285902494) (lf 108863999754296) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 7822338323837052616762) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076604459) (lf 7969822179145682452492) (lf 61030076604459) (lf 61030076604459)) (lf 14362435670)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046790270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 9371900858127027437632) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 7674566191972782178324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302673) (lf 1144024265575612488) (lf 1302673) (lf 1302673)) (node (lf 31339638579237) (lf 1008900880973791272) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322158224) (lf 8634103170363527299168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040497) (lf 8781541976481743814682) (lf 1040497) (lf 1040497))) (node (node (lf 118209782145171) (lf 12885426216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 139646433361960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 108861986488346) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 2886000675) (lf 123157785346106) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 918833287546896436) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 130856380121176) (lf 15504007363) (lf 15504007363)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 117656804573224) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 864776894657396764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921869) (lf 954873079682203720) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7453277320681902964756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1117012563684425818) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1144050653250650224) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 105564659515436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1417373) (lf 7822257251347178405932) (lf 1417373) (lf 1417373)) (node (lf 1117012018962530504) (lf 107763145932836) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227975)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747322053) (lf 837769593765707830) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 6789095450437302304780) (lf 1892455) (lf 1892455)) (lf 10470088732))) (node (node (node (lf 1368199) (lf 1144008872412823596) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 8412526031313100505116) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 954875278705459276) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 7010483406417541988374) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3422740499) (lf 128652189499498) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 105560632983592) (lf 105015642841255) (lf 105015642841255)) (node (lf 972894631594852500) (lf 84672327663636) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326231) (lf 8781623047872106397734) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 954857686519414828) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603735) (lf 108863060230186) (lf 17114603735) (lf 17114603735)) (lf 3490133)) (node (node (lf 30239724216359) (lf 125358016593996) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9150639002936354357302) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12886007872))) (node (node (node (lf 81000834017453136398098442) (lf 1053944576715079738) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105564995960976) (lf 8634031075386093895708) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750412361) (lf 1117009263874408532) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 7674566195271317061658) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645553156100) (lf 109961632350236) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953542185) (lf 116555749425192) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 90170020102166) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408169) (lf 8781623053369664536624) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225552) (lf 116560447045686) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 8264961099116549947444) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 108864402407486) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 31339370061861) (lf 125358687682646) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166964805) (lf 9371900854828492554298) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 5682272796012252938260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 963856091493089308) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 139653278580836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 9371909865326282195008) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485263) (lf 6493992585651732906004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433739) (lf 1144026464867303500) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 1116987273641295912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107603027) (lf 1035951067114553440) (lf 6107603027) (lf 6107603027)) (node (lf 991329) (lf 6494001601647080685604) (lf 991329) (lf 991329))) (node (node (lf 963870386419851398) (lf 14362001448) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276715) (lf 7527082324569524437036) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987481672) (lf 91270202834976) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3391803)) (node (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 981883682330198068) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 9060614184) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1053928081825529884) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 9150548940839411433544) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 7969849205141493235732) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 1116992771199516712) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369429) (lf 87970325725196) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 8781478931584518651940) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 117659287601196) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 8043645201829859950636) (lf 69823350956091) (lf 69823350956091)) (node (lf 190221619183690) (lf 118758262374436) (lf 190221619183690) (lf 190221619183690)) (lf 3424585)) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 864791191529979958) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 7969687071156861091852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 327691))) (node (node (node (lf 221195) (lf 98963563118599) (lf 221195) (lf 221195)) (node (lf 8781505959783715651750) (lf 819740901605031964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 1008918474234003532) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7969741119849947774998) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 136348770959472) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 954873077803057192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 93468420816916) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 7010591503803715354666) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 119858847760436) (lf 10805829783) (lf 10805829783)) (node (lf 9371810785588751548590) (lf 981879284283686956) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114554583) (lf 104465416306736) (lf 17114554583) (lf 17114554583)) (lf 3227993)) (node (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8043645209526441345082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983305) (lf 7453250294686092181516) (lf 16711983305) (lf 16711983305)) (lf 13422911560))) (node (node (node (lf 112711552868493) (lf 1116994970222805003) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 963856089681149980) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 9371927891819419615318) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264353848) (lf 6272631660065350516762) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 117110136348821) (lf 119857237147676) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 1144031961552699432) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 107762206408726) (lf 16577650887) (lf 16577650887)) (node (lf 3195179) (lf 7674728341350577111096) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 8043618184630142189620) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 108864805060676) (lf 15101206689) (lf 15101206689)) (lf 3424615)) (node (node (lf 58827831877675) (lf 136353804124246) (lf 58827831877675) (lf 58827831877675)) (node (lf 1477229061658452038) (lf 9150593969139103825978) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 129207851638955) (lf 6272586620770541846548) (lf 129207851638955) (lf 129207851638955)) (lf 15301640203)))) (node (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 1597575) (lf 1597575)) (node (lf 11879686315) (lf 15704391786) (lf 11879686315) (lf 11879686315)) (node (lf 129207314768067) (lf 9150593972437638709312) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144045712696983758) (lf 7969732111551181389844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 1695879) (lf 1695879)) (node (lf 101716973740197) (lf 864790088797028392) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1117015860944175200) (lf 14430150867) (lf 14430150867)) (node (lf 794689) (lf 6789167521225479897124) (lf 794689) (lf 794689))) (node (node (lf 6862900449933387776138) (lf 15435874344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532085) (lf 810742498443296812) (lf 1532085) (lf 1532085)) (node (lf 136904298930391) (lf 108862389141536) (lf 136904298930391) (lf 136904298930391)) (lf 3522875)) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9150593965840568942644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 837764097751072812) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8043555121041219354652) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 1008916275210747976) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969885233938512265236) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 93696104703966975552176150) (lf 102262098051112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531270608053633044) (lf 96766418878476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178773) (lf 8781623046772594769956) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 126455380754476) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 9150449846254446313516) (lf 106115691405495) (lf 106115691405495)) (node (lf 14698569931) (lf 107763280150566) (lf 14698569931) (lf 14698569931)) (lf 3375437)) (node (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 918834387058524214) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 7010483400919983849484) (lf 15504007367) (lf 15504007367)) (lf 11543863340))) (node (node (node (lf 1269899) (lf 1144013270727770164) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 8043645193033766928412) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040730831) (lf 1008922872280514644) (lf 16040730831) (lf 16040730831)) (node (lf 17114800375) (lf 7969849206241004863510) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 1144050653250650123) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1144024264971190312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384979) (lf 107762072190996) (lf 14564384979) (lf 14564384979)) (node (lf 3211553) (lf 8781505956480817807402) (lf 3211553) (lf 3211553))) (node (node (lf 1302683) (lf 128654940913716) (lf 1302683) (lf 1302683)) (node (lf 9371806279240076607646) (lf 1008900882047959084) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114521807) (lf 114361021104176) (lf 17114521807) (lf 17114521807)) (lf 3473755)) (node (node (lf 819750800901554310) (lf 125358553464916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 7896107285733515526202) (lf 127008023109831) (lf 127008023109831)) (node (lf 136354878750920) (lf 7010591487311040937996) (lf 136354878750920) (lf 136354878750920)) (lf 14227767307))) (node (node (node (lf 7526974222789667537028) (lf 1053947874981527616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 1026906484464451612) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 1026938370301657174) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708208312) (lf 6789167515727921758234) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 954862087519248530) (lf 128653330300956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 123152819290152) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106603593) (lf 87971265249306) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522861) (lf 7969903271426765963326) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5570617411) (lf 9371783757939645825076) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 130855037943876) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 129204227498147) (lf 126458467762266) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 7822320312737077985344) (lf 119311039013063) (lf 119311039013063)) (node (lf 129207784521898) (lf 7674539170375017906196) (lf 129207784521898) (lf 129207784521898)) (lf 1106032))))))
set_option maxRecDepth 524288 in
private def p28364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1042035c05500d501be02a806e83fb01640fe47578f321dda39bc7990e6d003e3c9800e8e4f1e4c3ab46e78f261b9a361c7930d851ad63cf86b48d431e7c350471f8e4e1c7a387c7270e1d1bfe39386fe8de71c9c37947618ece1d823a7c7670e9d1d163b387448e771d9c39d46db8ece1b6a3bfc78b0efd1de63c587788e871e2c3a147398f161ce23b6c78b0ed91a963d286a48ef71e943bd47738f4a1dca3b2c7650f0d1b8e3c286e28d471e8435146418f221902352c78d0c81003e352800e8d471a8c00746a18d42003a7cbc0cd008e3e5a800c03d01f53ffe0a48ffe9efb198c7be4f5980c23d627adc0611eb53d3e01e8f4e9ea301847a8442180c61082042c05d0109020602e808083bf013c0ef442380c6108a213c063084d079e02781e683c7013c0f141e1809e07820f2c04f03c9082e030820a84070184101420580c20812103c061040d3c5e0308f168413018410443e380a20f8a088c04d0221045e026811680ff017403f407d80ba01f2041c05d010504560268114822701340894f1180be3c42090c05f0241047e02f811e824b017c09243e580a20f921f3c05107cd0f8602883e09e6f0e2c79b4f0b809e3c2a37ac6f503f53ffe02b80c9025604727fec59300593e960268fa49f871c2c37ec78b0df93e960b1811096f33efc5bc416b82a23f0c7d2816a9f87054402482b91f853cb62bb8f2c9ff715e40c04ff982b215d40bf43e980a20fa27fbc67d0a611c8e2b4856b0e43129c2a246e98eca1c8a0eac23d02a20c240ea833d0dd21e4c3904ff580aa02b410a803100d1041e06381069fe700a41e44ff1832a3fa6129804f1fd13c660ca81c48d77018478c40898d7602227eac0491fa93fbe0608fed88ba029a7f5c24904dd3ed612a8fb49fd317140f04fe78f1e1dd27f2cfa502dd3f8e1bb81849fc3018412180a6884b018c2124fdf89d20b6a7cec0891f3a0422584c0b91fbd10a60318428960f2c1c584860d161d3f7e0278245014d3f6e0a880571fb53f7604980a504d53f6e06682b902153f6612a86249faf023c3d1c0a104d51ad635a80888f1f1e8c3c786409e6300f47984fd5819a053c02c8309057204747e18fd38d921b4a7e8c0a5091d1cce026816309d2044a395c7930e551c9639287329f9f0dac1374fcd9eea3eda7e5c039044a3f260cb81c08d6f1adc0444f93861202247c9811c9f3306547cc4fc7823227f27e2c03d032a07027e1c0cd020d07e618481f894471a3451147178f461c5a7d2c6c90dc108a602e80b904523e927e0c95f1f7f278c07488fe9f7b1c2c378c78b0de11d6e3d1875a9f77100424646bd8d7a02223a4c7a30e913ee613b82949e8b09dc18646f58dea3d141314fb784ee0a4a7cdc0b71f353ed623586249f67117c0534f8b811e02547c54fb1812618927d7c2a903813eae13b8faa9f5b1e4c374410b808e02247ce810a9f570a4c7b4830c8e2b1e9438a4fa981460d7a356c7a10d593e9e2ce8f8f8c823e3c3b44fa5807201f237bc7a10ded1aae0a4812d011201ac35a879f0d551ae635c80888e5f1e4c3974fa388c615b27d0c047020d3e7e0318459014d1c0e38180888d931e4c3644f9d8d921e4c35c47038d761b2c08346a78d4e1c0a7cdc05d027e3e2a362c79f0d893e66128804f058e077a7cbc14f020d3e5612882da8da31e84368472d8f3e1cb27c9c6d10f421ada7c6c0891f1a1b72091c05f02453e4636f86c18f421b027c7c7a50f19072e03081ca9e6b018c79a46eb8d4e1baa3bec7a30ef9072e12682068387070c00b81ca83ab063c0ea470184c602243808f8d8f3e1ad27c5c03700f93e26048835e9f0f2a543478a989f0b013c128819503c13e0e00c802b0381049e02f81269f031a3434a8b6a86b3119c1f1435786b202841ab4f7f875e132a7b4cf690e293df628e867e9ef7067c0d0864e9ef301d42264f77823204ca7bac7970e0f1e8c3834f7382ca0d6c052856a9ee3199417d867e9edf3ce40164f6d84be2d927b5c49f0a3a03dc26647118f4a1c427b4c7a50e093c1624b84bc8eb318241e98f048e971e643a546d58eb21e9436a4f678cbe1a2a354c6a90eb214da7b2c7610ece1c727b1c7a50eb13d860bc857a9ebf13743a387538f4a1d4a384c7990e113d7624c85388b2f009c01485969eb709341014f5984960812394c3bb088912461d0800f0e521e7c35044898912024c2484f5789fe3d5624a84ba9ea7005401483c29ea3065c11182029e9f0a8c06b80fa9e3f0e2c78f4f4d80c611841c584289e97034c07d4f498b7e193a7a3c0fb004e071a7a2c79f0e013d0e04980a302fd3d0602883e30cda0f82365c7850d953cfe1f18f3d8b7e171c3274f3b8132027c0164f398332066c3274f3780a211841f04f3588c610a2799c65f0cc6158a798c2a901f53cbe06c84b09e5b11740c3c1590ac906060c3808f03013cae32f867e9e5311742474f278bc61774792c6610cfd3c8e05e837704dd3c8612486269e3f018c23084209e3b018c1c28f1c8acf116c02883f907060f8a2b1c5670146158a78ec43d08b2108278dc1bf037600b278cc24f040d3c5e0ce82028ed71e8c3b54f15881e14f2789c47f090e029a788c0e302413c3e7878c5f0a0231f2787c5050a163172786c4a3094a00b2785c19d0496079a783c50308e63c1a784c2eb05ea2ad2783c3d307e9) (q (ReplayFast.packedGroup 6 0x17f2872c09700ba008c02f806721c9226e34a889aa1cb077c6d550e1890215ea6edc06300c2406c02e80250026376a762c33b1d8936ae6d78da5056a36aa704c74f097537e631386009b2b38246fc812d1b2937d66fa90e11011438e34a88489bb7112c2248481078d36fe6dd8dbf0612376a870c6951005437e29184caa1bb1674864c76d0e15381e13a82948ecb1464841460f8c1e1d9435e4d919c0a04b46c84ddb80ba017c8648dbe9b9304c472248558426083c6ed48339b9208447544829905206b40d98832905320a40d788549bef06bc7054dbb80c237dc6dd812d025e381a6ddcdf700ba01846c9812b1b75433634a881a9a5b06bc6964df5865237d2696c061219a3a541848d2c9d2b3a8472882b91d29436e2c081f70bd543663f9869b10053b0e20785369beb025c01181df20663b0c6fa87b30f92432c3e687ed0232436402f8ceaa1b3017402f8d03196a0ae40988d0b06da33fa86bc51d210537d63d98ec32196008400982fd01f6025c01181df05c240cc3e48df50f99432e031805f21953b0e17e8edb1d861f2276dc7b30f8603a43f04ec38fc21ecc3e6802100260bf407d80970046077c17090331d8637d613c805f0f861fb414a81190e0a37bc6fa871505720c32761c02100260bf407d8097012a1c84761854b06be203c19d8cdc9d8709e417087f30f860a54386874f213a1f9a72dc1f7081e3b6c72d82b91d85435620785eea1a712f4868c295219f1c3c3a850cd80ba018402f8da91cee084473c50cb89421512864ce65057237bc72281311b4940ce04a9032a18f16f43274e6580ba017c7328df5026236aa862c77f0e35399e0d7909e9bef0174030805f1b5a399c0988df690c722cc19d88629c1716042ce4dfb812e022c1354dbf80ba017c6cbcd971bf522f634b86951179365e6cb8e0b025e36fa389c7170e2537ee6fd8e6a9183017402f8e691b5e04c46fc487b8d2e21ea390c06300be1c82442c8850d3e2302861c6630cfd36d6098812b1b6937ee6fd81311b61365e095812d1b2d37160978dc4a18338d4744812f1bcd42fe125819d03c142f612290b8810300ec0404aeb95d62b841cd8ad6a177068c0d2864ea17306540f046a1a12a0cbc03f40498092062c35050b7817a0ddc13350b5819a3e7218cc0ad016232da0aec15d0632047a859c0bd1f5b0564053421d8486087435bc19704050f56066814f008e1adc35c810b0d463eb41ea81d6a16300a48528f0d01f942be34a868d189530ae27b8c2b0d1e1a4c6134c2b995e1a7461544f78d2a1a3434c8c28871f12a427b838f0c9d42b60208fae9b3310bc2168d989ba308cc11a8dd0823b053c066811ca157018412680a6a15303840934f9d808e3e727e9c0c7025e053c08e8fd30211429e020802ca14b163c851c66f0c9d42862728edf88ce0f9a138c66505f219fa134c271012209a2762c1f70c0e3b7a72bcec50566395a84fc57f0b39427624a84fd0979426e3b987689f4f15fc7d3410581aa047a07fc105002a03fa84cc3af09a5425e2508f7e8797128426543c1878200641e5509581760202849c03b08820e141e150918e1e0a4a847c4a10999423631e859aa117128426850898ce20b62843c49f099d42161da84d2a107127c266508184f60ab283fc3bb0b5941f62c385f8a0f7015c02d9065092e1d743a584bca0f3162c2c4802ca0ef05dc0b980a6a0eb03a409a5073849a3d42838c7430ebd41be13b830ea0db065c102506b80b60164833506988d6188a833c5810bdd419624b853ca0c7017405b80a6a0c30a2c82fc01503810fee1c183fb07c13f9e7f385b6a0bb00ec03f505b884a10a41c2844ca0b30aa401e81c6830702fc0c14fed82b202fc7f650578b1a17e282ac05f0aa6152c053801b0241414e0ad80db023d3c462a08f10a0a319a4345504f85663e8280ec069203a05b2826c15305723e82825c32d0385001635686f7000941261359047814a12327fec5951ff94116115826c9f270e3c1c6864e8477016411d8f92a0870cb407e5041848e0dac81b503f88b60f8a81ec49f099540ee24b8536a07309243455037818209ba81ac46707d140ce0108110a063009c07d502f86460d6a816c24904cd40ae124826aa05302840be5027818212320c1c577030540960b28354a047091c0b28feea043189c312858d0bfd407e28d849f1efd407635686de9f5f1e4c1e342d388d63eba168c2d305a2193a80dc5870bfd406636186aea02f119c1f04faf8d123eba80ac5a70c9d404e13b830aa0230abc1aa500f8cfa0c0a806c5770309402e22d83e0a0130a7c0e35007816e05f2802c5af0bc1400e01583c49fb73ce40e246c58cfa14ba35fc6c50d7d3ebe12a86269e8f0e0c1f44f3f8d4a1c123d2c1c1033617fa3d0c039016e08b43cfc14300f91e66344825506b907ee2d583c6800b01a400281fa8deb1aa4382418d80b2083c0c686f48f270e241c3864e8f231c44382478d817e122a16ec2dd02251e2e33e85e085bb19c416b42d585aa191c16e46f584661bd2355c0ab0d551e1e0288f3e83ab01240ea41f980b207e23c2c23d1fb50d6602883588eef00f47a341078296041a3b3c03d1f5d047602b811c80db0154036407180aa01c20fdc05903f50f6602583d880d3015403443d780960f5a1edc04b07b5075e02481d68213011c084441180b6) (ReplayFast.packedGroup 6 0x13540278cd5009a333466d8ce709be139c068854f0a8e1cc42b98cd119ca052c0598451032644046678057019a1e140858cdd055e43b2068ccdb07d622fc76b8ce508a2064411f90050f5a034445b423f8136023405980b519a23f8c66c4191809a333404d808d02a6052c66e910319a1034666d8193009e33540268ccd008a08fc15b8ce904e6431a067d11d2066013c66a804d199a336c04f80450e6233440a588a919ce15cc67290fb08a20fb4059867d019e0f4c26c84db01a2064c0c8805500b6015c6588ce3199e150c6f84193809e335404e808d047a08d466e8fcf19b106460a580890d7a1b8c375819081a3339c66d867d009e33540c5819301a2334c3b487950b56167c33b88c48323052c0eb82af06060d840b740d18326064435240cf809e33540268ccd008a1eac453823f06fe08f415c86b902161cbc00680cf01a20f6c2da85b1223d0dfe3658ce8856f1ae439783db001a0e041bf810b0576447a11fc5b3047e1ae439783db001a0e041bf810b05760adc88fc6770d4a1e52454c4d70fc51cc62ba857719ce0fc467246cb99ba1a3434488a880131cc439786cb0d7200240844ed787d63b5a88ec56f2065446e76b8d82a2330c9488bc32901f51aae01886aaa22b192432184f8a227178c2f085850b59444615380fb06520c1282cc5ab20b1439633690e4a21f2014346880aa21b1c1c14d510b81364066046818483f7007c00881fa9cdb051403e4dc1826240626d9cdb31cda04bc6e04db3826204ac6d95109883a17e2883c04f00a2350411f823d1b0e1a246b7510580f61132881c36d0309440604d801b02420c8c09350ed813a026c880460f809e351c0228d8f21da08fc307510186ca0d7267fccb519a232c40968cce996b32d465b812f19fd32d6098812b196943fe0d985a2a03301ac80c80eca1fb15fc2cd50fb80a243e667083ed19bd43de0f487b4a1eb198c8724f3f9e7e0a4a879c1b121dd43c60f48d60a1df1e9484f50ed80a2363c2d98d84a1d717542eb87b50f8a1f043fa87fb21d309d40d8857f213e19747c750e78fde1f5428187e2a1cb0144026849f09f120d62d981e91069438e00d801101fa0cb408050d9a19e3ee2869c04f009a0d3414082dea1231f143da82e50f8140ce3ff869b0fdd3fce008801d038e3cee19581c49daf027c046848e9d8b013c026834705a93b061058321040939fe26581009cfb006400f802500563c342674e659e760f8a234c46907c539662c686009c37028c04981849be311046f5c385084136c6335868a98a715040934c159ef6077a452c32300f9228e05b813700f9218e1c9864e8f03035c00b827d01f51d861df803d0b5904ee09d81048ebf1dfc3af46558ef61c1231bc6550cae196432886370c6a1a5c34a86991bd61e043b08df10a9e2f1c60a88a3114a320c1a3854b0aaa154c3458c750c3a184429c8537014e3214206840f18a6218c53b81191b6137c663e8c1d0aae322429c832914fa04646f84deb9bd6325c5e58c1d068e1a2c3018611193617ac1938b5f1bf307dc6f8c31d17e937ae2a78bc7182a320c1a3868b0c06184464285eb064e2d540fb8db1863a2fca6d5c70f0f3a19da6d3c95b11f603a44ef4da59c36387c26b8df091c301340898021014d235e02781e10046029a469c49f119319c432748c18a4e3dfa459c39d115f16042cd489f8c6e18e486948978736166a3a2c7450edd22562c087690ef617a2431c48500ea112242dc3a7077200b2426c0151fe5207e01d80848ffb18143fe47db8b0216743d2d0910ee10d7e3e687c921b21e943df83290f6637d442d8839065240cc04c809506be14d408c87db0cfe197c2b647db80be01746d580670042004c29280fd118215e43ed87ed80c60174224435f9bea216c1949033109a207c0fb87fd0fda19fc292835e8fdb026404b806300c2190c330865f1bf10d7e010801301fa1fb48198097012a152c1af85751b7d213619d88970666216c19488630cbe22cc2ba867e903f216c8198097012a018440f835f0a961fb240fcec11cb20ad476b47a5a1b20ca43e487a51bea40cc04c8097012a0184426881f112a235c44f88af2196152c6ed835f11c2189476288d2913f2134194881f012e0184011805f0232227c46981f71cfe392415a81df1cf9227e031805d00c2406c22485ff090216342ec4895a066025c04a806300ba0184011805f112a019c6d381f711a6406c44f88af023236ac6d78da503ce0acc2c68db10c0218441af489f9192225404b809500ba009400990cb0a96227c1e4835f11c20e7c19d8dea9b4f40cc04b809500ba018402f8dd31b5a369c08c82b3115e37542a5835e9b9306bc2d148c180be01746d58e6511820ad46e48dee9fcf07447f350cd8bba39ee29090c2916700840098dbf10cf0c9407d485b812e008c0ef48398a3e430a3d2c7a50d2a219a3d2cdf521c620e419490cd21960c9487286951166018c02e801300c2017c456885b119e046417387a51b5e084c73d48b38d2a018402f88b2a1cb1a54030805f03ee22ce42d82e71cfe04644564839a1c60ca486688bd0d1a37d48198839112f152c40748398d1a20e487388b3112e046487248398d2a018402f8ddb115a233c08c81f71cfe0bb441c50e78d2a025c031805d00c2008c02f8891115a019c08c8dad1b5607dc0f388cf0c22))) (q (q (ReplayFast.packedGroup 6 0x18a46c3407180a2013467c80c702121b1c36086ad003e00441e1842b009e3504046805700e23314849844300fa36046c182270456113c6ad8739016a42d2038c0c7005e3f4c097807101d60c1c106828d066101ee1f583f70966007c0088051097235dc1e1842b0a12013467c80c7013a04a403d8cc5005e1af409c8d0f029e0cbc08486c70d5a01ac05681f88d7b01446628d1f01560c2203dc3eb003e00441e1804f00a235040268cf92126110c03d8d811b06016c22786bd1ab608d405a8f9d0296053c68f88a31a1d1aae0288d1f02561eba1fbc4fb01ce1f7484187e283f342dc6ad411d819e01440268cf9018e013c6a08d6701ce0fac04d808d003e006c008876707ee360c3558d8509fe0fcc6bb857b023a35bc82686c70d821b440fc8d0f2202047c84785430642229422483c283f301440268cf9018e013c6a0904d0d8e1b0436886f7047a023400886d3198a1e8403e82271a6208346a7818b03f11b4e017812f01d91b46028804d19f2031c094814301da00bc662411d8d8a0dcc028804d19f2031c04e809b008a0c4c6878057023a0d541ad82af220e1a246c386d108a6050c38180af19891b4604d808d02f90476028804d19f2031c0468011060e0c844528cc5005e04bc08e80ed0d861b4a189c09b00360c4a362c051009a33e404d801b02a6053c6b78d0f062704e4189811e8d5701443b384d51ace1aac29286ca8d570fac362430980a2013467c814b018e013c6a0809d01360114184816d0dc21b7c36486d1020e41341578d6f06ca0d5418383131ffe343a184c0510262331404d808d00a2006c008812902560c2403e43f7819e01440268cf90ece15dc68f80c701ce0fac04f808d091a10ac1fb8d8509fe1f742698443198a00bc0558dc087ef01442368d6709f619f435583f68ecf01443b38d668f531924268476789aa01441f590e71fee36123a9cd1d1a420fb468f415d82ba342239cc23504723522398c21500d91aae39c88050f361aaa380c67d0d97201434a87fe8d7b027404686b386e2411215bc36b056d1ac63a8870f05351aae33b868d0d2a18dc46c45d99ace16c61f78d6489bb06cc14d823fa192168a09dc3bb0bc5033e11f9033019e04ec26e44e7842a1eea26ec3190af6006c00882a7028203ea18cc05104db359c6b583f11ad104ee819823f00a2013409d8d6719ea35ac454854f1072443a09dc13b04d90c266878321023d0aee1f78d5a84db02341f5809f091904ee81980cf047e447409d82bb04da34dc0278d47013a006c00882a7063235840f48837061220b412e84e710450c26153801b0022445a136c2bb0aee0274028826d1a620c246ad831986e240da184c04f00a243dc6a0426d87de34740268cf7029634bc04e808d003a0a9c1848129065e0514194832304da080c6618d590156136c018901c8613006c00880fa8577006c008801d0552139c3b3413b888610f42159033019e08fc2bb911d01360144027804d003a416415d831d06120d941b8813b1aae356c69d8d611a3233cc6ae8cbf1a0e135c22a80ab0f090c261b0832706120c6404e8051009a011400e82030f5213742d885d91a6233bc68a8d33029616d422a8f8c8bb3013c026803100da1ac435986e30d4e098c0f48d1719e216d60a5816e8b63013c11a82331a71137618c8051009e01340228cc5196e32e46638cbb196637440a581e908aa1c02184c09d003a083410184db1972083c65e42bb819e006c00882a705760c8c07d42bb819e0fac11f843d054e027481b801d20b2110c15d9033019e08fc2a7809d206e007482c83090b62080c3dd84db09b916c6153801b0022139e19780fa89bb01440268ccb198a22a465944db8422085469343818c221a2a184c051009a356c6b088a919e50aee04d813b013e0aec26383bb0a8a15b487290f50bb10aee04f809d003e006c008801d078e040c19782032042406c18482bb197e34a41bfc2131a910c2604e809b06b6211c41f8843109e210419b86071ae90aee04e809b06b60aec466887111b222040fb83371a990aee12e886b110e21fc0fb86071aa508fe8198573047d0ade04e808d04dd08fe06782bb06120fb415b823f1ac90c26067801b002235a433e9110857701446c182bb06fe01446b3867d09f6201432b86770f2a1d4c26e84990fd10aee0288d670cfa40cc06782bb09b6229a15dc37f00a240cc067804f1a82013467c84fb06120aec33b87970e921a343f184fb0a32153c4508f0511610c2602885751a3e02cc0268cf90296027c04d83091ade0e042b684db8a32438a1c0c051009a33e404d801b0a9e441c34486870f5621846c390d308a6049c08580cd1a1d0c2602885751a3e02cc0278d41009a33e46b3809d0136006c00e83330702153c4308db10cd6434c43681271a1e1e14184844f1a9e36042fa820a8703027c04d804f009a006c008856d0a32139c08082a105be1a34434437f80a2359c819867d0a96443a15bd033003600448718525100a0a9c07d83290d321f3a11fc4c921c5064e1f585e0819f033c0288ce0832316ac7f940d186460482067ccdb019e0344819851f19ce0fc41f7819319ca064466f40d1819e447466d80d107e20fbc6728cdf03261fbc0c8c3eb008a007c00885470eca1cc478e81fb078633446718cd30856110c880805b08aa32c43558cce81a3) (ReplayFast.packedGroup 6 0x326a369cc1b0d363092368c3b10b591b3e24183b308991b361738e068d8f06f42d646c582aa029a310c6210d1e1a545d446c1992a1a3c64846bd99421a4c60e46b381d223e2358c5090a16311a357c2e705e6242a355c6b109811a8e0b481328d430674125820a8c531a6c34f8b868c432e9c3468ba48c3f0244047820b004e047a307c50909fa26da2f6c69b18d516ce34689648b63215441944e781921b4a25cc0310e6107e60a9904e833f067c0fc401f82be007a238c2491e4511be0ab8112830705640c140e382be038a03dc5c100f511a628e90f488a3057c788444f84963c5a220c38509a10fee02b805920dd0fde235824f014d0f6e69981e91ab90f5623384e507f50d760d9821a867b06540ef431985020b5a18ac1b10b390c4e32f83098a4a19fa15bc05b00b218b42f6423d8d36216211dc51b099508e61a0868a846b0d1c6d84227848a0792110c76b0ddd07f60138015038d07ee05b879e83f30b0c0f141d7832a078a0e7c421203506de32682da832302ec041418f88d60594344856882db00f40814007800e3714738415d9426274c1cf89e4827319c433783e4823b047462286051891047630486071881042e1cf839d15a9038e0718c52820b057c08241078c9e1e4c075c5910059033e1c1900a8167170c23440b1833a3d6204fc593083617e204ec09d013e28ec0d88a42813f06b40d78a4e813b28ac51a81b31459026e06982c50221023630f80a50c4101ee32186491ef601c612281e0806700ec03e400380f6000c03880cf009a33f41f883ef19f633dc0fc8309196633cc819804d0aee33b40c8813119de00cc3d740878d5e1b9c0db4003800601ee380815c808b125c25d4033865e139a00fc54302410076258864e800f04c40958db6800740cc038800307de0fc40038d7b019e135c0ae80e707d60074402857b0fc6013c6a2809f013a007c00887650a9e07ec1e38d350ba23c8c3138d5f106a363200ec0710006033c26b80e70a1a1f8c3b2854f0d1a2282003c0cf000601c400385772065001e26b83ef018e1f8c8198547006634740a581090d8e1b3c36486ad0e4a1b8400e8006806707e488080e7196a051c3d740078fc60fbc07383eb013e027402790871a7e1f7428487ef0a9e001c3fd85b30c4e35fa003c09f011a16bc1ed848d000e0df4215807b1af210fc661401d809a01441f783eb0136007c008808707a21fec872866d0fba13e4284850d02da2014094812b0ba23c441e38d0c8007033c063807101ce0fac0018d230296007422883d1079e11546c587fb0fc604246c490e50d8e07f43ee86ad1afa0e6401987d900f610fc665401d819e000c3d38d23009e351c0ae807107d6007415782b91ae6011488e857b0fdd01160a5804f1a8e027c04680452082358411a80b101121b8c247809d013602342b7816f02da0d84094812b06ba4154689401d8f4e052c0278d47018e02740468045020e1b1c00e8703016602ac0588d8b199635840fc8d7d06f600cc0758d51044209aa00ec04f1a8e08d411e8d61056e35ca001c15d00e2033c1f581d71b160fb42288d7d039e007409c800302a604746b94003818e01147d087030d8e015402d80030d82332c6c48441021504e604e80b5031d04760a783131a25007603881d71b16089c0ae80cf018e114409c804f1a8e027404d808d055e0ae46b9835d0d021e6400e90551a26015c08e814f0472358208ec11d02b908e66c780b50c5e183a00ec15d019e031c0eb8d8b00e2114409c801c844f026c067815d018e01c40eb8d8b08a204e480c41cf809e351c04e8235031f3c8c6b04139809e351c022837706da35846b98235016a0ae40a987a70e0502be322864d05bd00760948451009e351c063809d0136011400e814302720cbc1918ccb1a26080c02a802f015e053c6a88239031e08ec1ea90111ae505760ae8315044e0c620aec3151ad201c422880cf009a33d4063804f1a7a027404d808d008a346c3d3814b016644743f7815d0d9241340838d63055e073c04486e302de05b41b0812902560d7482a8d08839f013c69e81cf0f6905760268cf50296013c69e804500361b8435c816d047a08e4094812b1ac605746a5431580e20c542d88d6b0ae63b5a18ac3eb013e0234247833d0856033c0fc8cc1005e013467a80c70aee346c18a814b00f6135435786c902110cf606780e707d6027c046801f0022122c1e18765062b013467a8071115215cc6b54309813a023481b832704d508ae18e811e844f15d4819410b811a007c008807f078604a408541fd803e004421e8f1d211e0f0a0fcc08d0022110c35041d78aee3b5a08ec09d1e45042e25980ec80e30144067809d011a359c08e80711a3e40cc08580ab016233143598d5a821715bc184407b826201ea075c059031e1a8a03dc0ab00d501c602880711b0a013467c80c707d603ac88d910b00a2013467c836d1ade054c0278d4106ee356c11a82b900f602d40eb810b0f0a015468781371989075e2378471117103ae02880710aea361203dc08d1ff101c602883eb07ee12cc28484b91aee01ec03880510136006c35587e30fde343c2a3812080e301440268cf9018e013c6a0809f013a026c00d83730d8a042436386cd0dee1ba437580711a1e047c1898307062a35bc6a7823d05720cf40c781fd03ae1a0430685e50b5e)) (q (ReplayFast.packedGroup 6 0x7a469e51458ce212ac142864ea2873c3401680f10999450632682d697bf14345ef4dc5866a2662307c60f1b8944fe145864e9ac7258c6b189aea27b0bd4484513b935e25fc1748924a2730b8c48451378cca44ca89ac0d701b2193a899c28505ad44c617789b0975b09dc13a8baca25f06140a3512d85de246a895c673106944a634a8f0ea24f27a44e384ff13f144964cf899b09fe2682891c9db0a0227aa890c9e90d1e279288ec68f14512e2e5c985071715446e64385071895445e88b869d0d26289a88bc9ad0d1e26c24f1c9e30a0227ca888d11113c5441e88389e68827112482d84131e692d2628689d896872d0c286850116892d0e5a4850716852ffe5ff8507180d2cf688b86930d1e2cf288bcb6b0d3a2d02888c9f309fe270237bc6f7221e13fc4fc86931341443e4e1868f138d442e61a868f1871441e4e284ff13ed440e82a89aea20308fc14950fb85ca24927d2cfa509f143de31b86768ca7194c32b8c86a1eb194c32c8bd0a1db19cc2f150778af6154c83b50e787060f92872c5230bc5287e34a8a1ea1c71a543468a2698eb125c24a8c7495e7125457950e184ea3fca869c6990d2a2cf2868c6950d3226b2608c497092a304276bc39d1dad337e2948cdea18f1a744e1438f8c9e13e41c785bf207d42de51490b58d1e2892851c52921c1424e049856ca0df0e746e450558d3a289243cc00310f1413e242847d014d1d7e3af8f1495632ac44ad453b8bd21d7c29d47a58f4a1672826c66d0c9e03ae2c780eaa08b31bc01650218752134280ec02b0389406628d9082a02312a485250059f1e427a7ffc7e90089368e7b18da29e7f09d41738f3e99531a6c50946c18d821a4434d8ca89ba3433c25f4d0d9ba21c12521c1b3148533a61ce89c2951b33d46744435a0e210d239ec6a90ed116862be85a088af3f3c2b2441183622a32007c00f08ae1cf4208473b8e761dba521ca4316450b8e68682e305de242a7fcc5810bd53fde0d789089fe706cc3ed4fe38b0619743028fd383a216da7e7c46b1ecd3e3623288630851201623d88049ed31d7c2f44f59805612c2791c65f19bd3c5e7c983e89e230e7c76bc0451ce31fa42d14c5f8d3a317a709c69d191132ee0158cba9b8b37144da49ed93da26ea704c4a91e35380e052824f20a215926f8c4a90c9d37467b1853893db13fc4f64dc58a0627625d0c275035a2e826e0c46308452e965d28b9e9a9b1a5c6a64db799ee283a6d1c4970a71363e00b802b07853606279864e970716148514b6f8a1614344dd42eb97060bac5b74d7f85e20bcc4874d79941e271428489e69ac70bbc4924bcd88c615aa3eac0030fa92ed65da8bcc9977009c2588cba9aaf271c34689c49aa7044c16a4d4f88c610925d2c69b1749353634a8b9c9a73196432b8b6c9a47141428789b69a4326ec28389ec8513024c2b24287850e0a240164d0d92d20b944874cf78d36289267ac69f0d3626b2676c9f3081e272a435c86b0895307e22580bb091d2f365e682e3183d33a65068ce38d3a269266fc2ff0cfd337634a8a0c99a302942b24cc7870a108a661c2e712e932ee143858b0c9d32de3478cb38d222832657c1ad052532ae2c585851cc9328e24f851d09952ed617382f117691d6623a875899433ce40e04c9f805a0a1c0834c95870a109a3d2c6390f49324e01b807c917f06cc45f4c738052006407d4c6f8cde16443274c67806e02e403e4c638c9219146314ab185ce0bcc5584a8d83662a32631c1db0b9d318601f83c498a719b43274c49a1ba0a6a622c4a11883010401e84d0844308840f84c29850219943274c2585020c6a610c76d1ccd22ce1ce88b3183b38243b74c1b836606c45454c0f8d2e1a6460c4ba98d2e32525d0c2e505252e1e02083c695ab02dc03e4a4fa1a21302452c8a50edd290e0d88a98946b0e7c2cd4a2d8e161db484f48d984ea197435248cd84ea0a4a3a2c66f05b510e621c87450b41231601c808490c70e4443148bf83622a3a45cc067087122de0608266916332ac3488c928f230af43c88e0691531dbc3b8870f0e9e0a6431fc63f097d229e05d807e914b1d3c26046cd8e0e1b32451ce031c2604b46d148a18362427a443c39f1ea91c0e3819064910319a4327487f8cc2173a438c169140d21b633685ce90d710a422c844c8883018c01680fb088121a606a80fa90c30ebc07d84d090ab3d94187484f823241ba423c8470d361a54630484798be1a5c637484390861a3c3468c6e908731c434a8c7290832104347869118bd2106638869b18c520fe41f88410d1e1a3464f4841907e328434a8ca2907f1a4434d8697195d20de41b8b9d0d1e2e8241bc6910d362e9a41ac8350d3a1a6434f8c9e906b20d434b8695183920d6613869b183d20ce0148019020120b600c81c690470bbc14948058906029a3f7c39308511fa63a7876e8fb319ac16b47bb8cce173a3d6c1a90b591eae3cb87070e920a5431f84bc8f4f02fc247479f8b020c523cccc6b0c12319a3c2c6070c1a31a23b3c0e912091ce688687968e6312ac327472581d223b2381c6d520e91c068378f691f6d1bde37b8c0f0d1e303237bc6930d3a31c235ec6f70d3a1a7c35e46f78dee1a443478c1c8def30a434d8c208ddf0e747ab46e98dd21bae34e869f17391ba65c1869b170d1b9e2e785d507c11b4e369869f0d3a) (ReplayFast.packedGroup 6 0x3b427380ef00d2032c0a6852311de05bc471414d8af6172c0a68cea81931d941b0856f096614947b885cb1fc233ac0a480c91c9505be283865705e619dc7ba8cae827701b40b3816f0af6148c292826306520f3409d88f0879b0ca467284751201098e19488ee83f3118c6f5416f80da0ca40fc87650ae605340b78ce107f223ba0fcc76507d6033c670806d0eca0ca42b9814d02df339c66684d711e905363b2857302c6022626684a5022501b62a1806d025204b40988ccf0ae6172a036c31d025201b41b3803f06c215bc192832706ca3d2c0948105007e04b407d8027018a3d6c0558ceb1a0e34246828a790b6a41cc11986e512521a9c172826280db331c1f58543025a04a40b383610ade02241bc8325064e0c7406083cd007e117408281f909aa1544371814d01f6009c00d80c501a612340e0842b015605bc37086df0d921ab4084806d1c8d1b8e0828d0a83f304a4264803f07d615bc06780fb0252041409680ab018a034c675814b02de1b8c3708e851d161b240fc46e3829604b409480ab00ca059c0b786e10d92042426b8de703f23a321e6c131025a333c09483cd0b97114426643cd8ae6150a11bc5c10c9d02262a18131025a04a42b980891bde1332044c129063a04142b78361025204b466385430ae60dc419282370b96022401f8f4b1a260c9c2a18cc707d604b405583610ade0f34370816f0b6a17360a68e4c879b0eb422e856f09661c9c6878f41201602cc34584d50a2a1a3434a8b6a811300fc1e680fb018a034c04445cb807e0fac1e7c3c5005203ea11bc4c7007e150c6638129025a0dc418e8327064a0b8400183610752121407d857307d615bc0138021018a034c06b808908ba3d042b3900b0c9e16342a885cb0b9a08247524089815601546758047029605bc37086e30d92042468784d7079e3a3474182370111331e2a18405198e04a418e8105064a0c9c8db50738422085468290731a0146de01f812d025203ec01391c91262253c1dd91b7137a06cc68051c5a3962712663d1c5099a148c66391cb8d2a270a8e4c9b300ce24c28e3c08f014612328e2c131025a04a46f7c451199d331e3b28543026204b409489c50a4a3dc42668fe1070e11448058dfd1bde380426b89b693af1164663454382ce15ec264852513ae04c4096812900ca0c741938ccf02be048c2a1844913aa3e86033894493af04c40b3857b099204b4346831d064e333c094806502be048c2a585430892275a62dc0151f412dae5b5806718b5470e13c830c9fcb057c08f4fe182c6045a768c041005a0eb48db49d7928e019c4eb40c7818e3b427d0c0290789392601580291c913b460a58131005e392e768816e9c930a2c3c94a7982963f947d0406d815a00c4725806d1fc2084c724424b94aa28cc0e88a7882b7067412581de81b7036c0ad446188c20e2c1f451c1936228440b48904a37f01ec85e85ac8f17101c3c551bd883a15128ddc0d302293a4612981e49d13058408b4de79bce3a44098812d1c6a041474451b981d2381a3d2c6350f4946de02081c89b8319242a283931b8146d62318420a3673c3426551b18bf607d480951af868a0de28d6c4ab09f13d967b2853882ab0dd40be4137826e055408f801b20c546ae7bd81e2904b018402e822f104946a60cf83e91e2e00ac16681e2a34f11541be83d6834b081c10181a50bf1469605d8459087e01fc00c8420a347161c2fd47358e921cd2778c2b91de1468684e8fb8a33f381c84ed0cf21391a8e38686db0d45467608c8f5ca337192c32182daa33309dc352519784f20cd415e44b98f5216b2056c0ad09714656069846ea16300ac8584009808e00228c9c6670c3a1a2a8c8c1190a71463e0748fb8a31b00fc1e14fb3817e3eca8c5c17b0695462612490b286970d2c1a480a69f6302447d851878bf6113c2e751859dc609aa8c1c05d00c6112a8c0c05f00c615128b5c10f22d545fe08782da8e63453439842eb976a0baa3f9c7f30a1e1f5a8bec64b0c860b628bdc497097d458e19b8966a27b00fc08044a989520e526f8c6711be1358e6b18d7fa2c635fc89e5171924e1a4448d4f9184f6429210bc1f7042d2ffe5ff85010a1a300276ac03d03813b4e0fb91550cab19542f54ed19f2203b2756c3051d4d3a8e1dd844c9d430eb425184d09bab373475682111d45374e7688e9f042a374a2d8c5b11da6375410a8ea09bbb018c8b84dd99bb23b546ee82131d5d3a9612b80a69bb33a9410782151bb13a966e782111d492c9619c8337164945e68a688c8a2ef11742b551758116025c13342438486081a464c4a711913b8e12182490bf53ac6121820282b7056c0894ddf9dc6377c10a8eb0a2e7065c104516f8d1a45ba82fc02720bd45c61c2802ca2df45bc4b24cc3998625628b7c2f3124d45b6126820aa2d70d6427c5169872210828b3c2db05ae05840894e09a2c21cc47045093811e424a8b2c25103c1458e6bf894c979b2f342a2516184f623228afc41908890b7616e82d4a2bb37042a2515b8cde45343274bab866e2eaa8acc77b0bd5451e1c1827e9a47451c6954d219a4634828abc1ad03e145560d68fb6a2a70b6c8a8c0df0c9d453e048808f06b51cc6338873084ff09f413f802ca29b0a0c8a644ef89de138c3275147a28e35528a6c2850059452e12981e0a29326d428589baa28f)))) (q (q (q (ReplayFast.packedGroup 6 0x174030805f00ce375c6d6840f023221ba003c00700d135761dd91829a93120445e4d33876a02b2693c52321090bc63e182f10fa5342e0098023038d341e2078f690a6d341610982111c2d33ae03180611cb11be610b81f722b21be221dc0670875338e193831d06bd333e2c1849911b133366c88df2998f36e4731812f1c0932fe04c80952196149428e8564997b45547e18216809336cc0244c15982a32e665e8cb9041e32fa65ec211042634a22d8c05d00c216c264fc097012a0d7c1aa4c2580c2017c1a68c24919f13241e348759092233c0fb8874982b32f469382151a912e6e2939098851700ac014828a8f530eec3d4907e96d700a42568b319fca151258ed01f187d2a9e030806320351b1e1df86c694f3162c0dc907e947f42fc03d85fa917f1a5c34a8bca90db2524411c96f01d223a2410c2f312391ebe34b891a8e7b2a9c5cd81af16391cc645f8b59035a2be2397c63d052514e621d90710a711c9e4b0868f12c91b967c7859a8dc71a544b0444388864172370c9630366285236fc50b14191b764aa88f501d22762364c66f05bd14ee207853a8d8709dc0fb830e8d6b21b41ee85e28d5b16342fd46a7859a08d22dac65d1fa516867de91568acf1dcc38245178b1a115630885fa879b05942b2438f8b421844505838f0ace25d41e68a071236145c22a854312b116861c786670d160ccc2b38975141a0f34503891b0a2e0b8434e89a505fa0d044ac898f0362150c7db8a0b0e0a163438a91b08acf0f34503891b0a2e159c0d885a08acf145c2b385a192b20be417b88348acf28342b38a0b0c2208d46714567879a281c28b82e11c161dc43878fb7131e283418e8ce28a2f0f34503866719ba283c33f891b0a2625640d885171416382c3b8870f0a8625d42b382ef134a08d41a385c505aa44cc3994567940e246c4ac81b1141a3edc4c78321063a24ec0e18269134a0974753454383620b9413a87da859f0b3c2e7451799ba283c1e68a071236144c4ac81b10baa199c33f858d0c2217ec7b3905703ea150c1998311131e461c13b9013064e1c644d2870910450b3e28b82cf0c9d150e2728f368a2f094460a451586a6044a289ca0d064a338a1c8c3910a7e10a226dc2d705b605848a988d302250416082854488ab283417e8ce287f3005c801438f871e28321ecc03701090f463088234879b28342e8838f8d2a283a1bfc3bb09950df6398802c859b11ac8c4423b88d6118c82b404b83a209e415e4047808e012c67c4233a0463d9a118cb31162606c45444171893e420c265803f1e95053624b8581073e166c207873c82131d9428c80cb807e132a064cf55092a3d7a062c4991d8502ae01f80fa806302ac018812f1cd102b624f823a815704c401840878c8a4502037c24f041501b632e81d1232d01ae22d83e6809301246cd40699b4238040968e10809338340968dfc806336f40958dae805f00c410a808701590016154877680030324193832502ce02ac036802f01960d842b781710dbe1ab40a6837f02120ca4264857b08ba1b7418e8105009201ac002823100de0b34034800102923402037c03f01d900160648327064a059c055806d005e032c1b0856f02e21b8436486df0d5a05341bf80c502120ca4264857b08ba1b7418e8105009201ac2638545007e0194119800506fa03b4037437d8bfe163447e406f81560b340378a3f148a103c69942cd89b634a2119c03f02ca23dc07d87b30f5e2394014905f209e375447883c5081e406c47f40058b5e00fc0b3836106f2033400280eda0be03ea066c1e503c20b347bd40058d5a02ac07680cd042208cc0378a3f145600141be840f07b5033673b8e511d2a3e5a064c327064a059c055806d005e032c1b0856f02e21b7c356814d06fe042419484c90af6117436e831d020a0124035803f072e032417080cc86fb02ac02a8e751d32052402583d10d69000602a80010d6a34c422a8d32819b03ec47588e7004e3edc10182090e16093c83e85f90eda168447d40c986f203ec0138f5a80d713242bd80c1063a11740738397091a0eec19288eb11ce23ec13b823f0531012618e803100d610ac813803100d208347fa805519e603246838d5d1ab6113c066837d009234ea0e9c025078905ae34a8a848213059c01784c90af60dfc067854f09aa0d842b7806d015605c437087270d92032c259816b00be0ca441081090d1a14520b5c167005e13242bd837f019e0e0c22e8f410196131c0b580d7071d05ae194838300a200fc016856708ba3d043c08106821333f4689814b019a0422062c37f06c215bc03680ab02e21b8439386c90196059c01784c90af61174263803f096605ac02883831e82159c06784d50aa2151c2898cfd0296042406280cd1a26017c64f812682d705ac1bf91ca82d702ac1b0856f00da05c4370837f029a1c9c39786dd019600bc26480550966145c67e8d851b12011c1be845502d60f6411885af138a3dc44b581d303ca351a1bfc167005e1324131c4050af505ae67e8d851b12052c22a86b4829b059c01784c90af63c7403683290a9603be0778904827744d407d40ef8d1e2402076ce531d5239e40b58e96819700bc069803f223103260188ff506fe01a2063d0bb040500be055806d065204ec01784b30ade0d8406380c902ce1d9447a817112061b8436f86c30d5a) (ReplayFast.packedGroup 6 0x4702910d215243647ec07380e921ae1a7c4ee521fa3f60c84193921f0d3e487290fcbd90d362f6a90ec69d17e9486e193832b23f61ba290cd1ef064e268c8fd91ef0d3e27ea90ad1fb065e485447c52178d3a29f290ac327065e1a7c476521383ea145a908c2ff1ef9483e8fd8327225548365d58be4a4174534016859511a5074e00981d29e7f18446d88f3f0d5948261d88deea40f1194210520580ba08ba901c02101f5480608780e4a22b0d6488a51c38c2a415a7b2c119092e2fba6ddc1b120052fbe7b291c296ff025c8a68dba94bb2dfc52e80e917dd47fe20080b29f2b3d4c0814dbb8ce23e546dd5157893e23742df9156a3fb276c0748956a3cb47944a551fb864e153c88b51f991c6097c48050d9a1b23c128fbc0e9092e3c143a38f632322260a8fac9e7120603a44b151f381ca03aa8f8c335238547be2a38557064e1af28f6c64b20e547ae13b87daa3d30b1427c4dd59baa269a8f3c9ad12460bbc4b04dc18b5a37bc6e051e591d603a44c44a5b97da296c0748b7aa3c70ff42d651e1841608ba8efc66302e213e230fc61f045d4776197832b0d8e04ea8edca0d135a05a448051598e1e429a8a9c4c1219e429a883d0cf0531375648e82ef12b50cde19b8f4498fb191c3268dd496d71a5c34a8c7c883310645b5406d85d201b2806c1592019380e0508e02a05b03048ac4c49818240b2584c05d161104fe09f8c488213127c08444438176110a858c025216143ee14291528dcf19843734a43851a290a701c3491c050bc6178880893db27b48834f6f85ce43ea655c589195531be1418c6e8d9f01cc3674d9587060e3426840cf9e6e033c2244d7b807a3dba6bbc0fb01fe00fc1e541b78c8a06da5a0cd7716820fc41f78d7a9aef36546bb83f31b05476607a80f101d53c1e240888787621112128c25103c91cee39d8f068fd315fc44387e91469475e28e809b1ef9012e32e804aa3ab149c84b4e8582b23a128e9c1db034d474629284cca39f149408980d301be13328e6c57f0b6947261a88db0a36f12846228fda85570aac07f51b181d213028c4c3c1078e00ec22451638366427a76cced91bd20844773515988be123a8abc66d09f145562ad855d014d454630890568a2b19ac16b851505b545262c6859104152d262ff85f9049e189a4f6c9ed0a0e2d224f6c9b50a0226da307c60f13da2772467c03f119d451e82f816c98a71614629514185163e4a894c4f901a63e9288cc6111ecd431601f84c91ea60402853c277053142163998f2a945b28b414d507385b20b6c1288e04a0e309440f3475f8c8a1314153867e8bd3103c3af85e8871315fc51a409b893e420c265803f078a00a41c4838309f2058c088809b11a5382613d8e08a08b41442fd8f3f86663cfa397c1b30ed61c1c397859c910f13f4443502985d22532587c68d161d409e339883e996732cc513502388121222809d0c713353ed63448fb4a01313a47f0500384ee44020aac0bd02a93a962e28e90859b0b343454ae388c63a9256dc051228d042e0858adb15c53fd67c983e09fa7005c01380fc9f8709448124aeb812240a256dcaeb02160e6456d4fad807e3eba085c10b15d53e7647e89e101d225727c8c0b701053e3e07486aa99af335c66c820f19a53dd619a833b1809116622c8420861717ac862830a9ed309ec7c890449ebf035409048a7806e229a624c0b7006e01fa5dacf9307c92e7e0d88c4885d70bac5da8b9e9e9700ac1018209049e027a794c1b11e520a6a68ccd151a3207a468b4f41804e00540e24f3f83ea0c2a794d0c90b3d3c660d887da9d4f11342248ea5870a10a274cc06308c63eb274ac48108993a368948a0f13ce13f44fb4e8b82be049a742cf430ad53a0e322864d05b116ee1e985ba9cf302840f04d9596823612115c329045510d620784350189013e0278d949cb313942338e589cef03047944e7584ee06cc36181f706ba04bc14c4e69893e0dfa731c0e921b2130272cc1650ad5394620e85fe9b6702ec03e49b18c96190c16b46f98c0a160c37c42678652099a19ccdb313620ce419d89829c9b023431384650bfd392e20b90569b2b06546ca4e4787060f82720cf190656071a71dc0410b5640246ca4e118b321772706c051014e00941f14e059ef607826f7c5870b592dbe1c18b6e9bcf11742b985648d730c84058831a88a70a0c6318c6e87af114c12086b8801300241eb4dd5a176082a6e2c32704dd0e462fd83909b7b03748a84d958f26429a6bec163022535e6231839093af10f44eb4b6f87fa02ca5a0cd7d07da362a599cd79165b45245b7850f13b92cae0188d94964f13ac270864e964b2c945938b2d06762d02592cb2516560cd459949b19b6637144d84db39b6626022dcc57f0b71364e3b389e8997332e47118d93042a38526ddd14d2111367e49a88e501d224a26cccd991c7536766ce8e410862367a6cec433085a3672081c03f020536e6484891501d2238a006cf9d001200341eb4db3a2c625a23b3c76712c936be48d890f02d2238a070c0e1023d36b647984ff11e92eae19c8baa9b432a7c60d8aca9b370c9419480fe9b2317d42244d89921e1a4c49348dd893e314a448c6591e7d21d634a868d11b916c619b85b09093125428084bc80d3212443a8069112121ee02e805f028e206c43a8dba90df1a6443d406980c6)) (q (ReplayFast.packedGroup 6 0x404a855c17b0af52ea605c80828007000c5d44df1800637c21fbc00307ed1b1600186c4895b000c2564e41800639021bec00306f9429e001920a859b000c1664b7f80062dfa848c00323b141e600191549d33000c74c40eb800603aa826c00320993da60018f689f3f000c7cf4e3b800638ea83bc00322b5418e00190788d4f000c3534233800608ca768c0031da1413e00191b28697000c1a550338006462a7d9c0031f6537760018ddca00b000c8bc4e09800638227fec003228509fe001827e9fdf000c8274fed80064532402c00310090a1e00182868883000c22041078006041a42dc00310b53d6600190b09e37000c8594f13800642aa786c00320c53b160018fec9d13000c7f74e7580063c6a053c003014d383e0018f12805b000c0164dbd80063c326d4c603066641426a1c0e9129d333606d82d89863000c83b488f8e9e2122446cf370b9d222e2bf865b200922261648e888f031e044dd869b1385219e34d8c308f03152c3c0483184f63fd2036c11900d920be4cd869f137520ae105806f049a1a2a413c58d230d1e063c089b48f8b0ccc3ee47819372178c809880b130a209c4158f2b09f60ca4498894f11de1f140748781214d20ae2f190131016261441389bd065220ac1b28f670c221772415c931129e23bc4e08911198e1e7a413c3252025202e19390128fff1a6c4dd47f58fea382a3fdc03b03f51fd68f78770861b0ccc18647e3804e3d623eec66707011f561df876109a11f3e042881f007237ba3e2c94f036626f23e0c64f0f6b000c7fe434f869e186434546cb858e056a234c3a909950e86069811280a336f4089404d86f60e8200dc3db1a8500462948f708007202c00182e100221f3c76287c48023004419287ce80230abc84880038d961f540018da91e56202a001c7d5000600443e782fd05f617543f187dd0f8a12542eb801a800740cc3e782fd05f60144026851f0cc613e424990eb0005006e3fd87c10f69000e819854f0006223c347888c802340cc3ea8527003619fc32291d10022132a00dc7d50baa1fec3e782fd0faa175c2938f71003611a43fa8831105e20ac413857f0cb609d446c86e50e0a0e5c66682948feb1f3c17e87d50bae149c7b8801b0f8a1f063e090e90fe9006e819849323a2000c3ff90df0a4e00463e7801b002210142bd817910cd1ffe234888d11121a3c24c9033111e152c44547cf8f9e1ffa405c7ff0d1e202a31fc63f05291f3e34e87ce8577356415d8d609b8707b46944da98a5240ca6bdc58d0c221eea666c0e709a5331e3b487710e2a1bfc3878e74987f1a5c61f4c7d849a31f25fdc69b17f52ea689a84c71af51cf63468ba882631cc439e412d82623332095c12b025e04b4707412b996204ac6e146c580be1b12098ccc7026204ac6d451ef8dfe085a006c0671961002e8d880e9220d0026006800b0011477e32791698a7e118c8b451c38d2e32428afc095063e0d6a8abc25904be2da23cdce0b0eda1e6c87b512d8a46134a6f8cf0d09a10df66f8837c895f126460444ad8c9e12bc256802c9c8319248f94b0d8d1615b2568c1951c812a5e5868a9704ba2b4281bd037014a2ada88cc1590af5433e2c391c31691393e2638f2e9c8b160c3028d06820705b408185ac8b9b141c4fa415187a601220a7c4c901fd052e2ca81ff0bf505260a4814f0296054c73541498b9a05240a88e4e8b9b1734722502b8ae612227f5c50113c90fde03083f69f9b030481583271fd53ef604780a3091d167e2bf81b10b3d3dde7e68676955735f416f4a4394862aac591c1af03622c8a7abc68f14ad3d165478697152d38a648080e912c118be7118e2d0c5e38a2682cd05196139a61d1915e956f03042474aaf9a422712556caaf156e142c5564a35836643ba0f9cfbd03e522961cf88a514692a0e2248033088917a624c81190bd11cd627f8f570e6a0fd2531c32f064e2a0c5314e138126028c0be48978afe225a541c69d1505368e30c85fa98bf0d448c94c0b9fea173a564c4a501f521e61bf864920fd1c4e1d885e082e347ec9078171141e1a7c43c417190f21a7c8f791fb065e0c84195817110f2486c7098713131e485c4ee8119092e44b4686918e90f347ec19389a510f247bc530c327134521e6193920f10f21a6c61348798d360c9c195832f02e221e43898c0c90f3486c1978321064e21e48fb88ec90f31a6c90d832f06420c9c27d887921860b845308bdb149704648c78da30e0921e690787d3864e26ba3c0d0cf1e0914264a789590a12254a389c49f0a3a435c65191df18e60ff41ac46a39702292c08c8b7280db47c4389806c8ae31474734433782be048a0b8c32702e247ec41a4171a42a47ec19783272432486c90f817109f6430c1708571066e039c07490d718be0c9c8fd92152432486c90f81710d3e15c219bc119066e1a8c7dc457189f6174486182e102321e047dc870b0e0a1c343b687150db63d147bb83330ae22b2460c879f0d7a4464369478181ce03a486b8781181505c690f921b242a48648fd832f06560c9c910817101ce03a486b899e82e305c44d247818d3630320b8c5d5244621e486c899f0fa6147486b8ca302e2455c639803f01ae1e0401652238d36479a910d219242a487c90d91fb065e0c9c910869f066f0cdc8968fb8866f0464382870d0e2a1b6c19b8f77071e) (ReplayFast.packedGroup 6 0x36746cc8e38a4f7334c0f48cd4a4f300a41e3525ba4b6284a8fbc9230d36246a8e3c58523ed274e0d383f70b9d11de4e189b308ee26ea217d1c7085d27364e98a0d08ea273293bc15b1d4a468a92ec04107892abe92e8aaea4eb132c6ae8dbca4e71a3c493527182fe0de2784c6951e11274e239847913a54976690925c9a7f35041f78d3e9f3f37bc6ee901a885f123422f8f9f013210ba937cd4507e634fa726ce4d0bf549b679b85c320f9461605e9184a4d73ea449250f1849e080a80ec5fb0bfa018c3da4ef19a8e43c469b4d51807e48b2109cccb04263542763c03f078d397e2d5901c9cbb35141f88d409caf35ac6a381ed1ac10ac672b82b11de23972158c2b50562397a72bce571d8d49a65108a0b8d2e282a7c4cf8906f1407680e83c6a4cf00a400c80fca4cb3d545aa4fa98d2a248a0bfc09102fd3e267d48fbd1f12123a0bfc0a102fd2da60528b0c8f4702f43d1817e96c32da434d8b60a4c734c469a83ed1a5d225644a8e0aa4c335641f68d5aa21f10cc887504981824122154c1bb037e0aa292fc4671fe949566b392551ad14976507850313ed320e1dd8488823b04744e143958c960e52303c6070f0a183427f8c82a4b71a3c50b52598d1e260292bc68f13d149561f68d649f5302947d4436f8aa649242bd911906da0dba738c2490c451bbe1ce8e710ddd494e7a187a6a4a311d439ac3990e694066294849f2032198c65183fd225148fe1cc83d30e693a868318fed11a529e63d48d5d07763a8443580391be229e403e8093017610a43945007a232401a8aec4a122ba0e142a250a5850210647f640eba14a03ac83b504da11e41348454b8d88662e323d6c57d0f5931760d4821a97d33e6c03e84850af52d36129868a948b11842224647948a03a45a644bf8c7612fa2dac5830c1a16d2037c64700de0c5c3454bdd97ba141c5f44c2f98ba141c6175219a47e111a608c461081512be60884aea3e30eec845515d89424572457c3af23e112d625a88ae9807300c3478c04a42f06c44664639852618e433b48dd8b0a2372714c69d142509fe1d6827e98371c944cf40f581ea03c48314b15983636840d78b148ac338a44f244318ac210c28f8c48121be35e4222500da0fe357490b87a890e323ec43889a6993f16148f848b18682327a1c8c46307211cf639e88b09c9f131c90c4387870e393a63ec0bf20190c5e18b8c7ca043128c81051d78cc6475a5cfc2f3173d47be8f78a1a8f1b2624280898a884719146054105820a1e34211524f8d2a3faa926c39d07362722567c695159d46363278793098e46328afc50d13d141361d7853085530aa46f84c07812e457a56dcadb209912be2578c069e1325f41768922976f04548dd84a509992b3e7848acf05da2eda1b7c17b06dd492e34e8ac29fd73fac4fa515b8d2a456a424c0e91091492623f8487069615548c98e0ea48f1a5c5ce524584ea2eba921c51b210d49061d7844c9d87125c76146af8d5e242291fc01900f9295634b8a54a47b03a4527523b820a423a87ac63721e9143e2878a0ca4730eb413e86b8824f152c093523781fe32c291ac2771ee9223e8c780e9111e1c32919c0d31af933460508cd0a3e716a48f952318aa6029a5edc69917b548be8d1901b0c2e1082916d13501f948ae3358aaaa453037c16c4ac7945e2ae408c8ac6a44f19ac7fc868b04a60b7a912c4ab22d548561d692148dbf1b7c4f25221808a246290fc92724371a3c491521981b244f2587c695161d485e2c4858b0d7147de321864b0c9241cc0698113014205848fb44ed89da422290ac585077e4552907c1650ad1483685f914b0bf5415e06d9056a4171a5c51951fb81d224228fbc58b03c226c28b5c67122d547ce261864ea3e3162488a51ef93c214044f84ffd874a3ff28ecc02b003207128e1ce831c091e3623181048917122c3c680c106f104162508104a3671044552410d8cde0b5c16c81dd021a2382410c82112b5462e250864ea30f032c01651559b7a41da7acc351014d333600c8f588b1f19242c784cd0d7303e48aa431985020c6466686b88197032c266517988b63fd2855ce0f2156029a06ac0d50249194e31b865288d711ac11a515b8d2e29f2282ca0d0a0a27d2823d0471f714556079802ca29b155470751078c3a186c05350af8d2a470a82bc0d3000d40f606982daa02743ec8b34f75892a03a488384bc9a1b3fb43274bef8a3240f2000c133000204d25e9c11909322fba5dec433215d2ec63098615014d2eae5d58bb117563dd45e94baba41a0cd45d58bbc911b223482b47ff83ee1ffa663d0bb041126de7c98786930b0bbc4a7459d8b02331c2ce485584ea43ba3ffc40f0932046442a853c8f0336ac14d443393861ffc8a687812026178c21985250a9e152c79582e1137a23bc18e8985129e26dc4dc89110362126408c8d0d1f6d45363c090130bc60bf479585250ffd411e08c8d0c9ff341a43454efb8ed21dec7fc4ef79b7a133277ac091208d37963278f8d098611126f1c5c50b7a136a6f0d0bf0bfd10ce19490128863157c053436fa326029a166c36f059910be3da8600885b10c4219842f085a3782219cef50866378a218cde51df610c477b4c9f868e327c1a541278aaa049a8a1c26f045d43ae7f78c30a167184435d4c0b8c92193460550b19a8623ba3c0c781063a))) (q (q (ReplayFast.packedGroup 6 0x25f253bc695174d29c65b38b47169e3b0c5ab4a698bc238e42038fdd1de1295e19490d08d571aac8684a39865e09a2357c69517211aae19486ab25821abc51c86ab25824bb251cc6ab05ce4b0417689088f572b5c2838ae48f3b03a4366c89f0f5619da355c69512fa337434a86ab21a24b043668aef1722313c1938a7118d62d3c5d08067035a1c2c37e821b03ee0c745f646cda5821a544b08cdd0d2a1b34480868d0cb246e4387879d147219da448c583112128e6513854f1fd51b3634a86ab21a24b048ad924723721a5c3858aff18ae326c37e832716be019c0d68df904351aae96092ef21a20c9c34a86cd1bde33749608b7117861a345e88a570d2e2f2c0748ab5072e2ca40d686ab0a02153c5e346cd9bde0e5c66e92c10ce61a5c34a86cd108e20fc8ad8b9d25c628e478784970aae3222366d0d1064e1b3251cc0e91ba246e2366c6cd14d21a543468def0ba60e5c93b8cdd0f9e2e3c6268a39148e2a1497885010a9e29da626c275247a14044fa8be78a9e289a5c7cc6915de313c5a78a7103a206b40338dc694d31a5466e90d125820c9c5c78a510f9e2c7c03392e4909f31345f3884f14d11b366f786730bc21b343468695117e3c245e846cd8ce617846f78cdd24ee4b0432c86cd1b5245442ab81f88d9b1a5433988431aae188428686cc9e13154c8a8854b1bd533767848cdca5e71a5c34a8b5ea5e319646d58ba09e133c24975c3b521be19242d64f09a1a20c9c78492eaa5df1abc17692ed85e62522975c69525824b5c2c290f512464bac387879d0cee173408487650cda04ea975c94312c22e844be4baf84ee2eba974cc7302094b9e0ac8f0c987f2e447828b96974f143c61f46cd8d1a2e9c5428bd10f2e03a436652e581fe158465852e3917e0b9c87b879722b61c1c17386732372211a5d3c68d0cee2f441738ba6a5c303845e652df8d2a17362e689c299871a5c66152dd82ea05ec96152db800e456a7cfc04523622a924e6c41d22122d243cc845f1505062e6f785871b1e3d4c4d38619139a080c7cf402f831600ba96cc325185549b6297926d1de21714413515f8d1a457c4e352d78ce6178296ac5a52319269e8d1907d040602946f542f5923a0bd44d352d38fc6080a897c66b1ff12a5e02e808b225d29b65368a96a5a3161c00e52cfa29622163f18f7a8d6b163430886b490df21bc44252cd8cd64b2e27982de846f3cbc11b52a1a54208228a1c06100ba022c04b914296d31aec10381cb01422da273acaa71cea37ba964c66b01420d4c7fc52ab9fde4aac786857aa58f18448d152c3954e185a94fc3531eb1095e1a88256a44302140418015253d3d166ec8ef11e890a260478288a32719ac39982dea2af1a7454550bb9f2206442bd4fe79406103c4ea4efb8d2a2492062c7490eb648840624e0b8fba176a613cd4103d2356a446c58d111929b68ab8c2722ae29b26d4c5870cce18442e9888c95db3bec7054ae78756444a30bc6190c2e029a1e6c6670c221a2c96183cc95c31a5436f404b809636a48e640c595ca2bb457080c515cd20ae85d882a967f0d248c94a7384f23f9a536c25b167d07d6187906503ea103480d4a6b94e629ac24c8a6c9c83192c72052c5a4da178a961c46322a14b0619290d0a57f41f441385d31e6d2bce24b8af2a57b1a545774e0f8d2a325a5fdce0f0af52f0634b8bc097ef2fec5fb4a73892e125453952bb8d2a1a5c5fa51f18d2a284a5fcc69517f129e68f88a78a5731c4c2d652b7876a178295ac7131bdd1e2e6f7878b1de14ace66e8db69c07380c35b5103864a434488144598902116221ac4750869477e333858d23be4542958d2611abd4abe67f92ad92021a7447652ab9fde112200ec01d0b592fa65f48e94939f0e644e752a9901e029471c4c1998321a7434f8c909833306434d8c22a54f17fc2fc86190d6d4a963358d7d05b136fe917838520352d3634e869b1349229e3e487b31b7e1f320f3c1e720e22d3209fc13f114e15ea951c6bb03961a2a950c2031eb60284052861916194a7e047811e939b006400b86190c2e080c21085fe88ef273423b47ef90d600dc6d9807d088a024c3f75281a1264a046b64e159a0a385200ec79300391a0e34191b50bf114f624c853c985f30bc280850d1869311e8498d6c982330442224bdb8d2a2f6a29ec1190a7930b66238c2d081e30f294ec03f006e3a5294cc6950a093d2e05281e69dbb3b744814d6da23205f42bd4c819ada32046b94ddd9bba112213fc3bf04fd32061f78d6e8fd325c44b7897912da25dc3f48974872b19341ca45938b263d2c94c47998122024c31346078c0e1e6427f8c810c1232126c3cd8d07e2361a94dc5ff21e217e277fc68f128d3b765078169135d312e34e86931895179e77f8edd0bce3c0291cc64d2472132a20fc029083d47068e0868f23b52cc62e285fa901f080c726441f883e2cc2401c80f0d1e200a94cc41b0bfd337634b8cdca52f1a3c4be529592761a444a3529388f22efa948c9750d3625f24d9c9b513660e7c4de528f90721782946c4e510fd4a2e1ce8d64956f3f7455b52899a6a07ac6a2528792da07444e8526fa4de351a942cd611abe0fcc6ac52838af60304940c45d091949fe509839d13c92c9e2df8b269e9319b47a49128a4fb1a5c49250f983a223f271ccdeb1691367687c8ce49b33) (ReplayFast.packedGroup 6 0x456c423879d173905ae81380b1800e4bac05885d3000d02c6058801f0d5619cc87182350a9e152c18e860313c6448c8f785470f1a160c683853b023229aa058c00725d61aac96080b1068e05aa058c00702de174c0588265003e1aac897878a82df02c4003801f0d564b042e98fdd1ce208d40b540b1864e4b0400380b101fe007c355878b068e19ac2a5857506f20c7417085d321ee3fe43cb80910e2e1d243ad8695010615849728a71187e240468286cd00ce213a058c007003e1aac960878b064e174c1a380ff0a9608d43358681055e0c747fc92a3066e024412980831bb2367c7158e311c3e38dc7008e2103d20752003c3270ce61aac00f800702de2ccc27d80b082df001c0b7854f25bd041691d908f07960e14082416f86520c9c0b7800709f6007c3558673048602c63f98d21063a127c2f080b10995090e00392c10d56007c0b7831d25be1d940848bef086203ec01080b084271284970918a82df457c003c329000d031627482d4800f0c9c96b8585018a007c3558673063a090c28c8dfb0e66001c960867301fe14cc34a856119cd040e89a8102800f1aac00f831d02de152c2aa81230a9e03141218ba9258219cc6fd86a701fe14bc00382131a6d05be339883f0f161aac96b8585018a007c18e82430a324b0418e8dfb02de48545f7478ba58205ae8b7816a8c2b16b48df89b088ab055c16a40b18b0a48540588518818b0ca419386150d564b5c2c284550cde007c18e92a30a32031433988bd0e67485488946158d564b5c2c284550cde007c18e92a30a320d1c06292c10ce6153c2aa805122260efc90a802101f618541bc8e830aea133230ac67325ae031422a91130d561614337801f063a4a8c28c92c1077e485401080fb003e0c741b9869510f51156339883f018a0c7422a86148d774ba4845461597de4b040b74455a5ae031400f831d0d561614058851908a905be339868d0d2a18847c08d57161e321c5fe827702dd115643a9214818b1aac00f92d70b0a0c7433780c521c60d1c11a92a306f23e440ac85ad0b8a3d4c16a87331bb21a5c22a8e57151d11562a78050818b1aac00f92d7063a19bc33982e108aa08d495190f70f2e031429985850b5a171440f8f44818b08d42a7854b0a5e16142d685c5072e3bc406245198506474a058c66f039602c410482070d76331c0d180a508a61b2427a8c0a88ab4b5c2c2831d25820b8433985ad072e1a342d9869510862ff47318a84867f127c84180cb067d001e00388e488631d94084849f0a320cfe639916b01f502d68998d7d05a9007e19f801f0ce61aac6f780b5076a161c1d68aa7077e3fb446992c522aa114c1b0c611107d0cfe3398def256e02d605a801f15c102d619380b4831b3bc43d740b5865237bc05a83b9154e1aac1d38fed0ba6101c00f8587258210c40c68ee3230a09ac04780ff067e0d9c57f8288867f1f3c5538fed0b0e0c7419f8027023e4b6a19fc455095906362188def016a0ee455386ab074e3fb42e98587031a0c741b4833f06c2009c30a866b15fe007230ac01f204d0d8690687d925510cfe6f780b507722a9c35583a71fda174c2038587067e009c90684ad1de20d8219fc6ab1bde02d41dc83a7154e161c80284311fda007c8138347254906362188def016a174c20385870d560de41a1833f068e0634407443186e210c222ac66b101d10c61b984550f9e37bc05a83b9154e1aac1d38fed080a161c061831d14d219ac11a922f0c9e186421892d288ab0dcc6f78aa7016a1aac22a885b0f9e10142e9840701860c740c682350c3241e20c6c587031a1aaa22acaa70b0e37bc1d386ab07723fb42e98027241a12b43c583618cd62c3a0c6cb0f1de2113c0c5c1d91c9902d61938329031637bc7a98d8f003e161c35592c10ce63e543e792d70cde12240c6831d016a3b8c8c2826b06ce3ac404791a308aa047c2e282d5010e0b5c97084e90c29063618e8ad6816b14cc18e85e506c224140bf8203234637642e28d9f1cae38c47218e1f1c5602d40c64905954e46bc1bc80c31eb62ec48d146158d1a001c482418b864e0dc496b8def0d5619cc00f8533063a2b5c3d7866f0b0e3bc493682c31191007e6f786ab003e161c1df8aa7075a0ed4339818b15c9007e193801e8a8f272428089ca803f185433986ab003e37bc18e8b290ba62b5c2a389ec9653161c55386730bc20ee41d382631fda0da49278aff8ce2360484446159bde18541b982628c2b19cc00f8def0bc23c248af401f803e37bc35586730c2a2b962c383bf154e0eb47f688d3063a0c9c1da85e10cde378c95f46159bde007c1df83ad076a161c55386ab0ce6062e2f083651fda234c3379155004e076c555401f864e37bc355831d003e08d42a5818b25ba098a00fc01f258245ba00fc327003d05ae33986950c42210c2b086cc803f37bc55386ab063a007c11a846b0aaa152c0c58619080e42aa00fcae51bde007c2038d6a803f0ca418e8a69258237bc5878ae50f9e161c35586731f2a17846c78f530cde151c96288270c2a17141018d230bfe461400f868d165605aa572cdef0d5619cc18e837106e6098c2f08ad715ca3c245874263880e098a572c5e10cde151c9364a698ce637bc56b85d30b0e38e40528e4d089e29a256bc5870bc2363c4d386130c2a37ac10185fe94d329a45874ab58d2a)) (q (ReplayFast.packedGroup 6 0x62e3328a6b0506062c8b34a6b863a29c440780a114d52a162cc81c3252a22b470a442f85c216642ee802714e20b8418e82851cf61994809919b20a610ba538c1e122ca49c2217d13713660d145e68562839316640098025078e0084080808b012e01840118ddb085e29c43eb8edb065e1efc3e181c90366498a538c08b0026025c01080611bb610bc6ce87d694d70d0c5114a69850a45fa2cbc0510b2e044a533c6911465036e06d821294b331cc8104a55846a0d1c2358ff91ce249c251dc46b0ac9288e89b8d5281b719248cd80db1799105e049841708fa2a0a505c5251ee127b623782d893c71a6c50c49b38cca225e324864d20251cee1cd873b112d16760d9859c9363125427f88b2920b00e46d940cf9e6e033c22548d3a0864202456c1b31fed216e3778be5246a299a42bcadf15e21bbc57b43198cd60d3418c47ab8e8a034c8b3450d9f462a0a280c7ab0a02143456c482d8b322c5240dcd930d1e15823d2c4ab24011e6e56e839d15dd1e3e0ba91ae8efb0c9c6b14733980e17044d846b58ce61abe88188428d4b076c8b34255814a09541f085ce8ceb018490246599ffa413a2f5cf7f159242622d9c00f2255141e33684a7059d12d62418f78893b100c2e7449b813e17ec100802c801f0ca400743cd805620b21afc1c300d1003e96092ef001e43420dac2791291003e960800e835712041d7852321be44b42bd8d791f36111a007c327001e0f340d586950d2e22fc8708b5e83573534007c327063a1a541e6800f117a0d7c7f98a94801f0c74456868d079a12d42d9854f0b3217944578b8d0d2a141c69c85810856216458f8b931716215c5bd90f70f3607dc13c8797036a06ac3c7877d0936127424c85eb001e419a283cd3916222db428386b4896b0c741e686750d5e1ccc3d286970a862ba413a86590b0246e43ce870b0e0a1db425a86a48f4b150c90547338d5e19d41e68a551782160433980e90f3a2e7c55646af9a9a19d61e68675156a150c87192bd04ea19642c087330d2a153c4fa4675879a16043d285b30a9e1abc32c869516f619d45c947a58d2a2dc235ac6770f2e2a6c3b58df68ceb09e439943cd864e1ad43d28a0b204e22b418e92f303661a5434b88bf10b62fd445e88cd0cea1c142c686110e2a442482283cc8f4b353435ac8ad0d6a166437187a51446153c4578bbd10361a545b3481b8e5e1a543cb8c850a0e43da3d2c68d063a338c3d2854f10361a544a1481b8e5e06cc34a8797117a43dc14984fb0e16234c3b6881a8f4b22b47c0872f03661e9434a879717fa19dc80184fb072e2fbc269911b253a2fa2469c6110cce2cfc8a885530aaa209c8558f368f4b06cc3d246b591a62414339859914161a5434b915b107e211c3ce86751e1e145c0ad86b4920b3534469c8d313663e044828695169e1e7452349b38e5e1a543cb90f50cee241487148d38b66152c46989058a9e493a469c69521ee2e445cb8797092e1d242b084bc915b16643399103115922f613b9244915b43444278895864e070a447c5550c2e36c42a98f5890f706bc10d48758b1a41da427c84f21a11b9613a86e48ceb19d434a88bf16be1b3464b485b8d2a2fd431b8cc31eed21560d980671b95213e192806910871b8c1798fa8903728648b189428fff49344d943cf899a032c1e784ca883f128420f41a3877649d2037c1a300dd1fce17292168fb300a491245198b2214621c8c649072111a625184688f9f462c6f2410d850a04323d7c66f1bc51e361a3922a8b1f16442c7478b814a433a35dc12923c91a0633985e9a2060c02034c329064e01a21afc1b10a862ebc3ed409d8a1a1e72034c67321c6440c35d835f046a01a418e8d4d0f5e06c434a869716be2fd413b8ff321de282c3088c9680d3438c35d835f068e08d4301854f0a960c7404e8673000e1a542f485db0f1a206c03488ac8bd3438c1af8347000e19cc705409d8ce6440c0038e0b12be1604340878b013a06bc5508aa3154a17a454e478b95da22540fb8b75081e2dda340cb1714762c6458d85e916250d7e35d90e306be1a043d7867303621e2c19983410d2a1a5c8ad88bf18ae2fd45af92f120063eac27d8397073e046442383cb19111e2e0d886950d2e22fc2a18275141643bc3ee8c968d0319cc8818d4c86bf0c741af86810f161e368718553167e001c33986bb0d2a250c397879721ee13ec2aa90ab0bc51e2e33991030dc51d6e18083788d9b06cc42a46bb800e42bc00390e30d761b342a7854b063a2fe413b869516ca329462c8a7f18fe1ffc64647338a02125488f46bb800e438c33986bb068e382a35dc00721c61b3418e86bb0ce60d7c3408b3f0aa61f742aa903301ea178a35dc54f0d761a5453f8c7f111e3192366c67322061a545d146bb94b22fac5f885010f391aae0d88b1e85170a2c4314681800e151e33985da8a771a542b0452f97ba14045ef445d8d3a2ffa218c10f20e5099622e857a831706740c54007800e4342121c49523310116260804523fa23da0ead1690bf105ae6138d3081eb148c5fd40b18c9203d426840078652001a00fc64923d9001e3558007068e05aa003c00703aa0ed42e980b1003e1aac960816b08d64b2418e86bb1a6615920eac1d501622b820eac0070ba602c400f86ab258205ac11a846b0ce639c4311817f06f20b840b7c6950d2e) (ReplayFast.packedGroup 6 0x250a257c599063e0c9442b84330aa620c44cf869d095e22cc59d87a31825267e308882690af0c942cc868f0d3a2cf460b8a9d0f4706bc3774767864a279434e899e83df0b84332867f0a4a14a427d88390b3207bc194873b23ce2ab40d786ab092e1a3c54984330dde0e744aa8c1d21fd1aae4a982ef133d07be2cc81c305c2199433f85250a5220e407f81ef0e76479c1348559035e096c70b86ab12a625543778d428d570bbc60d41ef85c2199433f85290b32177429284fb10720c7406d81ef082215844f28c75097a1d343b68ce90b4507be2cc92570d1e28143b38a431e0a07bc3a88be522b22e32147c04305c20a3c332867f0a5216642ee89230cca19fc292827b0b3220e41968529064a13ec9258af3061a10cc1ce84bb0e9a1db42d1859b035215f4840864f226a3334258430d8d1e1a74569428f80861aac19780430d560b84332867f0a5216642ee852509f61e6c8f38aa5155a24544888497073a22cc7cf874d0e8e1db438a869d0b462a7c566828f0d1e2a4c19087dd15722b1c186479b80860c9c355c2e10cca19fc292852910721aac19491e712221a7441687a28d570b84332867f0a4a14a441c85990f36479c48a868f0d3a2a7441686aa8f37199433f85290b32177429284fb10720c7406d885708222aa45778abf0f3615848a940db9072155406d48578d1e290c42b4aad9232255c17789a2933b0bbc4ce4aa58ab2238a54ec4331809010e021832b15392a8e4fa8995246a2402550c69b0ad52a760218a95864e1892549c92722622592542ccb30d1e1a6c50847a395861aae3778ac48263257c0d88130882310443558a94882306bc0d98aa885ab46cc20881af1635010e02182d50f46175417086650c4a166473d8a6b84f60cb425482ad11933d04420d1671f0a42e416c88378142044a3d1c66505c2149c33f46598c9a0a0c14280cb099a196407d42d58086166416a85dd19ea0e3a39dc92f05de24a2312d2230ad7246c4d282ef12b1156647682ef11cd146634f890e89df09ec332867f0a56115622a80f30ebe3dec8b344a99fa6115622a9165207a459a22ac2d905ae39e41d042d580861af2109c66505b20b5c2e084ee83df0e7437785a31ffe31da021c3250085056648d8917123e244439d891280870ca4021413192be06cc549412d8cca470c16a404385c2010c0ac86651fba3f5c09685d51cf629542b5412d82623dc42cc82e10bba14ac0968235068e1714062412d9ee204c429580431fba16642ee81c305c21e8c0c580ff1fae056418e866503de129c274812d1fb23964167807b233504b616a82d91612038409689010d3623e20f7cfd71fba15a2098c0431fae3f742cc8f7105c23df429385dd0ad6036e11a83470b8a288a021c04301b616640c580ff05c20de41a381c31549036e2cc831d05c2010c1bc8347235e3dc43328f7d0a4e17742b180db0b82084a085c0ff153a32c468282151c45010e0ac831d02fe081c7a18f710cca0b8402185d51cf6149c52a89ed068a3c3408580ff0b32070c0988aa4821703fc48a8a8523f6238a021c1591ee20b8422a852b0086042c1a380c482173dc47a1817f05c214ac2cc85dd0c4a13a48cd928c80873dc422a852b0b32070c0ac831d02fe081c2ee85191e861e9c2e285c90b8208d408581ef0086156478684a9072e11343ff44a98b4620dc42088a90d661a6c2b040439e863dc427d8aa3072e451407f8aad156a010c21284a9005907be07f81af03de367c66c410b8b3217742e282350b823dc42958f430f4e05fc27d8a6b0ab22324786827302162a82535c92714d62a8c347879a956b2ab422644558b32070c1708f7d156a11542718347243d2ad61708f7d0b3217742e282351d0904c62cc81310d222c8a556cad51f2202dc00c842915052a860c58a7082170e5c226810a94e32454471800b121129ae2cc8691026128fe0f78cd893db199445681e108ab115451148ad804e0a0c4f644e3836e138a0acc32902b11a96489839f1229138e6e18d24836f07bc0f58d3a831722b4550415983160f447b8818b0b1a0b8433281590d4a29ac170818b1ee216342ea8a3f02b21a947be831d1fae047c55b8fdd1d6229c455682d1036e483c8de84e2955b0b840624aa38b461dbc420874f00891a967eb8fdd0ad505660c5858d1ee2199417086a502b229ae14181db09cb13bc16d415985c21a947be8f71031616342ea8a3f063a19940ac83451eb6047c53884e50c260b440db920f237a408c271c5990782070c23b87ff14d63aea168c4e305a113962c684e50b9d056607f859903860b841bc817f1e86080c0ac8f0d15462a9640d8cd2954703fc2cc81c3153a32e4550c907036224a254ecc151b3d29ae2cc81c308ee22b494489068d4b3dc40c5858d05c2175451f866514d60a0c3524a6b9ee20b840c585d50a56163451f831d0cca29ac1a282130ac52a6e6398d9494e316345984a6b8b1a0de40bf846f04062cc416a4a3f804e0054014914522aa14aa0c5c59905c2177473d818b046a0d1c217914b0f6b44dc84282d4885f009c14192a483173dc42cc85dd0a4e03fc20382e11cf60c740e1842f002e0054021818b1fba3f5c7908eb11612044c8cd85fa8317199453891670c96062a217c5990bba0b8473d842f1fba3f5c7908367147e288a217c2e10b32177473d842f0f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c411582e1032220e46b141918456047c03880db05c2358c33585d10cfe14a418983310502136c18c411f80e2042e2578a9281df247c4d482ef12b901c611582e100e2020e2a78235068e19ac2178fe9016901ee14287a480e342dc11580db05c21744039832900e101ce50588390cca15542a58235068e4b3c51140718456282c07f831d01b61744170883900e60b4404180710d82417c4628345023e03ba038ca0b00220b8441c807b1fae0d9c038407b941601ea041c0730456282c7b884fb0022036c2e882e11072199404181a9048a09cc538891112260e6448a408380e608ac00880db0ba20b8441c80831fba3c8482483e7123e245c488892712261d6449140718ba218545118d8f00e1020e03980db05a208ac50580ff0022174418e82e110721e3c1bc8343010606447c381a50396042c40d8e14834b161c3538dee810703fc1698f8710360da404180a71a0a118c83e81a508dd0da60619093103e48846e042d1845615d47b8407b81fe0b42039c22b141603fc06d85d105c220e4332836900f61e3c1bc83431fde14342a480a7018601cc8528245095a0b4640d86a2848b417c420407b9fae20e4332836705a2091403d812d80a204b2256c2e10456036c1b48a0b01fe174418e88390f1e0de41a18fef0a1a3e1c31281cb1036335a237c62f160e38b21b4cf71107219942bc836908de22b40e080410f421132237cf710af205d42e888390cca0da42378a2313da22b422690bf229602941de83ab0b4a468c2568ea688df1fec56a85ad002a11bc00f40db8f461e6c0218a150456010c17080db24b51e8e11585dd0f36010c0088a148f37010c6ea450da12614323b3c4851ef203261cb80c88e43199418446258b0e2732006c00d128908ae31287210455189634b822a801b275407f91f501060034481422b8456283c34d86248e770ca452a472192b21aae179891a845308a41bc462584562892310c03915a915662c39108845708ac31244e58d56245226dc58709b619948b38841217e48349688def1ca2363a26dc665004e483487d44b989ca404a147c28f1221107e39d8906861f12842c3918b083e1f547f6422b84560b841878235068e17143da430f8456174418742d186ce3f5c51142ab8b1a113c598422b8ab212e40e185d70b56169c82f8f831ee2199417083290c42136c155852b0e423e141a282d104560b6c7f6803901df33fc07747218386175c7b882e10b4e16ac26d852b06f242f406244db86523dc4332851d0d823e1426d89b31e9e1342360c3791fae42f4511455989723dc4170832906d215640bf90b9018907ae68a81eb1a2d1a9e6c7880e83c307843f18e048d4728fc66944b985c212e4310c347046a0ca43328a550c3204b4842802703c244ca25cc2e1061e12e47b8851d1b360ca48b88cb71b2625944a381ad19a515a665b8d9287570eac1de8fec8973175c7b8852b0ad212e48e385ac8ad33dc42d28665077e130c1d68d0c8ab30ca40bf836913d90c3e02186c0808b333435c40438086440c02242d78cde1eaa022c0430d6a202402241af9152168a022c0430d6a258c0218d63064e156402186b5035e358c0228329144a06c42cc81c3128a096c16b80ff23ea385c2f185db0d1e28a435392490af50b5e02186b51ac6011451281af0b320b842f186590d1e28a4335855508d608d41a390ab04a60b5a0d7c0431ac60c9c2b4830f0ab2010c6b180450d6a16640e18b21035e18842a5831d17320ca46cd8b7d14a647d419b81191be5188602186210ad30c3c2ac86b50086358c02284fb0362279c2b4854f063a27dc1948997246a240a2b4c6b5008642da2acc0430d6a2492187c043008a1664872404580861ad46db40438086008400980230b320b8402281c91e76234a0e4c6650612432c7be830e808b010c00980250cca166417080450ab219fc2948525078e1f840e4828f073a342c8a1873b105234ba0e4c0430ab20b84332867f0a4a0ca418e88390132009429483e109f601142cc81c90bba036c3514559808a010c0458013012a0174010805f0ece04042b48185152e33fc2ac45698f36010c390832700861664170879b1cf602642ee80451a1602546fd84e30b8a08d42b4479b9ee2010c3b38097012a008c170852b0baa0784511834715091d9e1708f7d0086432c187c099012a1592022c7b90087010c022830f0a960c9488b44af8d1e479a187c043008a0c3c19384ae8d4744843518955129e26c44af46a383621a8a257c2e10086199433f85290b32177406d831d095e149441c8329224213ec0c586a312aa1bbc4a746a38d461a3c42d89f8895f011402184af0a960c946c447478cca16f42e29012895f010c022879b061f479c347854b15250a3e4c2899a83df0cac535404580860a3c0f7832b00860a3c0f782e10cca19fc29284fb107212bc02291e7063a0ca43b38561097a1d1c7b186a3061e2e5a351c1b115450c3e5bd919114a1011602182e110720a3c0f784af0cca19fc29485990bba149427d87a3065e1d9c2cc868f152610cc190839d116601143a687470d3a1db438a859b0b4618f40d886a312be2dcc909830e8f47010c147832703dd1d9e24b849513d512be02182e10cca19fc29283270d5507be17086650cfe14a42cc85dd0a4a13ec41c81ef0ece12bc4e18c75073a12ec3a6876d1b92) (q (ReplayFast.packedGroup 6 0x3f6045809502fa025c1aa8021022a004c07e88a6868b2d0464a8e5d068a241c486890b1226246472d8920868b0f6c60a89391266103c4a0430da1f223a2017c02f0bb90b760ad8227045d09fe00a9278834b218c210411d864a1af2017c32d005d01b670d87a6805f0c94181867d06560b742d5832504d200bc93b858705ba01b4181867b023a0c7c1ab81a50302183c7788daf06723a4a0d2c29d063e161c32781a5082e27345a48f1d223214320d2c1a522d21e2a08ec27f077646341a2402f86560b742d582dd064a01b487382a706fa0c7c134811d070e275c221808d0b320e441d5842b07d23bc41868ebf1d9e3bbc0178dec87d30c9418f835702b6376459285e712810c361868b06875709a46c781e304123bc46ec8f8687230c9437b438786ae0e1c19c8d72870f02346c38607224d0df61dd8345a11e0c94940856285bb0c94181867d054a0a9c03683251bde0c7c2698357068a01ac16e811d811a0d5c08e8bab1ae90d161928303063e19ec6f7829d176a2d041a243699dbe2d021a2c08d06ae04745d586f71e010b7619c8c8080db0a9c0364247848e3d9a036c06d064a0c0c16e82a506560c9413482ef09a60aac7789125218e1a744f284ff13e901b619283030cbe16942d5806d054200fc8c69135201a410a036c32506060b74195806c86330fc46af412b984e3aaa036c3250b560c7c18c812b065a09a42a582ef1dbe0aac778834500da266a1a2ce5d068a1a744b481d113510d164be81d1143101b634e8a6518862eec5f0806d18750cd65458335151104ae195812a85eb11dc6c5412b85de0cb419282690b56169476f865f05ea0c940c08269063e09fc1df83bb2316021419b847702a204ac77888f911de140c47a431985de0c641968443063e152c19b8325068731f495741519222245c48f815111c50c662d5832509120cac806826905eb183c178cef105550bbe1288e911ecd0b76192900e8557243c147c69d124509162ec8d6a84672a6c1f24213938e28741e989f883df40b411941eb8cd602d20e5c66b068e02d20dfc7a9000d0406370894481df191444b40c9898a0e1c205408387823ebc7f7803b082501c62b08d930c123e7202ec0e50f81012643e869f1169010e0418049220601742e8804280bb09ec0388099012e0254045802105c2235c16e8c07220619ac7958fdf0a290126041807100860bc42e8808300e20bc40218aa70132025c04582e10c4603bc8f380491072175c2b5848f051e11e43fe8d8c8093020c03882f123ce03bc04580130132025404b88d700860174012802100be0b8447083e90396288c4d9801f18520d6c79585d7197e0a3c0808aa107a615d402481470f65020e03880430106174419280c881070c9404140c98f72202417987c2810701c404580130132025404b88d700461ee4193826b0382138a021c07100861fe2038c1bf010619c4038827b05c203242c288dd1c1242042e985d1048a444a064c1eb00e206fc02180c903de0b84041883904f64044338832d065621c40c085d51efa19fc4de8b87164e084c3a98489055613a43a242ab863e2b442e085c5055600e4283886a83d701c40df8043019207bc17080830ce219fc0f585c109be45820dfc071220601c417080830ce209ec33f8fdf00e20b8404182ef037e0cb47be8fd310720c94115c2d10d7906fe13d82ad037606fc115837c83d70b840418071008607bc41c832d10e206040f5891c85df0324041804305c243340f74245865a3542041c245010601c42e8910284bb097412c8f6c84bb2a4412e8b02848b01c4196804300e203240f780830cde09ec17082ef1e56175417a82d7048a33342e0852b0c9e152c79742f585de010c03880c903de0b84041827b0e8e3d9c1a885d508660c7c795866f055a0cac7a08f5123b2459c0278ad10b82172401c864f0722112c81582f50e42152c25842f590e206043a942ef8192445a122c08305c201c413d804585ae076c022408380e20cb40389103048a01c404182e10cca0bbc13d84a881071994122807104f60b8415685a71082404c7c2808285df1c842eb84ef0cca09ec15681bb037e37c48f9867e848b01c4064804305c2042c0f7c2f51429042e13d866503de115413d82ad06562322064c32500e1007e321801e80e301c418c80431baa175c6b14071819201c43be80710ba20c9c3cd40c985de0b8494785e105c21994177867f0bba1c840388319039603bc8f3828f09ca0f4c0858555019206441688a2306a209142aa8573089a111403b8463014d032607781cb07a6196c17082ef0e421394332867f09f60322085c10b06330c9c03842ef952a01c2169c5271ee104ae0958e6f025636d46ff42d1a2ca452c7b3422b8c9216243388fed086200b20c8c58b037216b208fc67114d1020e914864e80e301c43398d630456047c1708082823f45bc03840db8902148c0d59119082e15b2038c22b023e19ac03880db05c2358c41c867f0626072c29485d109ca479c14780ef07a60644122d2510489064608f822b0a960b8408f866b045601c46b1867f01b615cc294828f1072072c2e880ef07a6196c20f91e71dbe09a418984e509f60644191869d0ece223c5b482d11dd24ac431583ab0b4a3bb4967901285a3096c3188acd157207dc7704245922626744a841cb922e255417789a08323) (ReplayFast.packedGroup 6 0x2c2c3a9895e858b191432684a51081045616281148dbb13bc7ce83d30db91d9e7f38a208eb300f4076475385ca2f3a3a3c5831da51c862c485ac8def3304684812f19b51bae30682ae839f3e0c7e481ce8dcf27547d089028c4f062c31346e188d2461a36fce8d1c6905d60bd8175167e48c2360c68f17851afe23992928d4f1a744a646a3a3ea48da06dc523212e036a336c04325de258c7b7897e83eb1d7438c81f4818f184459f8667018d195633992b5000d19069048006886b0e6c21a462f8dc6258a314c69b12b114264a985d112b618a428489548c53253c193818b0ddd14262a7895909e31a6c4b041b589e2254c4ae850912aa18a44a5865b092a08344b0869d031625347d38235036918a67b3834109bf137c4a645099ece153c4ac850912960d04314450992a6155c4ab84970a9e15fc375894d046a252413c865d0c821db4733890889e3254c106818b09e217542a78557129e142476b895689e32554106818b0dde08ee2ea894e818f161496388270476113c06386b723c613c4211434b9fba0d2a315c68f16e1189e49e895b035a2472312d0d104d229b40e181011ac63ab230bce971d3a3aa47ea8e52869709ac1a590388c2b1a8c66d4609a29e0b7a303d1e50535179e1c185d987fa405a2d0c45b1f750a8e2ea903482db0a8c0b6458f8b4a44d22b5cced13d5036607f80fb01b2132a2b3cf3d21cd152636f8a2489d713246a844e18b8640d2201c40309d613844db45198086003c55843f79e260fdc586450d8c4e4b0c31144bf8e9e12fa283c04312fd037e06f8d7289df42c44da44e78b560f020d7c0e9035d13960958ef081cb192432580e489c7132489e44df8d3a258226dc01720610f0e00980250785135e72e8d46878b14d42b142af9d6e3b9c10a8de884bb19cc573800680e701cc5c48325078a3002127c2f9005d01ce61a83c518020abc5dc807305f6093a039cc3504ba0f14600910b055e2ee434a8c3700e6219a157cc3509b62d14157825d09ae30ca26dc3c5064e300226bcad9082f096c0e885a117410fc60fb86551f710f1634e8c34840f096c10342af95b2010c1728bb884bb30d43478c3908661744127c695186d081e0d68cbc834f0d34345418784ba137a0c2cd371a6a0fc469841738ba2127c25085d509c605cc0c08f2d0a4a191433f84a5093e12842598c470866136c6be845105fe0abc0c381a7030a332c1f88cc4834f344c1f88d0e830b069c1f88cfd030a339a0d3cce1030a33e20c3cd831b1634446648cfb19ca135c09788f4830b139c35f8f9682e7127c250817309a6149470d818682e728e426185d50ba2061425184171b7a0f141038c7d0ba2128c24f84a10c9a19240b98e1b034d081e197904a834f0cbc0d385c5033a17ec75341a78dce069c1278d91040d05ce2ea84e30c9a1924322817302ee19fc197832d05fe070c0ed89d289c7128c24f9016882f1744020832d065e105a171c04305c625248148908882f138c20b818b1c51138e1ee8d2889bf308c565825b167106162e88803012a022c0c2801300460c4c29282e109a60e5c26d81c72286137c61287cd0f861efc3fc88292005137e26d85251e45136e29283130baa127c138802e895f154c2aa8c5f014d12b60a08330891f0c1492a446f837a06e4016445785fe1994182445580860b8a218c69112e90a1e143831a819b094c2e280cc883f010c567913a882f20b46d08b85035a2ce2207cea5082d0fa62718d2287bb0bc415543ab85f24202103c323040d0e462788ff4871f13c43c3437d876a37ba1abcf3700d6439c22243558a4642621a2c48124810d0e4a281f7132d0ce67f185671c0d0cd61ee866d2251074e0e98c5b07f238ea181c091011e0d5217ac7e31e710bc617883e9125d04ae09582f503d2309c26b8cf085eb34c426b8cee84b3096412f825b166909665a7825918190bc612d8259135904ae09584d719e50a9e205826f88ce3c5a12ac9f5031f1a744d041259ece155430b402f865a0c94181867d005d047634e890e805f0a9401740fd8d36476a06fcd6f07e235c2017c29d005d020e308888c805f0c94181802f063e3a9420b9116805f0c94181802f054e020c2e88661064a03f408a811701be00547de8f3d099a20bc7d78b4081fb0c94195831f0cc209bc08e843301fa423c269858f024a45e47de85cf031e115a092c6610f260c9418f812504aa4092092c325065609a418f86611f9e3d9c7fa86111f1a42cc1448a8320ba0d1417a40fd84d2183c7788519071d020e153832b064a0c0c01785d1063e19847f0837d0106423c26991d1094a049407e85531fea108c6bd861d21660bc4221834285e3423c134857b22323ed47868ea7068a3bc46b98dd9066a2a1a07ec4d3211e0c7c1928357188e110c19c8c7d1b2e4ab2041c32506060a9c01785d11fc20df41958269063e198407e82f10a96154c19b8ff50aaa35ec1c88c7d010618742e782ab1c82103c01d92ae81070c941348083081e0aaa1c8c3ab0f262b8c8c442f1864a0cac134839105e1105e7e18f66881f3bc4892838707d3096412f89428757497c5a0426f8046025c0ef809506aa022c8a1826f0ba21f243e687b90ff234b43df438782560fbc6ac437d88660c946258433180500be196802f012a0c7c192809706aa008408a802303c6022c0be82a7114d))) (q (q (ReplayFast.packedGroup 6 0x247403386a5122a13043a6876d051e07348468a4e80cf019c0ac89170eca47da0acc15905c2027c14781cd04d62494182865700d219dc0d4873884d70564170809f12260a3c08e85af0d6e189a0acc26b02b2245a135c0670eca246c7be927c82b3019c08e809f04d605642f18661061247da0acc26b09aa047448e86c70bbe056471a426b851e047448e81511c6a19b42ea826a8d8f0a3c3368913023a247448f857f114a004448a4067813e1a9c03386b792461a74193890e8b5f0a3c0e6829b2192047448e85a3213e0e6c2d74067851e03fc08e877711c6244c0e6891d120e189c1ec80671b9e0544264891107362152353c3290555027e155809f064e241a04fc09f063a243204fcfa9124a486c493832923ee0a3c0e68277060e047448e81b3041a197c471854b0a9e246448b84991116167448f89210baa184404f9017104d16be48f85d512210a3e1478325121d09ae008891e823b248c77d86b7122e47dc491921b124e09ac48986a7123e175c488811d08ea0f4c12787350626245208ec6a7123e486c493826b1226248c35b8917122211d41e98735122a04748fb852512260c9c194812b120e238c85d8067199509ae13585d1123d09ae491826b064a0472135d1f72436249c2a587b90d6e175c48885af06ae09ac48b892307a6047448c8329063a366c4718db9121a0cdc08c8dfc84d7197c29283bb10f20dfc26983131682169c3af923323ba154c2aa848504d63f1405382ff06a202ba35bd1f712461a3c2a789268d4f248c34a85d112490566292852702b1004649191f724e6248c18982e10d3a243c17e8011064e282c48386cd1215042e17c810a8d07010c89c441785ca105a16ec1d705b9045606e811482db035c0b646338a3235fa309c6131c9518be32692cc8c53190c34145bb8082397a2bcc5291e5508e604e89dc818f18443338239018d027e308809e85d7010c00782ea8843161c00c83bf0d8e48bc6f786b7254e029421045658d36263a06dd01f01b515662bc806c8a730dc418241f383e63eda284c25b035a07cc65742978362168c864829689e3407c83f8305238d08fe1cd81b1047e1fca26fd21d17b113667eb8564891717a41bc4473a2062e920a8c1510a4e148c6db42cd85360a64021827512fd08ce83f80068413010c007841e82a31a5c34a8523141904ae194832709f609ac23983b50412423c2669083092604ac18e8327072e4b7c4cb86e71406240c4ea89c5144a046423a8538825713ec135832708e60824841908f103e0ed47958f710ba20bbc2d58fe106e208cc18e833706e6054467f812b11e908261da83bf01f6035c18e82090cbe4b52104c3bf01f6035c01384c7076a0f64104858711022abc2a58dbf21e2269a104c3b5075a13ec082842704120b3400385a911024b7a239c4fb09a6132c1cfc0d90c921d82166ca210dce1d9c1a18dd684d721e419483bb0b4e134c3b080d8839b031426f81cd12b60ca40f583bb047613ec43c877d09a508ee26f80c5039a256c39381eb064e24a44b086e312c6242412d85d112ba15c44aa85d7129e0f4c76f86290a4a0c4c1b88eea83d7137c39381eb0ba6142431741eb8476137c4b081eb121108ee4ae84df0e4e0ca407f88e712a625843e1862f0cbe08ec34d89590a9e152c193831d12aa255c19b894b0232175c4a78edf07a63a0474782cd049209ac13cc0b919fd08ee26f80c50e4e0ca447389610c0618147b3823512be0ccc1a089490ab2252c7b28956818b03144ad81cd8e4e1b8c11d8962818b258413c89510d2a258c2eb894f08ea174439380c5039a1a9c3c5872712ba253c48487c312aa3b7c1e98165068e0d241778ec91d1205aa0e6c9510d2a258c06285d7129e11d42e8895d12121c9c7b38603039a255432d85bb0eae1e2434e8633129a07ae12d839e839b1e2c39340c58ba225744848727039a07444a486a71ee20bec1a380c503d509e6353831d0d2a258c2e885d7129e16ac13c81d7121225744a481d112a211d423986290a4a147c4a9923f12a911ce4a5894f0e4e49bc24483290a96239c4ab83370232340a13cc0431ee20bec850902b24a908ee26f8011921208ec4ae80110c0609e417d8949239a1dd43b58e67073f0c9c49442798022180c2cc8279129e242411d895d0afe0c7479590cd1296149c4aa89530cb612545398949068e0db60e5842f229500462cc8279129e00444a8896106da3cac294862886db3d9c1b690a30c5108ee11d82798b321f0c1f5827912ba14244b0801112a218a40bacb3f0a4a05d42bd85551fdd09e62d783eb1c21004618e801104430c9c31341b58b5e1772008c62f129624244ad822104f20c9c4a98929073e06d42d186030ed21dec86d895f0c2225844ae869b0f1e25640088948844318bc11085090bb908864848327044109e6317865f129624244ad84730a4e17544a4867f12ba09e4170865d03a2427c7d387690e221dcc02582bf0b7213644aa42218c5e11cc4a4865f12b624a4313848b129e149c2ea89610cfe257412d82e103a2088484f448b8c4e24a40e1862f0f860fac27889590a4a25842ee85550aa6096c59f8175014e34a4060857a88e710ac021834708d60bec1698a0b064e122c4a789590386189c2398eb48f1f473484d90fc8f171a6c2a789588f0f0ed469385230efb00f406c47538086) (ReplayFast.packedGroup 6 0x154c085857b0aaa192c2a583f70286111402e8481021615ec2ed857907460ecc02287ed06e63fb417f414388c23a642058da315c5042e29485da80bb12043f6855506aa153c2a580450bb615e429490a306e6154c60882ff072e0ecc0a1817d15d6055405b81e125563e746d385610826103487e810b0ed20b241a68f63066e0174249869d183614dc5c041438fda152c875814302ee0d44092841282ab176c2bc804521460dcc17f84810a9e14a460883b30aa61fb42aa83550a9605540be8aeb016e0784955841302161a241a683310296071c123892319b218c4672410b9ece0b7c2f88050808b042c1528044851f17cc31142558d3a28ba124c01100373bc40b584e50a221d5439691a700350116085829d0089091e93d8cd8846f28040ddc69d13450116022854f0216440c17c865f049e1754137832b05fa09a433e8fe10376004427282548377440c08582f9008a0bbc2ea854f005d042e022854b2206197c1898839037609ec085832d0756499c254823705ad07b62b9925483770c940dd810b065609a42ef410ba20601142bc8325062606a41478389065609a417885bb053d011688185af0cfa011207ec249048d011602283250a260cb40c080fd1a35011602283250a261a6c08541bb8c7e440a085c92312fa0ba44d6406d9a8a07b46b440458b5e440c02182f9008a0c9419581bb0ba209a41969081030212e41f48daf1a35011688182f904f6010c2d7865f064a042c2ea8433008a0e3c295855f0806495403690371a363554195832d039317946d74045a206042c13d82f90a3a0cb40e48045220609ec17c865f02161ebc7b3835303920cac28e85d50866010c8ec8f41236e405c28a804f1bce4952085c2f9219a042a31fc31f081d184e0e8867d1a7912e6881865f05a23dec2628fd28377440c17c85d104f6197c0dd85a705a212e2022c0452101181e24f91288bcb476c12d81688b5f440c79582fd1519116e0f48d2e82d32394497816912750e3e13d8fad215a0eaa150c66305420be47d6811d1e92177214fc3eb0b5e093c28f8663250a0fac6948d611ab20a7c1f78d5b08b63e4c1c745af87d620e42d792850cfe198403582ba8bbf0fa414745af8b5e15cc6af45af90720fac9308d291dbe17448ec90168b1f09d43c845658046004c0e044df875e120460844c187320e2225fc1510a610dbe2c784c100220dbc25f899886df137c4c88325039a0dbc2d781b11312264c2ea83890dde262c4ca854f0ac916be26f8991039a0dbc0d8909f0ee21c3c3f9896700860ca430344df932a137c4cb869d0d1e1a6c4c18999131e175c2a78389064a262c0e6836f131213fc2e889931dbe0f4c2d7804306520bec47580ff0d7638ca2d7c5d70712262c4c983d31dbe00444b382ef036a074469e867d1d950dbe0e6836f1322137c4cb89950d3a1a6c4c1898f064e282c49689670ba2004420b899286df0dbc2c7c99709bf1a544ca436f839a1304008836f131e1a6c4ca436f897e26643e6854f0a96282c1b7898b131a259c4c3849902ea43a44c944c193061a744ca436f836212fc4cc87cd0a4a153c2a583131416262c4c68967093209d411f888b07120dbc4c944bf8d1e265212fc9750ba2283450480110cba074425f81cd064a2694174825f03e21bb43889197063e137a25fc9750ba2282400881d1141a06d420b893b097e1c2c37881f104be0c9c4d244bf919a06d6172801083170364269415b82b60c8400881b1036a0c9c1978455097e1a740c544bf88aa004434e854b0362260c47689a304ee04648798fab0f8a26a20dac327222d062e4c191eb1355056e4a1815b0a9e3bfa0adc1b5127e0044146818b0712250c3df84bf0f3e0c542d189410afa0e5c1ce839b126a24cc292861308d20f845a084850d1e251c28b86110f76223c0ad44bf80220a340c589430ee212fc3878fb7125a1a7418e892e836b16640da44bf80860b9449544b781d210d60d8829b1e5212fc3864389a21e04b68e589c5071227043eb858713861a3c34e869b138e266c4dd865f0ba2153c19289bf039a00444058931082e25ac447855505f60d1c048812c87130e244b580111386202c49891c50d1e1a744e3899b08660c940e684170ba226fa1c4c9c3238a1794347869d0d36271c4cd89bb086611ac1a382fb1ee2174411a8e710aea0de2184c879000d0aae34d89dc8533369c1f587fe84d70fa40084159807e31cc07d858f18c10476322849f049e19fa04fc09106a2223c9134011a4d6004448a8067013e247c2ea892312221a6c34784ff1236249c2a78916813f019c27d81590cfe0b8404f811d123a0044352891512260a3c0e6857f07121da43b787710e9e1c3c31f84b711b2242c7b882aa82b3027c08e891d00221a9448a828f039a194433086630cca247c48b890b0afe125437240119246047448e809f12261a9c9358011123e019c27d828f0d361a3c2ea891b124e24442a7854b122e0f3c48c864d086a477c4904067924649cc491926b00ce027c32f80e71226047448e869b0d3a246c487854b1232056400885250a9e4744505891f09a6245c32685d5167e0fe492f891103be10d46bd892082b3152c48c828f023a247448a82211e21019e04f811d123a019c352891509821d44387828f039a0564021890b04ea0a64313828f064e1a0a0acc09f023a)) (q (ReplayFast.packedGroup 6 0xbf41708f7100e627c40e689710cba074406f858f04a20904873812884833dc408282e112e227c432e82fd039a074406f858f04a201cc120824884a325c417782508483041417082fd039a0ca47b8897101be381c38587790eda27c432e81d10b1e0e5c2cf89ef04820bbc93b89f90b6a27ca120c1051ee225c417e824119aa03fc095825193f20cec125c31d06dd090671080ff0cf60eec0ac40df820a0ca447a82fd039a039c07489d901be0f948738e7c81bf041419488f501ce0bf40e680e913b2423c4f88f7112e2074406f8f2d0481037e7b8897100e6135c177825113f20c7406f833b06dd090608288f501ce0bf40e680e913b2090465a844309a5090608288f501ce0bf40e680e90b9627620f8c58d0b863c7c2fc415384ea0a5a004c1d104ea19742bf81b1062a1da43b887110ee61bcc15e82bf0b6e16e40f881530482182c130800884271a6c4ba420981a6445489a41fb820a0bf40e6412980d649ba082c325039a0824082828d03f604a47928f71124607441728d3d03c6075c1138329002e009c07d8614841304147b8897c820b1a3c0fd82090bae3dc4792867f0c8604a4082801105ca0a42104cf2b042628448618f2b1e4a08248738213071207ec23c89f907a6140c7818fbd22ed084e125832921863c9410490e7020a0a340948f2b1ee20a7401f91bb01f6009c1098e611df20acc15a8efd20e23b2a14ec2131c7d092e104824b0b563c9a125c209051a3c9c194867f0c8a3c9479590c31ee2449c19383bf06fe474407d802703c6092c1ba826a849709ac824857a841308247958f7124b108260fd81290cfe190c7928f2b1ee208242eb81b504960a4613a81d1082e34f47528f0b064e0ce487985fb16c5092e13a868f160a28d41938a9884133dc4792867f0c8607ec1048010849334fc6a3420b87ca0f9c0158f4a8413074417285dd1a7a075c2d641fb9e4a3cac50e8f250d1e2862094c1fb02520c9479283291f3907ee073867f0c8a04a47928f2b23a207ec64c869b195907ee073867f0c8a04a479291d10d1e1a4464b4137830a0a441364129841204dc0948914826f039c09b8129853e04a209bc67f0c8a47447959170825319fc0738645099a082c0948209026e0c947928f2b1ee2092457881d11a7a3a94785825103ae078c113831d002e009c1bc832714ba07ec80e8b511ba607dc6364249841604a410481371e4a3dc412483251d4a3c2c12881d703c6089c18e8017004e0de419381fb203a092c3068ef3055e0cec597424b92be2de4323833b1bbd082e10481370cfe039c19286451e4a3dc4105832904963a94785825103c6089c00b802706f20c9c0fd901d099a28f4537829d0c1a3b62125c20b0652082409b867f01ce19147928f7105d234f40e88a3123a21a4412542e9841204dc33f80e7064a191414e91d114ce0a7e09b832505ca073214eca4d05ca28c2124cd3d03a22452105c2090cfe039c3228f2b099a27a2104c209064a3cac25983291b25082619281cd065212cc09b83251e4a3dc4074801103a20b9469e8ea51e1609440eb81e3044e005c0138379203a0c9c0fd88ff0dd6367a0c1c325039904de0828f71065204dc0c180e91ead060e0c181051ee21b020c1c67f0c8a039c7b891d10862041209bcf71064a18ac082cf2b1ee2260206aca9b07c102261978327030215d404481a9065e0c9c0c08321065605c408280d509a613341cb86450c9a128c25281831ada35f4045804f08de04dc02180af066607341b790031f563f1c47d413782e20c9c197832b21a20bfc17881cd0022288450a854312fd03561978327030215dc195832f011200f40c583271c2604143d0818101aa1e1c3bb40d586560cbc639842908920c8406a832702e20f8463085a923ba115c868829e820b022419783210656041484783cb07761dda044c32f064e2bac709818106420cac04490cb0a9a3c6c2ba8f0d045e423c10580271aed02261978321064e384c575813703020cac0b8829d01120824209884f0492148c292841f14c60e241a8835300320ba21a9c0bd02fa02540c08525083e148c70983531be231cc1744353883e009c07d83050ded0d460c08525083e148c7098aeb045e082c01582e987c2123a124c20901120a74197832715d60604190832b1ada062c05e801723c108261978183864e060a044c32f064e06042bb829d06420cbc1938e1315d606042b7832b02e2104c82d80890a4635b405e822f0d42082c0138d7d04120c14135420987d6213c25985d51e8e0922044c327065e0a741908e1315d604dc0c0905b0826213c2b781710966391c14f82090a4a02246b680bd045e1a84008801b09ca135c2b583da853f0cbc1938413064205c4178841f14c60ba414f42f18a4a0c4c62342e984da149426486f714c50a7e6168be3187a0464743429d865e0c9c5758e1325cd08261958157864e0c1209bc6c5026e02f430f408982ae465404441e182aa43dc3cb870705361b8a0aad0e325324b7c0f0815523e10786927804509f60c2452b878682ab287c34a85050d1a289c2e6924f115e0554022896082ab16643398209109e06a43ed827702aa0c841b74155808a070a0a1cfb9131d042e52c87ee80bb017432f85da80bb01742408045021615ec2ed8579028602dc0bd82ff05060a1474a86cf1bb9050e02e84810a9e) (ReplayFast.packedGroup 6 0x27444bc89e104ea0e6427f8a4e8143012c002801100123dc4050846d071203741e98d8f0156078c0e88d4081bb012c2368005002200247b8838907a602ac0e882491dea0792055c96d0e6a25ba050c1050096001400880091ee202846c781e307120f4c273816b06ee4a0a050c04b16820e22039c2a30815012e08282fd0bae22542eb804b052e002426a8f71020a3f842ea801104c6028408282fd1ee20bbc039832909b6078a050c37109c901ce7b8800909aa3f8426983290022002408282fd00e6206c6d24073839a06c492d404b852e15ec24380050b4100760f280a52351001608282fd039a0c9c0828005003a0dcc851401d803a0014025810505fa01cc050847d0c4e06141c440a1800a04140398329003a012c7b8800909aa3f8400882fd014203fc3138da51b3e158412d83711a510286002810500e60ca400e804b1ee2002426a8fe100220bf405583cb09a6062c26d80130bba05d42b680a11fae077c27240ab80123dc408284d5000a3f8400e804b00220bf41708397063a0dc46fa84e5015605d417740ab8c4e496c801836e80e70ca4002800909aa3cdc039857b08ce405c0bd8e47243101ce082800909aa3dc417e806b2016198418e9140803b3dc400484d51fc20ca408282fd000a012c43c80ff0cf6175c00484d50ba20d5c0088f7106e20dcc272857b05de3a440f1819f24ee46ac2428017004e068400e854100fa01cc0ad822080e70e2426a9111224e36b427f8785196a228a025c10505fa070c82f8329020a3cc400484d51ee216ac18e85d70ba20d5c0eb801106e63f942bd811107120a441244005820a0bf419380df000a175c0e1400581be17541938329015600142eb804b1ee20414113836b05fa0024008862709aa0b847eb811700e6387c75c8e9b1caa0ae4436404b81be175c2ea8327065202ac0028f71020a0bf400480110c4e0b84025807380e621b406e407380e6233427e870b13be24d461089e080970044004810505fa0b8411081ad1b3e175c18e804a81bf0c9c19480ab000a004400484d5020a0bf47b8860f01be07ec118815b1c3e21b47ce84ef07a6074475e820b1d3508c62e886270443387c7578d9f04b615820fdc00501560ca419380df00121354082860f05fa07ec2e886271a6d07ee05583270012135408280050c1e0ca406f801105fa0e247ee8ab707ce06140adc1ad1b3e339a06fc00909aa041417e8f83038617441f2860f19ce1b746c240d78cbe09ba055c0051b35012e0d681b10e6208c48d08b4a800b041417e832901be136c00281a3007a21e2002c1050652037c00280ab05fa0884082838905fa136c00484d51ee211a418e8df501ae393c02540d7820a002426a8f712376004426586e101ae159c0c2837109ca077c0a9c0911fa1037e18e84d3064e0eec1cb8009020a423c19482fd05c20dbc3138fb70e161c143b68f630b4623ec8ce89fc81570ca42eb83272132425c2ea8469015503764bb8a2d12f102ae08282fd038600240828f7105fa136c0f184d523760044055903509c902ae26a8fdd09b101ce5048a0d082e24ea038ca4b131d002600881fb00e2002403985d114261a6c3478a070a9e285a039cf71020a002433080710baa0ca417e82e100e602ac06e84ef10da09d428480df073a056c15540df8652002403880dd0cc23dc408282fd01560b8443682750362440206ec329001201c4082866103620bf47b885d1015603fc6698171038501ce7b881050cc217442ea82fd00e602ae24f90830c0e032c2df813a80e7041417089c305fa15844f2927f086901c600485d5020a0b847b8807303f601c405581b112e209d4149870b0eda168c1cb839d09a62762055c0090ba227ba038cf71020a0b8400485d103f6039c038839712e2054c4f74071820a0ca400485d1000a175417e8c7300e6012c00481fb0ba206c44f7404b9a6e34bc1f783f31a62402c69a40098156175c082804b01560bf41708f7107d607344b889f113de00244fa404b81563dc4331804b21ae181c1fe8ca28097041417e832901fe012c05585d702e2070c3138cd2809702ac2eb83eb0652041417e82e11ee2039c02590871f3a21b42b08da7001207ea025c0ab0bae0fac194810505fa0b847b8839701ba3e7443685611b4e00242bf859b0f1e1da430180710e221dcc828804b06821aec52440dd81ce435a055c32901be037405541298b561772088c0bb00720c9c03e40dd82e2041407382fd1ee2420c7ce8d9f039a208c20b85608157037c3318329020a0bf41708f7101563c2c0f181d703ca089c00b80270056136c18e80910142029408883e309f2124c25380dd05ba32e40e6836f11ca411c49c40dd82e201f2055c0df0cc60ca408282fd1ee202ac094829d053e09047d284f901ba0982120c0391ee2041417e86630482193424f8251064e36cc6ce8388853f3dc4082866305fa09041b88246853b04141b88f71020a0bf43318241048e0a5c08282fd0cc63dc4120817120be3e942288290852f0dcc082429199fe0c32130cfa5202a07f2128c5ab215904a608282fd1ee2037c331831d025108266cc8447250d04a68a083588157037c3318329020a0bf409482510706335410480aa84a3041433182fd1ee2090466a41298652041417e812904920e22120c60701fd04a61c4926f207e31cc66a40df820a)))) (q (q (q (ReplayFast.packedGroup 6 0x6840d3805302b61a3402d92c1033e0744455885911b60ca487b881909f60154184889882b7069c0cf805b00ae01640d4815b008a21640ebc31d0e0221ca0d3c19f0086069a0e8c05302b6152c0cf86971175069e029892305da21920d0c05b0f2e1c5c0cf831d10e60fec1928960833f1a54029405b80a61a54441405380a6016c3e8418d808a445a02dc69d1001015602b805b00aa1c0a0c2c43f212905ee1608f6682eb152c6a7415b901a1a3c400405380a6056c00285250fbe001427d851f064a05d419487b082eb05d436b874b039a03a425e84950fc905d602b805520ea07320adc329103a05d446888d5064e212c0ad889d030a015c02a805920ea1b6437e877f056e08620adc329103a0c9c425817511a205ec463805700b6015402c8325063a217443b86c30e361bf43a1877f02b6086c3d685ee82f705d4468817b20d61e0c37f883b00aa016443d417582ea0ca440e83271096015c02a8059063a21dc1fd871b0e3a1bf43a186db06ba41d4463889d02b631746f74185864a21720bac85d008a237c34788d480a7014c3f8880702ea01140c64175800a015c3f58185047a1f7c28e87e51eba1d8c38f8174830b073402d805720ca1d8c38f800509f641ec07483fb0f960c8c3d8405380a606120c6c691101906163f8869b11b61a4445d405380ae015402287f100a6217418e887707f61c6c38e86fd0e861b6c194881d20ea04d444e80e72116056c0bdc3271095056e1cb805b00aa01641ae88c711720eec449405380a6011411e405382b605ec1948185031a197c029805700aa016418383fb0e361c7437e86db06ba41d43fb87df0f8e174417d830f0e75063618e87cb07f61c643848ba10f6d06160c2831d102906161fd82770e321c244088caf1742010c409417b864e1ef20bac3fb02b70c743e5414f86563d02034d0270d2e44ac0078599041a011433982eb039a06cc3978797029e1a54022867303861524282850f163a01a20a7c0430cee18e431a90dc826704cc36a8f5c828713ec002866c8027004c901412d839a3ee41b741298286073208fc26d071104460c284d703d23bc418c816a821f01147914105808a1af207dc00f215d02b601585950159037e0e3819b015b07fc05640dd834e20aa03fc07f01f503561498960815b17ec90385fe81570a4c0e640a19a32004203fc10f0ce201fc05083fd23590286203807f805201fc76388cf021e19c48d680f3067e12ac1428f3c80ff0054255810f050a00a4338807f16fe047c6298e0480ff0054087867100f6053c64f813a80f70be4881404b872a3fb2010c021003a175c4374021803a026404b8095011608d42e9850c803b008400e804b0ba60c9c2eb80ad065201142ab8def068e19ac7fc831d046a094c2358e710c064b24021812301fe01ec2d6857d0c96464c03f8ae1031901fe8fa847317ee2d841f892688097012c2d3801d00fe005c0de803d2486008411a85570bae06a402185d3229618bc44082730502028423982930e0a3d8c51289450d362fdc4238c8b1602081c81d9269081a4a9a050c273008a010c57090f70f2e1c1c1498d4c80ff175c03f802b106a011419381c080ff45143358fed005a193c0ca92ca803b00841dc83a71fda012c2ab83b10cd6174c2d2801d0c9d012e1a380218bae20d200ec23508d607e431782531bc2188a002c329003a17540828f71001200842e8800500220bf4050401d8042012c0028011001213540828f7100fe175c3078489015604b423b8975003a2822055cf71020a002400880050096008403f85d709aa183c055869b1386122423b8a19003b13540e883d31d9a007478140ab9ee201fc2eb8979000a00840048f710d36270c5e18bbf0d7e48fa03fc10505fa07347b8800900220014025802101aa01fc7b8810505fa002400880050096008465480aa81ab3dc408282fd00120044002804b0042278c055c1cd1412281c03fc4d511421dc438787f30fd100861948020803b172400e4021820a0dc400484d5009600842508cd10ac6128c08282fd1ee201fc19e81df0156136c269407f8042041417e84a3094a0354193807e81ab002426a80cb1ee23f84272801081970a8c80b40ab801213547b88fe1000a00442ec84e505de17442ea8b3f07f2077a03fc1c31e6216ac2694021820a0bf403f800909aa3dc47f080050022132c06584cd18e603ec26d802122ba1514193846320be0dc405583cf1c8e49dc27240ab89aa175415181e309c9008608282fd0196133407d802109b6132c00484d51ee23f84025800500223ccc2b1828920b205642ea83fd03c60c9c1a584e480ff114406588690999012e0828373064e01fc2bd804b04ca00142468091020a002426a8f71176e0ca417e80d52506004405585d103ca139482f8f310252134a055c07f0af6012c1328005091a041400484d51ee22edc19482fd01aa4a0c00883cf0386128427290931d4a0d947b3407f8652012c00280110012041417e8f7100fe1744050c3c101fe07341c480a101ba02ac4b740dd89fe38f492689ce8157272411f89de814307346d3886d03621bbc11f89c880ff041417e80ff00960014008800909aa0b847b880a11e6e0f9c10590e707ca01ac049801900fe02ac0e6838924de074441182088143041417e804b000a00241708f71014202ae7ce81cd0712) (ReplayFast.packedGroup 6 0x20e416b85c1245a00dc6608215120e4a2c12c40eb809e010c0438245210216b42c291c709d2007a027c0eb037619bc027858504f62e0c0b184f300a103ae0dd866f009e021c13d8325008a053c09c9081007e034c7d684c70c9e1ccc075414f82720104337827b0f2609443d7814f08a6058401641bb8bba17842d585a50cca0cb41d584eb04e106de76e816900d221c2027c045009e0be496c41618082008c79d404f84f60c9402281610cde1d1416c81db180e013c3c982ad065a00fc35c922d005a161413f404f83b619bc13d804f04a248540a7416184f6058416c86650bc105862f0801f04f6199416d91651f0a0cb400b82ad04e213249164087810e09ec0db8f9282730be42f1408780f609ec19280450376021c1f283e3014a028c18f827106b613b2043c13904f63cf42df85c921f6021c3a2816109ea044a0ddc043064a0cac1348d55258229b20dbc6650b8e17820c8c55307ed01960058065039906360c88def22d90196192818d00c9002e179800a823b149408e84ca80cb210c0e6800b8376115402181eb05c2002c2e882ef1e5613ec03282e50682259c13b81ff062620e44b7897106520d9c47481b71ee907fe021929080170b94021897708aa07ac0ff843303d601940d882e11e5613ec172804312fa002c4b785250425002e021834112ce09dc1ce800b065223a20ffc2e103d63cac17280430a524a420f5c2e5008626041728043252d06ee1728506836b19f492a41af835e281402280050a4a06d40f58b94836b0014502854f035e27f42e881d113fe24644b982ef036a184a0d7ca010d3a06ec53081af13b6281402282d503ca0e742d1876f0e9e07340f2839d000a13ec8d8832911ed06be5308a05008a06ec00882d503ca30245c08b37073a41bc0d787710e1e0c8c3f98bd71766010c6dd41af835e297a0f1c525000906ee50081bb000a14940f141fb9efa147400282fe83cb079450040ab8d2e1e5c38380aa83eb1a5c05541e989e21ea2080c6410202001c2c48f351e0d07960f286950001079634e89b91346001429481e38d3627ea0efc34705f617540ebc65f085e0b4405a41d1868e08d417d836c834f0e2c1c985ce830b00e40c241a18a5a1b7a0a1c95f0362329a09ad2b90bb502ae0e68bad015504be45e80d48257427414d41198d2e383a080c6d1000d0216022866d00cb011417182e11e5601940228043063a00440e6836f010a0b942e887c912fa25e41938329125623a419b81ad04b61a6c37c825f12f60c4c2ba812501fe09e41bc4085863a010c0328045002207341b782e512e625dc0d883270652070c474833702323402032c04500860b842a580651e5613ec11d801105ca4a42032c0450cd9003602282fe800336dc0959103025e00040d080650ece075c4a286e7020247d407f800d0d46024404980850172109400b8e2f1c3a08141078e268203068400081d70dce04ac0328767140627544818a2120aa26bc0808a25026a18ec2c18a1b0ba60e2423a84370e7e3d8c78a8119049504d60eb89450256000403287671406068448189d5144241544d78135072e22e439f877b21aa0c741a14135820228940d0800103ae1b9c09580650ece280c4ea8bef13ee126409a8d27071211d421b86a90e7d04d68818065000204ac0d0813503ae1b9c4a28767025e07341ec8dcd035a2492080d103025600040d08065026a075c373876713aa04bc5108a150202160421c8dcd07b2069a09ac427005600a400c84a30881000682a89af065241544d7824b000201962a590b68003440c0e881d7128a050c52c81cd120604ac5109055135e280c08c86c30e3a1b6c09a800100ca21aa0a1c9030256288482a89af220607344f390b70a96280c08c86c30e321c243a58fb902863c120e8c90320aa26bc0958a212206073407391f514f228540e8836f0b3a0c9c4a241a7872e0e6c89689c4825f06a482a89af034e077c38587050dfa1c541259055135e0c9c88181cd060e04ac5109055135e25141a186c3043604bc194890283bf06a488181cd03a20dbc3368fb6834f06a488181cd034e1c2416641a7a0aa26bc1939055135e092c4a286fb0256288451281a9042e096c492412b825606a488181cd03a20dbc13b81a70e1219b414941a7834e2854512812b0342240c0e8836f0b0e1d743478a290d36283c0eb854b0a9e4a9c50189f7081a14f2095ccf7141e075c4a281a7142a37bc1cb81a11206440c5129055135e077c1be83bb0712275423a843b0d1e1d045148737018e04ac2a783f514360f4c4fb41df99ee283c0d38a151bde0e5c0d08903220607340e8836f04ee28944f391f503be280c2a5911c83bf04648bd874b03e9075e82a87d2834f069c1b781d1a0aa0c744d741a7834e25fc0d08903216a28a451281d10c22199c34583330d36283c2a5854f14062f4c4fb41d1a20607340d3897f04ea286c008866d21e5069e85a8a2920aa26bc88181cd00860f4418e8a1b06de09dc87989248343415419489ae833f152c2ab8e8c82ff054484c415b82fe3b1202dc69512c2194c3c040558422352a029c0530d32015202cc2810646114418d40579706161433580a50c3a07743dd85d30721015602a819f00a6230c34688db008a216402b81b11245015e0cf805300b60154461800f0d1a236c02288590086015c02c81d680ab)) (q (ReplayFast.packedGroup 6 0x48bc2d584d101ce1ad40f0415b801e02dc00380ed033d01a6034800f016e001c335866901da19cc022830102f20c7410e866d02b505e6343837880d301a4334800f016e001c0bc866701da19cc0228f830cda0c7496b878702b6067e314917282b7001c0d48045245e055402dc53b00b502de00780690cce190c3398329016e1c4c33985ad0c423a542f040b78cd601a400783290cce190c33980450d0e02dc2d685e11d2a0c0411440b78cce003c1d892d680d30114007866700d21954335815b01da0c7470191a325863e0c91786850ce602dc1808379018202e42d5844c816f0114007866700d21954334815b01da0c7470191a325863e0c9178685010a186455386450ce60dcc05b8fb3033e3a8c296415b801e199c03480ed008a19547c1831d1c0648bc8d18685010a417c19486690c8a19cc0ad8373033e14b42988c4110c1067e1bf8ae11ad5056e034800f01da0c7433386551c06468c7eb80450d0a19ac339875a825f3e0c91740698cd60114661804501da19a4333866b02aa194433b87950ce61a5c34a8d4d24d222fc08c8b6b199e3222007c32900d2003c1e88546801f003c8f840f5808a017407f852309bd01a62a3831d21da01140348347001e03d42a78155025e22bc28c81a081eb067c034c0f50aaa0c9c34b8695215e01a45af40d584e61a5406a40f5864e0114876863306be03d46a487ec81eb0114319835f0cce1a2c30d8b3f01da43b488388050d9e3a9c56a80f50a9e407c34a81bb02b632442858c64837701a44a140f5808a18cc87680ed0512055407a90f70f2e1a544b0815b0ac2104488641a18d2a056e53f89610f3a3192097c04502aa208442781a90253011487b87970d2a1c1c09740fb808a0a2c21440ed864e03b42a580fb06520c7402280ed0c660d7c2ab854b0ce604243cb870702b604a4826415b8a9601140ad81088253039c094419f868e03ea097c12f12c105a60aa80450d6a43dc0adc79722b61d243398b6b108e21246a64137917e1a5c34a8d4d22b60b9c11c89c28107011431b8082823f011466140ed8652152c0768045026e03b4339819f023e06a42a580450d2e35344ee86ab0536227c6d541378d2e353435989dc823f001c194854b02d2155c1de83270b4a047c0d08ce3026e2b5429f815b0891068600381878ce6015c09a413781da001c3398045065203fc18e841902d20ec42a58557026e07241b281bb008a14ea09bc54b0ce614cc022837106ce405c73b81a10dc604dc1c4411f8ce6001c0b485a5030e047a0d0c08503410726339848a830f199c09a411f8c9e001c19480ed0a9619cc0b483b10a66155c8c083bd063a10647f6855b1c8e01142ae80e10a8a10f42f48843023d05a618e80ed0ce6067c19483270a9601146f785ad0c92190c2c585850ab620ac0b48557030e1a2c0e48fe11afa1cec8a58539002a188c1b9809100fa415c6ec8ef1145507262d685850c9637bc0e492270d0107262d686430b0a162c022832901fe19cc8be81e7056221b40ddc6af0341061e1a3836506ce41c413541698a96155c29640ed8a9619cc07683090aae12fa076cc45064e01142d5832901da422a0b1ccc30157011405590f682531a5c094416180ca00420a9c65b0485053e1d68720827300f408ec0451941020e0e68f77257501667c1905f0961015e041866f029e054c106831d0b0a0a04327811d069a015c02c81391976058410241398ce6152c41a411d829e0c7427b4083829e0c8c0b181db02121e5c383811d0086161411981a90536039c09c85d3029e19bc18e867314f2020c61541638b0a04e408e815304660834146814f0cde0a0432784a30aca462c18e86731b7a485401c886b18560586337834d070104e60a785850466054c106831d027213da0a9c153029e0c7486941398b0a19bc140864f02720d3402b906d00b1054e190814f8ba6047408487970e0e010c0a7815302c214bc7db832f0a0206b45a141618b0a047402181090f2e1c1c0b08fb7035216b41cb8153065e053c3a481630d2a49945a74163835a3ea20b0c15306522f6a0a9c14f023a0a3408487970e0e010c0b080070352054a0b0c14f0ba604740b08163185e14040d68b43064e11720b1c1090f2e04740a781610e2e058c44d8187037609dc34a8aef035a2d3c1938c0d0d2631c42a585530aaa317c0b484ae83772fb455d81ad165e0c9c34e8bd4830f19cc0b1814f108d058e2c28161035216b41de83970ba6097408e81090f2e1d24021879d02c505a67f780771e7e3a9a0b1c58509763d54249881720ed05860a7811d051a010c08487970e0e054e7db829b0d2a296a0a7c11d0b0a08cc08487970e0e06a40218fb706dd04e63088585050207545c1411d8dc6174c0274109a1a21a5c34a86730086042441f90f70a0a143c0b889c316be00840348c9082130c9c34a80430d1a0424329867709f605545138feb0b9a0f44022823508d6155426f861906be2a9c85541098d2a1a345f340eb95822af40348a88810f010c165824480a7014c248407b80a60f5a02ac10900fd013e1c4807b009e010c043824524aa03ac192831f065a0cac4828ffb1a3604740b48153198249547a888b700aa355208ec1ed048903ae07585e304f61994075804f0086021c1228d2b24aa0cac840832d064a177413485591aaa346c0c381c9023a) (ReplayFast.packedGroup 6 0x189409d8379096a099a023c625046a20fa01ac8c10946149c1d7901f00e500761d7901f003a230429386650c9a1754153401d806a007c0d583af203e011c2e1840b203e007c0d5801c808f015c0464035806a007c920901f006e011c022866b060a18940f485d3058a0472023c08d1f62174c64980f70c4900d600f83af09a6134432286490c9a1f3a00fc17f006a011c00f91a30d5a176a00fc035008e007c1949241203e0ebc8c18445083600dc27085f1023e0324327866b10ea1e646494047875e111420d901f1736230432480c909c217ea00fc035075e111420d92412306011c268803710ea013480e85fb01e6034c182801e809b106c1d7918309a200dc43a85f1026a0ebc0268ed5028a136a026c0f31cea176a023c035075e111420d901f0c9217ec0959241075e460c80f8047007237c40ca80ef054a0c12023c6490da2440c3124035875e407c01a84d1173601340238323089e03bc1968304809b0ebc26886451736134c22285f70bea4904192831d1f96113c368849d0bb5011e1d784d1094a2e6c22291832482106c08f901f008e37c4026805300721ea2029c31f0c49013610188370155011e32280170402067403e80ef011e0c1408580450c1100d61d784450bee17d48c192410836047c076901f096610ac1f580371f3604bc7bf88c121be21d43278119217e19ac0a2807d1f16319c054810b1ebe011c09b86b901e606240cb82011cea0c948a781b7029234640758d1d1a3e0dec01a8053009a046c3958e731cde01ec7354035806a345209bcfcb026904be9208037075e11142fb85f52306106c08f901f0c8a12942628dbd093606740778145006e01f47c5818b0216011417b86088257138406441298dea03b208fc64d1fda00dc2684119875e407c1ff8a4482170e8408984a509a1042633891e90c9d040603890e281bf0f3406f40ed81da08da07dc39d0711015602a8ca280430bec0e5802103a103b60768001000e03ea076ca0101da1a3c0d740ed93f61a6c500402f809e00bc33e8bef01da1d9207dc68d140903b6150824e81ab14ec8fa40c781fe3acc14c8e1880cf1b4c06380d501da001427d8067018e166406a843301f60e74022895f020228dc7df8434820301144af84b7124503ee1ce804512be1a6c53d84b715f903b62cc8433073a01140388c9d15021ac44af87531616050c7c740d580e2000406386d3008a257c00280b709f614847e081df01aa03b453d919f14e903b68dc870d0e9e12f424a89f281ab2f245598bc5036204aa063c5ed13b902de1708f2b09f6019e032806681573d6c22780ae813b2cac21688f0810707e483e4071800e4342036c88503cd01a64f88bf3190a1d1c5aa405b802211dc032806d1dc900862e28234803b0544296400f8002001e193800f01da01140038329003a016c034854f0042010c0388b2d018d01a602280ed001e001c194801d00b6153c0388069010501c653c8759013901a6034800700b60c742a780ed06520fac80f848308f60794458808500e101a6007800700b60c742a780ed003a0ca40228069015603ec39480b707d607944218071808a19cc34b915b108e01c46a640c78ce605ba05bc00f000e0c7400e80ed00d202ac07d8729008a016c2a78329026d02ae2af805a8107011409b405b808a03b4007800706520074041809d063a02ac0c386d102aa210c87b87970e0e472c34a8961124622f4657805a8157003c2c2804501da001c194801d0106027433981690202178204ec233037e0eec0854083803a003c0038329008a417c041900114f1020e0228f83003a003c003806901da0bd40e083bd007221aa02bd2c91475007600780070ce6011406380570086042411a87970c324ad438381a920be42e400e80d50f19007602b800f018e19cc553854f003a178202bc31d001e015c063865480b72d3c04e8a4680af003c02b80ed00d2020c17a854f008a161c063819723463ce424992a7081a06a43398689010a016c0c981e48107003c02b8587018e001c03480170652011433985e1027605fa02dc6f503e9015e003800f018e2a9c339805700b60eec6de803d0072178426984091d45016e007858700d203b402c800f0b0e001c194804500d2040c02b80c703ce06a42c980ed066e2a9c2a784ab005a00e402d8673060219b469e8ae123ee4304186405b8ce6011427d866d0155015e007858700d20114830864e800f01a400780ed008a001c18e805700b6161c953828b2369016e041854f02aa003c18e8057000e06a435a812880af003c041800703520114021854f00ae02dc0aa832900b502de18e80830a9e03b4034800f000e015c17a92a1008a04ba02bc00f0106153c02b834708d60c74003806901da011405b8ff90842073a05bc54f046a0d1c022809704a63e0c82f8aab0c9a31047f6408381da04e418e800f000e380c0228f83245e06a4041811f02320fac0f285d3016e125c34b89dc827303b418e800f000e380c0228f83245e06a4034808302c6011482f856509f6055424f8f3902723b44267408381da003c003831d1c0601147c1922f0aca06a4021808302aa007453b4059808a417c02c4119965a020a05bc007035219cc6a69269117e224408c405985ea016489f40698652003c05b8007008a3e0c00780b7000e06a4334864501da0114034831d02b6))) (q (q (ReplayFast.packedGroup 6 0x152c32f85d5229a101422c861900e200f4023407180060114006801f1e56342c8a68619090210142ea854f0aaa07f408982e1000a152c076912d05fe0cbc0088071039a027c190827306de292c029407b8aee000e0068045000601041e680798a9e032a020c5d10bae153c76f4003801a007c002865f008a00dc02085ab1a160f340e38f39033606642bd807907d642b4001822d02e6177203cc01f006e0e2403c800d0b56153c197800e80f3007c01b800d008216ac02283cd0af60f242a58045001a037c04440379682102c1c4401f8ae6147c294801f1dbe174400685290a3e007c2a98045079a0f8200fc00d045a00342a5851f0cbe149417a85290712007c01b807782c206d201bc3c1008209fc6ee401f801a14a41c481610b5606d2006c54b008a003400f8093018202e401b85290a4a147c03b832f019e087c07f8ea70a2e015a03bc0370a3e1494294800d003e02e406080bd0126023c02280771c8e3cdc1f0802910660cbc0b0854b024219f404e4077806e14a41c48045001a007c0b0851f0a4a03040da83c11ea6138c2e8832f00af058433e8cdb0dba359a01bc00d003e030405e857a803f003407e8dc4801b197c006822f0a9e007c2a585550321007e1978037090e01e4006822f0a9e024404780931e5601ec022800505fe015c2ee806b064242fc05f854b0cbe0cdc03b8f6720d20a3c6f78051003e004467f84e511e901de2a583370bba03b40228689031a020c00f882b19fe124c03b88fe80af197c02b91df00fa1a24365842301b901f632f8f670b7a171402886c880af0a0c16087dd1d8100de03c8675012230c400680371e56011400282ff00f6153c117865f00ae42fc03e85d708160a9c81a82730cb220cc0228f2b05c200140628011048e014c2b0869d0e4901f61b4838880f701e4006832f090a00dc22640798aea00342b980c280ef23f44808e4511e101ce07f8cff00e323fc47d88f3029a23c202bc5d50712154c2a5865f1682170c0f885bf0b92153c7b38423062e193a006c00d0cea153c02b832100ee0c9c2a9867d00e212bc94f81d680e3103c1354057801a14a4292854f0ae6015c1e08d8f0ba201be168867d04d5015e1c48161036a3b7c33e85c904d5011e0228597008d014e4ef90f313c10036197800c8037139400d89cb13de05344f9404d84923bc40b5838707de116a006c6750aa61554002854f0a9601140268c7d0886469405d80a7001a0fac24680790316036402984af1e45014e1f58f2b000a011476f8053022e021c1648c810142012c0088363224a3bc2029c3eb000a3b7c7958045008f011c17f404b87d6356c36e8cd8808f012c04f400d8aaa154c002804d0176029c2a591a50cbe3cac2a780450ce615bc1c485d7001a17542408401111e472409f859704a6011a026d0070af500de2a785550af6152c01b83890baa0c842eb80450ade003c0fc804d1afa473c426404d845e42fc1c483fd000a19cc02680ff008d01360b383890cea03b425983b70112006c05689231dee095434e80e713422b1c0994047802200e6272801b048e23d407480c4806f0c8401a83eb0a9e152c32f85550aa608bc1fb80911c8e3cac01b914900a200e430885c50d1201bc16f40399ece0b1c43f403787d6153c2a9822f1c8e42fc0888010806b3cac002800c805b051c74580e323a209fa00fc01302b23fbc2bd401d8aa63d9c0b291a31e260c44181400f8baa03d2003c0071736003c07b80450a4e00148ea901f0ac6424c2408d6c801f001c2938005001e007c087801c803f001c2938005118219140078cde803b001c29380050d79001e881801d001e007c0008007001e007c00085b30e7900760a8801d075e132c1cf9098803f0d541a280370a4600742f580450656036a00ec01d003e03b41d7802d0a460d5424090df1ec20cb407384450926107c20686f50259001e00385b3181d00b61948834803b0c8c00e92b30642036a00ec0710001003e01a802d001e00e431285d50072011c00e8035001e00b431288c1094a19345cd84db0026120c240847b203e08ac35e929f245500e600e8481001e041201ac00f003a0ebc6ae85d7006a00e41548304808f003c02385d7065a0c1401a4047865a00b4007804306460734008836f0c4e0f740f9400f803a1204169800f107d00e62048878806b174c00e83af203e102426582c510f100b6195801d08120c8419790990bd600dc1d7844b081a132c84b80e70926010c094812c803b0074193801d005a407c1d792411822149c2ed8035045a07a201ac32b003900b600e832b005a00749208079075e11148c19105203e29640c5811f0a4e148c01a858d22aa0d840a540358316149c7a6842901461194085803509a2318c6f84035898a055c3a285c120ed00b600e924100ee01e41d79183088a407c84b908b0942475473484150a4631bc01686b906420c9c182810d253e3dca00ec01d003f054484b401d809a00d400f83af203e00742e98ea3110e10a405280930146042c02390b9007201f4196805309a203bc05783650609014e2148093007239b2023cd5d075e1b443d480b10fdd007601a801d003e06ac8818046809b00d4026814f22063e0a026d02124823e6c25180190052009401a801d003e0ebc2228f4d0726176c33781a703ba0134161864e809b19bc1d78f69059e) (ReplayFast.packedGroup 6 0x475a005c0470002328c073800f072e002a007cca3072e147400481710086248c26e9156800f011c0008ca30a3a19c441c8055000e026c0a08262800f05c4000851d0386011c02a80f1194619c42a78551007e0e5c00480e70086127c00383230bba09a40258097205e003c026c83d10a621442d8885e801f002c007882480970ea47f68106808f435c000400f83664374007404180820c9419480d50006206a020c1e3000100de1da8c82804f00d494d8037004e3f9201dc3ed071100e629a8122806f15140764035883a03b2019c55b01d900b60328f18805700fc03f402980ca081a004c4d50011002e0058f28803f0194879401d8aae03b2000c1010001006e140864e8033422c0764015a0fe1ea42b8837f0cfa471a006c5210009000e00685290712005400e8077001a14a428f9017003200ac850801b000619f42e885c9038a09aa00dc01d002a003429483890a3e05840da801b004a405a00dc0fd0aaa154c05380b9003a00342ba80150a520e2428f8525008a06d480b80291066007c0a3800d0a4a0114294801d002a0e240da90a10036000c33e85d10386189c063401d8006006c00e8081012200b200ec01d003600342948045218a14947a98575003e051a016c00d003614a429283c11b1e0f0c02285750aa6155400a8003014e00b413480c3007617440e0806e805b0ca400ec00d003614a429283d50a3e0f0402290c50069006e00a80030036024400e802d00661124016801d0036024400a87ed0006152c32f804515c60d3c09283490661007600e802d801a005429483890a3e111479b8076803b197c006851f0036024429280150a521fb42a9804506520c8c00e803b028a04f401683c71c924a7c8e482530cfa02d2016c01b0122003429280150fda154c001851f01fa152c016929f095e19f40eb402d8cbe011480485d100da00b417f805904d500b60729062803b00342ba804506460ca400d80910a4a005429487ed0a96197c2248413070a18644478037003a00b200dc00d0a4a005429487ed0aea154c2aa854b0cbe0114053801b00ea3de4191844908260e1401b8147005a42a407185870c9d00de76384e30b0e44d200dc01b001a19f40018045002f070c0b080168037006c00683d50a4a011407f851f0a5200d62e880568037003400a8529071217448508076802f189c69540158ae60032007c1b30535003601a801b0a9e179c795801b0a9e155432f80371ece00341d091cf0226014408a8015005216942de8faf00ba0f22006c041008e00dc7b38f2b0036155400280030cbe01140be808b001a0b0c2e2914b019a1e4c85f801708a20a1c198400d9e5600142aa804702fa022c01b8f6708e215dc008801b0a9e00342a5865f008a19cc2b782df0222192c1c485d7001e19640fc8d510071011e00880371ece3cac2aa800d008215dc23881770646011c08884e507121754795854f000a26847b3860305c2000c02281cd0fce049434e8068808f3d9c7e785c5008d010600880371ece006c2a7800d000a000c2a5865f008a15ec6248f1d039a0f746948627035a17442d2893709ca094c85f85ff1ff100de79582c70a9e22240068005000609a400884e5031e012a00dc54f1e56011400282ff0cbe006c01b80711dbd00de00d8011000600141348f2b008a0bfc2aa800d05c2152c076865f0bae175406b864d04e60a0c161811505820a0485484cb2542189c0e6836f07ba34040298a4b0c2d006e0268011000600141348f2b008a0bfc2aa800d0a9603b432f86730ade00dc02083890bae1754240848708fe011c03591c90c32165c0ba801a80d70e2423f84870aaa2384272818e809b153c7958045000a0bfc32f804d00d61754038c5530b8605ec7fa406b809a000c0028f2b008a0bfc170865f1dbe40d413785d7005200641c68281099639fc02e8627039a284c1b7815d200501360088003000a09a4795804505fe1554006865f006e01041c485d70baa121c23f8047009623842cb86192391012e13484e513e9011e16881d911ad01067958045000a0bfc1f5804d010e0b1c161807d0bba37bc913401f8a96057c0688126801b000c02281c30b5600340208036801b000c0028045038609a42eb83890b563e0c2e8903f07ba0aea001c00d045a000c006801f1e56152c02280471ece3e6402583cd00f201ac6bd85dd044611642fe406b801a011400f8f2b0096011c7b381650a96000c2a78f2d1a16197c7cc90410aa60f3479a806b00e601c48a68005049a095c17f407183fa0f34076807b007a134c258832f024201c203dc1c71e72108c2ee4073880a4972035c01f008e01140068f2b00960f3403c81fd1a16152c001854f1e5a3d9c7cc865f2146112c2ee8e3b0b221eea025c00d00060cbc2a58321066e153c00f85ab037a3cb40028045031603fc95740478006003400f80050a96197c022845f00f6153c34480470ba2175c19781b9037a169c2d5806b07123f341908223066e01cc80d8aa7024a12148b481a5099605b402540739f9a0e24035845f000a197c0228623012212340d18103009733fc02591f911d9011e34480030a9e155403d801f001a3fc479580050a9603b432f80451a1607f408980470bba1844883848503a60cbc0908071015e3c8a038c4cb00e5011e2a78555001a007c795804500060f348ff8d0b000a)) (q (ReplayFast.packedGroup 5 0x32445ac8c8f00522be2007c001030609dc003800300ce00b454781f7036616743fa8aed0c5a29f2003c001000a19f40008005000e00441948327103e0eec293800f0bb900461938011001f003c00040118002001c00280110a4e078c01b85dc8023000400280070986149c33c800f0bba16941d683bf0c9e004465f8fec8023000400380050a4e003c2ee83bb0cf2130c0f191ab00b60004002852702c2001c33c84c3001e46ac69e85dd0b4a193c18e84c906523f5c1ba80e116560c3400840078002004c00c81e3000e0f1400080050a4e05840098019001e19f419481e3000e0c7476f80210bba002c66d82ef00360c9c9298fbd1a7a134453c87a90072004432492a7030a00c418640138002003c002867d0652149c19281e3000e31cc26d801307ca00540b082d100160c9c0128ed504d500960f78000802b000419481e3000a001c00a8527001e0c9463983e50cfa0584929800a802b00040028527000e003c192832918e60f9433e81e302c2002c00a8327063a2adc7c440158002001433e8527064a0584003800f065231cc1f2800b00020014262800f0cf2149c19281e30bba122400a8327007a3282011cc1f0911006e00085d70911005e2c380351bde009c22582252035003e19280050cfa17441938016801735a46b2803b1acd002601a8444800f000400381fb0016198c28e8009000e127c0228f6b001e03e400d8023203205c40c082691fb646ac00891c11a31008e00d800b0bb9006e651851d000e198c007860707be127c19a80f301f201140058adb00be018c04a8723005e20e2007c0450a3a00243b286bc8017435c00585d10bae198c28e8007093e03e407986071956193c13e9239004a3992005c51d00124844003c0011946000428e80070bae17443ec849f077e0eb42d28ea10046399408490c2800f001c027851b04e20002003c0010a3a0024003800b10fa003c2a786931195003e00480488017000400580070a3a002460c400b808e0004651802b0a3a00240b8800b21220c8c25682630bb9002e000851d194620e4023803f093e19c40284007808e0004651802b072e147400480e70ce205c4021849f000e15f431e85810036070c02588390aa2153c026800f12be0a54385876d00150136338801b072e010c0458097013245d41ad8109009a0ff47068b6f09ba33ac422404b8002328c28e8047001200ac02586e880a3193c08483831fd9012e003863d008e039c02180010a3a05c4338849f0afa006c14a870b0eda160465183971efa002c007810900c2018c5b78600801704c42d14007800e000428e800900161ba2007c0f1007e05c48538593074a) (ReplayFast.packedGroup 4 0x1c0008005141a1a7c004400180060002002c0051699002600289ac800f445c002c001000a19f40058325000e002419480410ad1002e1948325000e03fc0b08cda80130004004800706520c9405b80ff0ac2336a004c69b0002000c19488f90002004403281830006001c18e898f04ee277400284fb01d2463c386874f097a1254004800d0baa002c00f89f080130c9c004400b8002000c00685d718f100260008003000e27740c180e9000a13ec0088065063a263c8c7870d0e9e12f424a84930e0a1c5473183970652292c0078277064a00242608def0b0e005c6288f8320464114059800a80130004001800713ba060c00284fb1496398c1cb80fb0982315400480350066008a008c0010006001c18e898f03060ca44ee800509f628cc07481611496463c386874f097a125400e8af4801f0c9c0008003000e0c744c781830652277400284fb001e00442e8801314822d745478b5b01d201942c190d9231e1c140a9801d16a5004e00083290006001c18e898f0306003c00885d10cbe4a8c13b89dd000a13ec0098a7b15fa03a403281ad21b23dd400e8c7a802700040018007063a263c0c1832913ba0c940fb801314fa248c0748065035a38948a38e9e802700040fb8277000600a457d8a330c0a160c074830b07e20ccc04240118306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28364 : (runProg 6 (evenMask 217) (s28364,get4 s28364 0) p28364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h111 h116 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s28364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1067,Z1067⟩,⟨(R u116 Z1850 116),Z5589,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2771 u125 125),Z7064,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,(R Z4458 u120 120),Z296,Z296⟩,⟨(R u121 Z1274 121),Z5052,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z5807,Z2067,Z2067⟩,⟨Z3211,Z7346,Z3211,Z3211⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5176 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2245,(R (R Z6765 u4 4) u68 68),Z2245,Z2245⟩,⟨Z3545,Z7793,Z3545,Z3545⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4812 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1675 1),Z5344,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z4899 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1919,Z5637,Z1919,Z1919⟩,⟨(R Z2873 u120 120),Z7103,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4586,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1317,(R Z5077 u84 84),Z1317,Z1317⟩,⟨(R u121 Z2115 121),(R Z5851 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨Z647,(R (R (R Z4764 u12 12) u76 76) u84 84),Z647,Z647⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5206,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2276,(R (R Z6788 u4 4) u68 68),Z2276,Z2276⟩,Z3609⟩,⟨⟨(R u65 Z853 65),(R (R Z4829 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5402,Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),Z6897,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z5698,Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R Z5113 u84 84),Z1368,Z1368⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6721 u4 4) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3413,Z7569,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4780 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1583,Z5246,Z1583,Z1583⟩,⟨(R u111 Z2334 111),(R (R Z6811 u4 4) u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3674⟩,⟨⟨(R Z911 u84 84),(R (R Z4845 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z6939,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1201,(R Z4988 u120 120),Z1201,Z1201⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7274,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4732,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5138 u84 84),Z1394,Z1394⟩,⟨Z2217,(R (R Z6741 u4 4) u68 68),Z2217,Z2217⟩,⟨Z3471,Z7668,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u111 Z2446 111),(R (R Z6835 u4 4) u68 68),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3739⟩,⟨⟨(R Z966 u84 84),(R (R Z4863 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1813,(R Z5529 u120 120),Z1813,Z1813⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6993,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4044 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,(R (R Z4884 u12 12) u76 76),Z1074,Z1074⟩,⟨(R u116 Z1861 116),Z5609,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2830,Z7072,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),Z4478,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5059 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),(R Z5820 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u111 Z3257 111),Z7358,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R (R Z5187 u84 84) u120 120),Z1461,Z1461⟩,⟨Z2253,(R (R Z6769 u4 4) u68 68),Z2253,Z2253⟩,Z3566⟩,⟨⟨Z811,(R (R Z4816 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5354,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R (R Z6870 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z4903 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1923,(R Z5651 u120 120),Z1923,Z1923⟩,⟨Z2877,Z7113,Z2877,Z2877⟩⟩,⟨⟨Z334,Z4618,Z334,Z334⟩,⟨Z1328,(R (R Z5085 u84 84) u120 120),Z1328,Z1328⟩,⟨(R u121 Z2123 121),(R Z5861 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨Z652,(R (R Z4768 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5219 u120 120),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2285,(R (R Z6795 u4 4) u68 68),Z2285,Z2285⟩,Z3632⟩,⟨⟨Z864,(R (R Z4833 u12 12) u76 76),Z864,Z864⟩,⟨Z1743,Z5417,Z1743,Z1743⟩,⟨Z2596,Z6918,Z2596,Z2596⟩,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4244 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z4938,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5704,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5120 u84 84),Z1373,Z1373⟩,⟨Z2177,(R (R Z6726 u4 4) u68 68),Z2177,Z2177⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4784 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,Z5268,Z1588,Z1588⟩,⟨(R u111 Z2429 111),(R (R Z6818 u4 4) u68 68),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3708⟩,⟨⟨Z915,(R (R Z4849 u12 12) u76 76),Z915,Z915⟩,⟨Z1763,Z5490,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z6950,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z4366,Z268,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),Z5002,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),(R Z5780 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3056 121),Z7297,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z459,(R (R Z4736 u12 12) u76 76),Z459,Z459⟩,⟨Z1399,(R Z5150 u84 84),Z1399,Z1399⟩,⟨(R u111 Z2222 111),(R (R Z6747 u4 4) u68 68),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩,⟨⟨Z774,(R (R Z4800 u12 12) u76 76),Z774,Z774⟩,⟨(R u94 Z1635 94),(R Z5310 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u111 Z2451 111),(R (R Z6843 u4 4) u68 68),(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3775⟩,⟨⟨Z971,(R (R Z4867 u12 12) u76 76),Z971,Z971⟩,⟨Z1817,Z5542,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z7000,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4051 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z4888 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1893,Z5617,Z1893,Z1893⟩,⟨Z2862,Z7078,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z321 71),(R Z4544 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1302,(R Z5067 u84 84),Z1302,Z1302⟩,⟨(R Z2082 u120 120),(R Z5840 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7449,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u94 Z1475 94),Z5193,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2263,(R (R Z6774 u4 4) u68 68),Z2263,Z2263⟩,Z3572⟩,⟨⟨(R u1 Z825 1),(R (R Z4820 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5379 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4166 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z4911 u84 84),Z1129,Z1129⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R u64 Z2898 64),Z7124,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4646,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1346,(R Z5096 u84 84),Z1346,Z1346⟩,⟨Z2131,(R (R Z6713 u4 4) u68 68),Z2131,Z2131⟩,⟨Z3376,Z7522,Z3376,Z3376⟩⟩,⟨⟨Z663,(R (R Z4772 u12 12) u76 76),Z663,Z663⟩,⟨(R u94 Z1547 94),Z5229,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2293 u76 76),(R (R Z6799 u4 4) u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3647⟩,⟨⟨Z879,(R (R Z4837 u12 12) u76 76),Z879,Z879⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨Z2629,Z6923,Z2629,Z2629⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4260,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4949 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5718,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7203,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),Z4715,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z5125 u84 84),Z1379,Z1379⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6733 u4 4) u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3443,Z7633,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4788 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,Z5276,Z1597,Z1597⟩,⟨(R u111 Z2434 111),(R (R Z6825 u4 4) u68 68),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3715⟩,⟨⟨Z926,(R (R Z4854 u12 12) u76 76),Z926,Z926⟩,⟨Z1771,(R Z5507 u120 120),Z1771,Z1771⟩,⟨(R u116 Z2694 116),Z6959,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨Z272,(R Z4410 u120 120),Z272,Z272⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5018 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2036,(R Z5787 u120 120),Z2036,Z2036⟩,⟨(R u121 Z3060 121),Z7303,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,(R (R Z4740 u12 12) u76 76),Z473,Z473⟩,⟨Z1407,(R Z5156 u84 84),Z1407,Z1407⟩,⟨(R u111 Z2226 111),(R (R Z6751 u4 4) u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3512,Z7737,Z3512,Z3512⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4804 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u94 Z1643 94),(R Z5324 u120 120),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u64 Z2473 64),(R (R Z6851 u4 4) u68 68),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3783⟩,⟨⟨(R Z992 u52 52),(R (R Z4871 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1823,Z5553,Z1823,Z1823⟩,⟨Z2757,Z7039,Z2757,Z2757⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4111 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4895 u12 12) u76 76) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z5632,Z1902,Z1902⟩,⟨Z2866,Z7085,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z326 71),(R Z4579 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5072 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7494,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z609,(R (R (R Z4760 u12 12) u76 76) u84 84),Z609,Z609⟩,⟨Z1487,Z5199,Z1487,Z1487⟩,⟨Z2269,(R (R Z6782 u4 4) u68 68),Z2269,Z2269⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R (R Z4825 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5395,Z1723,Z1723⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4180 u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z4918 u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5679,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7146,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4662 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5102 u84 84),Z1358,Z1358⟩,⟨Z2151,(R (R Z6717 u4 4) u68 68),Z2151,Z2151⟩,⟨Z3385,Z7535,Z3385,Z3385⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4776 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1560,Z5241,Z1560,Z1560⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6806 u4 4) u68 68),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3656⟩,⟨⟨Z897,(R (R Z4841 u12 12) u76 76),Z897,Z897⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R Z2637 u52 52),Z6932,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4303 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u71 Z2007 71),(R Z5740 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7229,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4726 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5129 u84 84),Z1390,Z1390⟩,⟨Z2204,(R (R Z6737 u4 4) u68 68),Z2204,Z2204⟩,⟨Z3455,Z7651,Z3455,Z3455⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4792 u12 12) u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1602,Z5292,Z1602,Z1602⟩,⟨(R u111 Z2440 111),(R (R Z6831 u4 4) u68 68),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3733⟩,⟨⟨Z954,(R (R Z4859 u12 12) u76 76),Z954,Z954⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨(R (R u116 Z2713 116) u120 120),Z6978,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z4422,Z292,Z292⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨(R u116 Z3105 116),Z7309,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z486,(R (R Z4744 u12 12) u76 76),Z486,Z486⟩,⟨Z1424,(R Z5172 u84 84),Z1424,Z1424⟩,⟨Z2239,(R (R Z6757 u4 4) u68 68),Z2239,Z2239⟩,⟨Z3527,Z7750,Z3527,Z3527⟩⟩,⟨⟨Z800,(R (R Z4808 u12 12) u76 76),Z800,Z800⟩,⟨(R Z1657 u128 128),Z5336,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2498,(R (R Z6857 u4 4) u68 68),Z2498,Z2498⟩,Z3789⟩,⟨⟨Z1044,(R (R Z4875 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1845,(R Z5574 u120 120),Z1845,Z1845⟩,⟨(R (R Z2766 u118 118) u125 125),Z7058,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,(R (R Z4881 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u116 Z1852 116),(R Z5595 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2825,Z7067,Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z4459 u120 120),Z297,Z297⟩,⟨(R u121 Z1276 121),(R Z5054 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,(R Z5808 u120 120),Z2069,Z2069⟩,⟨(R u111 Z3254 111),Z7349,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z491,(R (R Z4749 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5180 u84 84) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2247,(R (R Z6766 u4 4) u68 68),Z2247,Z2247⟩,⟨Z3550,Z7823,Z3550,Z3550⟩⟩,⟨⟨Z808,(R (R Z4813 u12 12) u76 76),Z808,Z808⟩,⟨(R u65 Z1689 65),Z5345,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1107 94),(R (R Z4900 u12 12) u76 76),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1920,(R Z5640 u120 120),Z1920,Z1920⟩,⟨(R Z2874 u120 120),Z7107,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4610 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5079 u84 84),Z1322,Z1322⟩,⟨(R u121 Z2117 121),Z5852,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩,⟨⟨Z649,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z649,Z649⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5207,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2279,(R (R Z6789 u4 4) u68 68),Z2279,Z2279⟩,Z3611⟩,⟨⟨(R u65 Z854 65),(R (R Z4830 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z5405 u120 120),Z1739,Z1739⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6900,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3875⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4238,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,(R Z5699 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7163,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4683 u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1369,(R Z5117 u84 84),Z1369,Z1369⟩,⟨Z2164,(R (R Z6723 u4 4) u68 68),Z2164,Z2164⟩,⟨Z3415,Z7572,Z3415,Z3415⟩⟩,⟨⟨(R u94 Z692 94),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1584,Z5248,Z1584,Z1584⟩,⟨(R u111 Z2336 111),(R (R Z6812 u4 4) u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3675⟩,⟨⟨(R Z912 u84 84),(R (R (R Z4846 u12 12) u76 76) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1760,(R Z5470 u120 120),Z1760,Z1760⟩,⟨(R u116 Z2645 116),Z6941,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,Z4989,Z1203,Z1203⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5773,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3047 121),Z7293,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,(R Z5142 u84 84),Z1395,Z1395⟩,⟨Z2219,(R (R Z6742 u4 4) u68 68),Z2219,Z2219⟩,⟨Z3472,Z7688,Z3472,Z3472⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4797 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1614,Z5299,Z1614,Z1614⟩,⟨(R u111 Z2448 111),(R (R Z6839 u4 4) u68 68),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3741⟩,⟨⟨(R Z967 u84 84),(R (R Z4864 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,Z5530,Z1814,Z1814⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6995,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4046 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1075,(R (R Z4885 u12 12) u76 76),Z1075,Z1075⟩,⟨(R Z1866 u68 68),Z5610,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2831,Z7073,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),Z4482,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,(R Z5060 u84 84),Z1282,Z1282⟩,⟨Z2078,Z5821,Z2078,Z2078⟩,⟨(R (R Z3259 u125 125) u128 128),Z7363,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,(R (R (R Z4753 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5188 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,(R (R Z6770 u4 4) u68 68),Z2254,Z2254⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R (R Z4817 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5360 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1116 94),(R Z4904 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u64 Z2886 64),Z7114,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4639 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1331 94),(R Z5087 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2125 121),Z5862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩,⟨⟨Z653,(R (R Z4769 u12 12) u76 76),Z653,Z653⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5221,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2290 u76 76),(R (R Z6796 u4 4) u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3635⟩,⟨⟨Z871,(R (R Z4834 u12 12) u76 76),Z871,Z871⟩,⟨Z1744,Z5419,Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6919,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z4939,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5706 u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7177,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4692,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,(R Z5121 u84 84),Z1375,Z1375⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6727 u4 4) u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4785 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,Z5271,Z1589,Z1589⟩,⟨(R u111 Z2430 111),(R (R Z6819 u4 4) u68 68),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3710⟩,⟨⟨(R Z916 u84 84),(R (R Z4850 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1764,(R Z5491 u120 120),Z1764,Z1764⟩,⟨Z2651,Z6951,Z2651,Z2651⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,Z4370,Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),Z5012,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5783 u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3057 121),Z7298,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4737 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1401,(R Z5151 u84 84),Z1401,Z1401⟩,⟨Z2223,(R (R Z6748 u4 4) u68 68),Z2223,Z2223⟩,⟨Z3505,Z7714,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4801 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R Z5311 u120 120),Z1637,Z1637⟩,⟨(R u111 Z2452 111),(R (R Z6844 u4 4) u68 68),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3776⟩,⟨⟨Z972,(R (R Z4868 u12 12) u76 76),Z972,Z972⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R (R Z2741 u54 54) u61 61),Z7001,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4063,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1082,Z1082⟩,⟨Z1898,Z5621,Z1898,Z1898⟩,⟨Z2863,Z7081,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),Z4547,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5069 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7457,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u94 Z1476 94),Z5194,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2264 u12 12),(R (R Z6775 u4 4) u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3574⟩,⟨⟨(R u1 Z827 1),(R (R Z4821 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5387 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z4914 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R (R Z2901 u52 52) u54 54),Z7130,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4648,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1347,(R Z5098 u84 84),Z1347,Z1347⟩,⟨Z2136,(R (R Z6714 u4 4) u68 68),Z2136,Z2136⟩,⟨Z3378,Z7523,Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4773 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R Z2294 u76 76),(R (R Z6800 u4 4) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3651⟩,⟨⟨Z882,(R (R Z4838 u12 12) u76 76),Z882,Z882⟩,⟨Z1751,Z5435,Z1751,Z1751⟩,⟨Z2632,Z6925,Z2632,Z2632⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4264,Z194,Z194⟩,⟨(R u71 Z1174 71),Z4950,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R Z5722 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7204,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R Z5126 u84 84),Z1386,Z1386⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6734 u4 4) u68 68),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3445,Z7634,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4789 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z5278,Z1598,Z1598⟩,⟨(R u111 Z2435 111),(R (R Z6828 u4 4) u68 68),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3716⟩,⟨⟨Z935,(R (R (R Z4856 u12 12) u76 76) u120 120),Z935,Z935⟩,⟨Z1773,Z5509,Z1773,Z1773⟩,⟨(R u116 Z2695 116),Z6972,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨Z286,(R Z4411 u120 120),Z286,Z286⟩,⟨Z1235,Z5021,Z1235,Z1235⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨Z3071,Z7306,Z3071,Z3071⟩⟩,⟨⟨Z476,(R (R Z4741 u12 12) u76 76),Z476,Z476⟩,⟨Z1409,(R Z5157 u84 84),Z1409,Z1409⟩,⟨(R u111 Z2228 111),(R (R Z6753 u4 4) u68 68),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3515,Z7740,Z3515,Z3515⟩⟩,⟨⟨Z788,(R (R Z4805 u12 12) u76 76),Z788,Z788⟩,⟨(R u94 Z1644 94),Z5327,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u111 Z2485 111),(R (R Z6852 u4 4) u68 68),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3784⟩,⟨⟨(R (R Z996 u4 4) u52 52),(R (R Z4872 u12 12) u76 76),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1829,(R Z5556 u120 120),Z1829,Z1829⟩,⟨Z2758,Z7054,Z2758,Z2758⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4896 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,Z5634,Z1903,Z1903⟩,⟨Z2868,Z7088,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z327 71),(R Z4580 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5073 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2097 57),(R Z5847 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7497,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z618,(R (R (R Z4761 u12 12) u76 76) u84 84),Z618,Z618⟩,⟨(R Z1499 u125 125),Z5200,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2270,(R (R Z6783 u4 4) u68 68),Z2270,Z2270⟩,Z3594⟩,⟨⟨(R u65 Z847 65),(R (R Z4826 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5397,Z1724,Z1724⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z4921,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5684 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7147,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4663 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,(R Z5105 u84 84),Z1361,Z1361⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6718 u4 4) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3386,Z7541,Z3386,Z3386⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4777 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1566,Z5243,Z1566,Z1566⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6807 u4 4) u68 68),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3658⟩,⟨⟨Z899,(R (R Z4842 u12 12) u76 76),Z899,Z899⟩,⟨Z1755,(R Z5451 u120 120),Z1755,Z1755⟩,⟨(R Z2638 u52 52),Z6934,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4304 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,(R Z4976 u120 120),Z1195,Z1195⟩,⟨(R u71 Z2010 71),(R Z5751 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z7232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4727 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5132 u84 84),Z1391,Z1391⟩,⟨Z2209,(R (R Z6738 u4 4) u68 68),Z2209,Z2209⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4793 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z5293,Z1603,Z1603⟩,⟨(R u111 Z2441 111),(R (R Z6832 u4 4) u68 68),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3735⟩,⟨⟨Z958,(R (R Z4860 u12 12) u76 76),Z958,Z958⟩,⟨Z1791,(R Z5518 u120 120),Z1791,Z1791⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6983,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z4444,Z293,Z293⟩,⟨(R u121 Z1265 121),Z5038,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,Z5798,Z2057,Z2057⟩,⟨(R u116 Z3106 116),Z7310,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4745 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1427,(R Z5173 u84 84),Z1427,Z1427⟩,⟨Z2242,(R (R Z6759 u4 4) u68 68),Z2242,Z2242⟩,⟨Z3530,Z7754,Z3530,Z3530⟩⟩,⟨⟨Z804,(R (R Z4809 u12 12) u76 76),Z804,Z804⟩,⟨(R u1 Z1663 1),(R Z5337 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6858 u4 4) u68 68),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3801⟩,⟨⟨Z1046,(R (R Z4876 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1846,(R Z5584 u120 120),Z1846,Z1846⟩,⟨(R (R Z2767 u118 118) u125 125),Z7059,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4042 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,(R (R Z4882 u12 12) u76 76),Z1072,Z1072⟩,⟨(R u116 Z1856 116),Z5597,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2826,Z7068,Z2826,Z2826⟩⟩,⟨⟨Z298,Z4464,Z298,Z298⟩,⟨(R u121 Z1277 121),(R Z5055 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R Z5811 u120 120),Z2071,Z2071⟩,⟨Z3255,Z7355,Z3255,Z3255⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4750 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5182 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2248,(R (R Z6767 u4 4) u68 68),Z2248,Z2248⟩,⟨Z3563,Z7826,Z3563,Z3563⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4814 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),Z5346,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R Z6865 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1108,Z1108⟩,⟨Z1921,(R Z5647 u120 120),Z1921,Z1921⟩,⟨(R Z2875 u120 120),Z7108,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4612 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1325 94),(R Z5080 u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u121 Z2119 121),(R Z5857 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7508,Z3321,Z3321⟩⟩,⟨⟨Z650,(R (R (R Z4766 u12 12) u76 76) u84 84),Z650,Z650⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5208,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2280,(R (R Z6793 u4 4) u68 68),Z2280,Z2280⟩,Z3613⟩,⟨⟨(R u65 Z856 65),(R (R Z4831 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5415 u120 120),Z1740,Z1740⟩,⟨(R u116 Z2589 116),Z6901,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨(R u71 Z1161 71),Z4933,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5701,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨Z1370,(R Z5118 u84 84),Z1370,Z1370⟩,⟨Z2166,(R (R Z6724 u4 4) u68 68),Z2166,Z2166⟩,⟨Z3422,Z7593,Z3422,Z3422⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4782 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1585,Z5249,Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6813 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R Z913 u84 84),(R (R Z4847 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,Z5477,Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z6942,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4359 u120 120),Z247,Z247⟩,⟨Z1210,(R Z4999 u120 120),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5776 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R Z4734 u12 12) u76 76),Z436,Z436⟩,⟨Z1396,(R Z5148 u84 84),Z1396,Z1396⟩,⟨(R u111 Z2220 111),(R (R Z6743 u4 4) u68 68),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3473,Z7692,Z3473,Z3473⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4798 u12 12) u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u94 Z1633 94),(R Z5300 u120 120),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u111 Z2449 111),(R (R Z6840 u4 4) u68 68),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3756⟩,⟨⟨(R Z968 u84 84),(R (R (R Z4865 u12 12) u76 76) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1815,Z5531,Z1815,Z1815⟩,⟨Z2719,Z6996,Z2719,Z2719⟩,(R (R Z4015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4047 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1076,Z1076⟩,⟨Z1871,(R Z5614 u120 120),Z1871,Z1871⟩,⟨Z2836,Z7075,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,(R Z5065 u84 84),Z1288,Z1288⟩,⟨(R Z2079 u120 120),(R Z5825 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7366,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z531,(R (R (R Z4754 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5190 u84 84) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,(R (R Z6771 u4 4) u68 68),Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u1 Z817 1),(R (R Z4818 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4138 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1119 94),(R Z4905 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1925,Z5661,Z1925,Z1925⟩,⟨(R u64 Z2887 64),Z7117,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4640 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1338 u122 122),(R Z5092 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2126 121),(R Z5867 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩,⟨⟨Z654,(R (R Z4770 u12 12) u76 76),Z654,Z654⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5222,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2291 u76 76),(R (R Z6797 u4 4) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3642⟩,⟨⟨Z875,(R (R (R Z4835 u12 12) u76 76) u120 120),Z875,Z875⟩,⟨Z1746,Z5424,Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),Z6920,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z4942,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5709,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7179,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4710 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5123 u84 84),Z1376,Z1376⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6731 u4 4) u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3428,Z7623,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4786 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,Z5273,Z1592,Z1592⟩,⟨(R u111 Z2431 111),(R (R Z6820 u4 4) u68 68),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3712⟩,⟨⟨Z917,(R (R Z4852 u12 12) u76 76),Z917,Z917⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2655,Z6953,Z2655,Z2655⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,Z4386,Z270,Z270⟩,⟨(R Z1232 u120 120),Z5013,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,Z5785,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z7300,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4738 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1403,(R Z5153 u84 84),Z1403,Z1403⟩,⟨Z2224,(R (R Z6749 u4 4) u68 68),Z2224,Z2224⟩,⟨Z3508,Z7717,Z3508,Z3508⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4802 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z5318,Z1638,Z1638⟩,⟨(R u111 Z2453 111),(R (R Z6848 u4 4) u68 68),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3780⟩,⟨⟨Z975,(R (R Z4869 u12 12) u76 76),Z975,Z975⟩,⟨Z1819,(R Z5548 u120 120),Z1819,Z1819⟩,⟨(R (R Z2743 u54 54) u61 61),Z7033,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z4892 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1899,(R Z5622 u120 120),Z1899,Z1899⟩,⟨Z2864,Z7083,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),Z4548,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5070 u84 84) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5842,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7489,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u94 Z1481 94),Z5195,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2265 u12 12),(R (R Z6779 u4 4) u68 68),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5391,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6891,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z4915 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5677 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7133,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4652,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1349,(R (R Z5099 u84 84) u120 120),Z1349,Z1349⟩,⟨Z2138,(R (R Z6715 u4 4) u68 68),Z2138,Z2138⟩,⟨Z3382,Z7526,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4774 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨Z2295,(R (R Z6801 u4 4) u68 68),Z2295,Z2295⟩,Z3653⟩,⟨⟨Z883,(R (R Z4839 u12 12) u76 76),Z883,Z883⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨Z2633,Z6927,Z2633,Z2633⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4292,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z4959,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7211,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4723 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5127 u84 84),Z1388,Z1388⟩,⟨Z2189,(R (R Z6735 u4 4) u68 68),Z2189,Z2189⟩,⟨Z3451,Z7639,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4790 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5282 u120 120),Z1600,Z1600⟩,⟨(R u111 Z2437 111),(R (R Z6829 u4 4) u68 68),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3725⟩,⟨⟨Z938,(R (R Z4857 u12 12) u76 76),Z938,Z938⟩,⟨Z1779,Z5511,Z1779,Z1779⟩,⟨(R u116 Z2700 116),Z6973,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4412 u120 120),Z288,Z288⟩,⟨(R u57 Z1239 57),Z5025,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R Z5793 u120 120),Z2042,Z2042⟩,⟨(R u64 Z3090 64),Z7307,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z484,(R (R Z4742 u12 12) u76 76),Z484,Z484⟩,⟨Z1412,(R Z5158 u84 84),Z1412,Z1412⟩,⟨Z2230,(R (R Z6754 u4 4) u68 68),Z2230,Z2230⟩,⟨Z3517,Z7742,Z3517,Z3517⟩⟩,⟨⟨Z794,(R (R Z4806 u12 12) u76 76),Z794,Z794⟩,⟨(R u94 Z1646 94),Z5329,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u111 Z2487 111),(R (R Z6855 u4 4) u68 68),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3786⟩,⟨⟨Z1023,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1023,Z1023⟩,⟨(R Z1839 u52 52),(R Z5569 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2761,Z7055,Z2761,Z2761⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z4897 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1905,(R Z5635 u120 120),Z1905,Z1905⟩,⟨Z2869,Z7089,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z328 71),Z4583,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1315 94),(R Z5074 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u57 Z2099 57),Z5848,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7501,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z620,(R (R (R Z4762 u12 12) u76 76) u84 84),Z620,Z620⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5201,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2271,(R (R Z6785 u4 4) u68 68),Z2271,Z2271⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R (R Z4827 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5400 u120 120),Z1726,Z1726⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6895,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7148,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4664 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,(R Z5109 u84 84),Z1363,Z1363⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6719 u4 4) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3388,Z7548,Z3388,Z3388⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4778 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1579,(R Z5244 u120 120),Z1579,Z1579⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6808 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z909,(R (R Z4843 u12 12) u76 76),Z909,Z909⟩,⟨Z1757,Z5453,Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z6936,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4307,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,Z4978,Z1197,Z1197⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5758 u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3033 57),Z7253,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4728 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5135 u84 84) u120 120),Z1392,Z1392⟩,⟨(R Z2210 u47 47),(R (R Z6739 u4 4) u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3469,Z7656,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4794 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5294,Z1604,Z1604⟩,⟨(R u111 Z2443 111),(R (R Z6833 u4 4) u68 68),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3737⟩,⟨⟨Z961,(R (R Z4861 u12 12) u76 76),Z961,Z961⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6988,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨Z294,Z4448,Z294,Z294⟩,⟨(R u121 Z1270 121),(R Z5039 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z5799 u120 120),Z2058,Z2058⟩,⟨(R u116 Z3117 116),Z7320,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4746 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1433,(R Z5174 u84 84),Z1433,Z1433⟩,⟨Z2243,(R (R Z6760 u4 4) u68 68),Z2243,Z2243⟩,⟨Z3531,Z7778,Z3531,Z3531⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1672 1),Z5338,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R (R Z6859 u4 4) u68 68),Z2507,Z2507⟩,Z3803⟩,⟨⟨Z1049,(R (R Z4877 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u116 Z1847 116),(R Z5585 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7061,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4043 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1073,(R (R Z4883 u12 12) u76 76),Z1073,Z1073⟩,⟨(R u116 Z1858 116),Z5608,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2827,Z7070,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),Z4466,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R Z5058 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,(R Z5815 u120 120),Z2074,Z2074⟩,⟨(R u111 Z3256 111),Z7356,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,(R (R Z5184 u84 84) u120 120),Z1447,Z1447⟩,⟨Z2250,(R (R Z6768 u4 4) u68 68),Z2250,Z2250⟩,Z3564⟩,⟨⟨(R Z810 u76 76),(R (R Z4815 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5349 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1110 94),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1922,(R Z5650 u120 120),Z1922,Z1922⟩,⟨(R Z2876 u120 120),Z7112,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1326 94),(R Z5081 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 Z2121 121),Z5858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,Z7512,Z3326,Z3326⟩⟩,⟨⟨Z651,(R (R (R Z4767 u12 12) u76 76) u84 84),Z651,Z651⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5209,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2282,(R (R Z6794 u4 4) u68 68),Z2282,Z2282⟩,Z3620⟩,⟨⟨Z859,(R (R Z4832 u12 12) u76 76),Z859,Z859⟩,⟨Z1741,(R Z5416 u120 120),Z1741,Z1741⟩,⟨(R u116 Z2590 116),Z6905,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4242 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4934 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u118 118),Z5703,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),Z7174,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4687,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5119 u84 84),Z1372,Z1372⟩,⟨Z2171,(R (R Z6725 u4 4) u68 68),Z2171,Z2171⟩,⟨Z3424,Z7601,Z3424,Z3424⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4783 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1586,(R Z5265 u120 120),Z1586,Z1586⟩,⟨(R u111 Z2428 111),(R (R Z6814 u4 4) u68 68),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3707⟩,⟨⟨(R Z914 u84 84),(R (R Z4848 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1762,(R Z5478 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z6946,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4360 u120 120),Z267,Z267⟩,⟨(R Z1229 u84 84),Z5001,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5779,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z3055 121),Z7295,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,(R (R Z4735 u12 12) u76 76),Z440,Z440⟩,⟨Z1398,(R Z5149 u84 84),Z1398,Z1398⟩,⟨(R u111 Z2221 111),(R (R Z6744 u4 4) u68 68),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3491,Z7696,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4799 u12 12) u76 76),Z758,Z758⟩,⟨(R u94 Z1634 94),(R Z5307 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u111 Z2450 111),(R (R Z6841 u4 4) u68 68),(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3763⟩,⟨⟨Z969,(R (R Z4866 u12 12) u76 76),Z969,Z969⟩,⟨Z1816,Z5532,Z1816,Z1816⟩,⟨Z2735,Z6997,Z2735,Z2735⟩,(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4048 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z4887 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1879,Z5616,Z1879,Z1879⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z320 71),Z4510,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1290,(R Z5066 u84 84),Z1290,Z1290⟩,⟨(R Z2081 u120 120),Z5839,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7382,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z535,(R (R (R Z4755 u12 12) u76 76) u84 84),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5191 u84 84) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,(R (R Z6772 u4 4) u68 68),Z2259,Z2259⟩,Z3570⟩,⟨⟨(R u1 Z823 1),(R (R Z4819 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5370 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R (R Z6880 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4154 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),(R Z4908 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1928,(R Z5669 u120 120),Z1928,Z1928⟩,⟨Z2888,Z7122,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5095 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z5872 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨Z657,(R (R Z4771 u12 12) u76 76),Z657,Z657⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5225,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2292 u76 76),(R (R Z6798 u4 4) u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3645⟩,⟨⟨Z877,(R (R Z4836 u12 12) u76 76),Z877,Z877⟩,⟨Z1749,(R Z5428 u120 120),Z1749,Z1749⟩,⟨Z2613,Z6922,Z2613,Z2613⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4250,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z4946,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z5714 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7193,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4712 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,(R (R Z5124 u84 84) u120 120),Z1378,Z1378⟩,⟨(R Z2186 u122 122),(R (R Z6732 u4 4) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3430,Z7629,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4787 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,(R Z5274 u120 120),Z1594,Z1594⟩,⟨(R u111 Z2433 111),(R (R Z6822 u4 4) u68 68),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3713⟩,⟨⟨Z922,(R (R Z4853 u12 12) u76 76),Z922,Z922⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨Z2665,Z6955,Z2665,Z2665⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨Z271,Z4408,Z271,Z271⟩,⟨(R (R Z1233 u84 84) u120 120),Z5017,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2035,(R Z5786 u120 120),Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z7302,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4739 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1405,(R (R Z5154 u84 84) u120 120),Z1405,Z1405⟩,⟨Z2225,(R (R Z6750 u4 4) u68 68),Z2225,Z2225⟩,⟨Z3509,Z7729,Z3509,Z3509⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4803 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,Z5320,Z1640,Z1640⟩,⟨Z2454,(R (R Z6849 u4 4) u68 68),Z2454,Z2454⟩,Z3782⟩,⟨⟨Z981,(R (R Z4870 u12 12) u76 76),Z981,Z981⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z7037,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4893 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,Z5624,Z1900,Z1900⟩,⟨Z2865,Z7084,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z325 71),Z4552,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),(R Z5071 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2089 57),(R Z5844 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7490,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1484,Z5197,Z1484,Z1484⟩,⟨(R Z2268 u12 12),(R (R Z6780 u4 4) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R (R Z4824 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5394 u120 120),Z1712,Z1712⟩,⟨Z2556,Z6892,Z2556,Z2556⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4178 u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z4917 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5678,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7141,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z5100 u84 84),Z1355,Z1355⟩,⟨Z2140,(R (R Z6716 u4 4) u68 68),Z2140,Z2140⟩,⟨Z3384,Z7530,Z3384,Z3384⟩⟩,⟨⟨Z680,(R (R Z4775 u12 12) u76 76),Z680,Z680⟩,⟨Z1557,Z5239,Z1557,Z1557⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6802 u4 4) u68 68),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3654⟩,⟨⟨Z887,(R (R Z4840 u12 12) u76 76),Z887,Z887⟩,⟨Z1753,(R Z5440 u120 120),Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z6928,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4301 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,(R Z4963 u120 120),Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R Z5735 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7223,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4724 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5128 u84 84),Z1389,Z1389⟩,⟨Z2198,(R (R Z6736 u4 4) u68 68),Z2198,Z2198⟩,⟨Z3454,Z7643,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4791 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1601,(R Z5289 u120 120),Z1601,Z1601⟩,⟨(R u111 Z2439 111),(R (R Z6830 u4 4) u68 68),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3727⟩,⟨⟨Z943,(R (R Z4858 u12 12) u76 76),Z943,Z943⟩,⟨Z1787,Z5513,Z1787,Z1787⟩,⟨(R u116 Z2706 116),Z6976,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,Z4415,Z289,Z289⟩,⟨(R u57 Z1242 57),(R Z5026 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z5795,Z2044,Z2044⟩,⟨(R (R Z3095 u52 52) u58 58),Z7308,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z485,(R (R Z4743 u12 12) u76 76),Z485,Z485⟩,⟨Z1421,(R Z5164 u84 84),Z1421,Z1421⟩,⟨(R u111 Z2232 111),(R (R Z6756 u4 4) u68 68),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3519,Z7743,Z3519,Z3519⟩⟩,⟨⟨Z799,(R (R Z4807 u12 12) u76 76),Z799,Z799⟩,⟨Z1649,Z5332,Z1649,Z1649⟩,⟨(R u111 Z2489 111),(R (R Z6856 u4 4) u68 68),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3787⟩,⟨⟨Z1032,(R (R Z4874 u12 12) u76 76),Z1032,Z1032⟩,⟨(R (R Z1843 u4 4) u52 52),Z5570,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2764,Z7056,Z2764,Z2764⟩,(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1104 94),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1914,Z5636,Z1914,Z1914⟩,⟨(R Z2872 u120 120),Z7091,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1316,(R Z5075 u84 84),Z1316,Z1316⟩,⟨(R u121 Z2112 121),(R Z5850 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7502,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z646,(R (R (R Z4763 u12 12) u76 76) u84 84),Z646,Z646⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5205 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2274,(R (R Z6786 u4 4) u68 68),Z2274,Z2274⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R (R Z4828 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5401,Z1729,Z1729⟩,⟨(R (R Z2584 u52 52) u58 58),Z6896,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4198,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z4929,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,(R Z5690 u120 120),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7154,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1365,(R (R Z5112 u84 84) u120 120),Z1365,Z1365⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6720 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3412,Z7563,Z3412,Z3412⟩⟩,⟨⟨Z689,(R (R Z4779 u12 12) u76 76),Z689,Z689⟩,⟨Z1580,Z5245,Z1580,Z1580⟩,⟨(R u111 Z2332 111),(R (R Z6810 u4 4) u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3671⟩,⟨⟨Z910,(R (R Z4844 u12 12) u76 76),Z910,Z910⟩,⟨Z1758,(R Z5461 u120 120),Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z6937,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4312,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,Z4983,Z1200,Z1200⟩,⟨(R u71 Z2013 71),(R Z5771 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3045 121),Z7261,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4731,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5137 u84 84),Z1393,Z1393⟩,⟨(R u111 Z2216 111),(R (R Z6740 u4 4) u68 68),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3470,Z7659,Z3470,Z3470⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4795 u12 12) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1605,(R Z5295 u120 120),Z1605,Z1605⟩,⟨(R u111 Z2444 111),(R (R Z6834 u4 4) u68 68),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3738⟩,⟨⟨(R Z964 u84 84),(R (R Z4862 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6992,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨Z295,Z4454,Z295,Z295⟩,⟨(R u121 Z1271 121),(R Z5044 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,(R Z5804 u120 120),Z2061,Z2061⟩,⟨(R (R Z3120 u122 122) u128 128),Z7333,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4747 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5175 u84 84) u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2244,(R (R Z6764 u4 4) u68 68),Z2244,Z2244⟩,⟨Z3534,Z7783,Z3534,Z3534⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4811 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1674 1),Z5339,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R (R Z6862 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨Z1056,(R (R Z4878 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1849,Z5588,Z1849,Z1849⟩,⟨(R (R Z2770 u118 118) u125 125),Z7063,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28364 ok28364)
