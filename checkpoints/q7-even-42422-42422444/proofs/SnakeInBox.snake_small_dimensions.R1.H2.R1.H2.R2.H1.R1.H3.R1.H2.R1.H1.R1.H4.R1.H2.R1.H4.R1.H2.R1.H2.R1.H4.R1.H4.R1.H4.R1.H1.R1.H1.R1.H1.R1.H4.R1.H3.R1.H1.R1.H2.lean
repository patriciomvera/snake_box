import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s39325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 1044957166320730180) (lf 57349)) (node (lf 8043618171440365453450) (lf 85770363011100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 434205) (lf 100063611895862) (lf 434205) (lf 434205)) (node (lf 6913024035) (lf 8781415867995595816972) (lf 6913024035) (lf 6913024035))) (node (node (lf 79791760605869320014209030) (lf 3424627) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3422904355) (lf 1026906485403975708) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 1053952272424058952) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642341) (lf 7969903248337021779988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 425991) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 126451354222632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758972044) (lf 15435956326) (lf 13758972044) (lf 13758972044)) (node (lf 811091) (lf 828753601639006240) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 1106046) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318457409680) (lf 100063611633716) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 828759097586614280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277077) (lf 8781650069469870669862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 87971467575436) (lf 85767678754844) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819292335) (lf 8633977048683239768122) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 972854491232108556) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 55528894308389) (lf 112155286732840) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 13691125836) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249672) (lf 828752501456273430) (lf 15638249672) (lf 15638249672))) (node (node (lf 1543675923) (lf 1035927979182309430) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131685) (lf 94566053478444) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 128651317149802) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 7305766425083811184672) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233365) (lf 702645112269930520) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680279) (lf 109958679560244) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564360392) (lf 972852292208853000) (lf 14564360392) (lf 14564360392)) (node (lf 3211553) (lf 7305766433879904206896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 12819112095) (lf 837755300114546716) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 828750302298767380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552966797) (lf 85770362912779) (lf 112711552966797) (lf 112711552966797)) (node (lf 88858040197222780681601030) (lf 102262098051112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303624) (lf 14228111444) (lf 118760746303624) (lf 118760746303624)) (node (lf 130857655943338) (lf 999900282413105174) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 837764097147093036) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 7305577260705321746440) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394325) (lf 1035911484024455192) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 14630469684) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 6272559594774731063308) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 108863999754308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 1297054836503805968) (lf 8634031075386093895708) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 46734412128261) (lf 981894678385999944) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 9329115176) (lf 1302673) (lf 1302673)) (node (lf 57727112241161) (lf 1053958868151468072) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439491) (lf 126452293746774) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 8191327228716233981974) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822122132367603810436) (lf 119855223881739) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 128654404042796) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 6125057697579801018376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 7969786164642314584102) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 954846692342661144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 126452293746740) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913148743045081579550) (lf 8559964867118130970636) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 1071978769453793374) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 8560262138778398425162) (lf 548869)) (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 128655075131446) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 7305703363693911605260) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235063971) (lf 1053928082228723740) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 116561923440716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 8560289130689348747284) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 139273) (lf 125351036878859) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 8053981224) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 15704457322) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 792721499911225376) (lf 2023651) (lf 2023651))) (node (node (lf 711652314142883974) (lf 125353654616164) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 12482723892) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603545) (lf 8560081958509419560968) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 999900283755282474) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 2214846491) (lf 1053928081825628188) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 981886979388653626) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132642) (lf 8191327223218675843084) (lf 15571132642) (lf 15571132642))) (node (node (lf 81000833945388945089052676) (lf 9060024331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 128649974415400) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 1053954471447314508) (lf 4899512329) (lf 4899512329)) (node (lf 61030076604459) (lf 7305658333195195957270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 100064887242806) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1071944679626932256) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 900803493189976088) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 112157702848564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564262040) (lf 8191246156226359771144) (lf 14564262040) (lf 14564262040)) (node (lf 3326241) (lf 7453376415266868084784) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 918844282663174216) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 8781370836397368541204) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980976582794) (lf 109955994943499) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1035944470984310868) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7305766419586253045782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 13691314252) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 900814491930394668) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 675614715459846152) (lf 5839151123) (lf 5839151123)) (node (lf 3252619) (lf 7969786163542802956324) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349897) (lf 83571339853848) (lf 101715631349897) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 119855223881780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 666609715228344332) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178801) (lf 127555697705028) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 88521223381137) (lf 10469687324) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681115941660810297348) (lf 13422690376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 855785094202769428) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 918828891312324652) (lf 1433739) (lf 1433739)) (node (lf 57727649128457) (lf 8456421416) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043708269824413548682) (lf 128657491050586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1076488969238724782) (lf 8781650060673777647638) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848893111279748) (lf 15435874311) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1450033) (lf 1026915280557473836) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 7969732104954111623176) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260685) (lf 891813892429758502) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 8053981236) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177917086) (lf 6493974566855176880140) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277119) (lf 7453376422963449479230) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 2214830101) (lf 8486276978811053899804) (lf 2214830101) (lf 2214830101)) (node (lf 69823216672799) (lf 1026920778115612726) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 891813890684928012) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 837764092583575592) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 981896874993303628) (lf 4899528773) (lf 4899528773)) (node (lf 62129453998121) (lf 8559982887014198624278) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731940489) (lf 8456142859) (lf 9731940489) (lf 9731940489)) (node (lf 129205167055019) (lf 837764092583641132) (lf 129205167055019) (lf 129205167055019)) (node (lf 909391) (lf 1032312) (lf 909391) (lf 909391)) (node (lf 1859763) (lf 855785095008075808) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 126453166309478) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 102262634922036) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 972878683709308936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 8781623050071129653290) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 12819243169) (lf 125356808634426) (lf 12819243169) (lf 12819243169)) (node (lf 15571132580) (lf 6493929535256949604372) (lf 15571132580) (lf 15571132580))) (node (node (lf 86321394720901) (lf 10201653272) (lf 86321394720901) (lf 86321394720901)) (node (lf 125355399856260) (lf 12214255656) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047159881) (lf 119860995244116) (lf 7047159881) (lf 7047159881)) (node (lf 1630363545428901930) (lf 7010555464011580047382) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 7822257251347178405932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583932433) (lf 8190984947447971807240) (lf 7583932433) (lf 7583932433)) (node (lf 1693419988264484952) (lf 8560262115688654241824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307280507029) (lf 83570400231448) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 1053958868151468084) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 8781623031379431981064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7969903263730184568880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 900805694897848348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 8486457146985404858440) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288167) (lf 6494001592850987663380) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 327687) (lf 647185) (lf 647185)) (node (lf 1035927981061849222) (lf 954875276826345512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 14630469718) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 909809593067536406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321931657363) (lf 14228217940) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 1044936279626416164) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 112160387203096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 917556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 1044943977549987910) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 725166411895472272) (lf 119857237147676) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687899719) (lf 1026930673720262728) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 1044936278552674324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 1053936877918584843) (lf 1695879) (lf 1695879)) (node (lf 10920940892388331913224) (lf 15435874344) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8634058124478159274122) (lf 1035947768579670106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211049) (lf 828759098794573850) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447000599) (lf 15704580202) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695639569) (lf 1035922479812231212) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775720983) (lf 747672309497905160) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 1044936279760633894) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 10201579544) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 8486403093894271664182) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 8191075021639542636556) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457347) (lf 8781650082664010203198) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 86322065875085) (lf 774704906270769180) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 100063612108854) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1044936278015803404) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 55528088969251) (lf 94565516541992) (lf 55528088969251) (lf 55528088969251)) (node (lf 5973286983) (lf 8634058123372137234508) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 7305631311597431685142) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456905) (lf 981884780365135879) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 11543150636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 1053968764695822438) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 999900283084193824) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 702645108243398680) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187605) (lf 981894675969933364) (lf 3557187605) (lf 3557187605)) (node (lf 103972048106303450790821912) (lf 855758700554993672) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277083) (lf 972878686393663536) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6375596055) (lf 7379535384781250838556) (lf 6375596055) (lf 6375596055)) (node (lf 1515697) (lf 12483231802) (lf 1515697) (lf 1515697)) (node (lf 57731273252903) (lf 8559964871516177481748) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 900805692213133323) (lf 112711552868493) (lf 112711552868493)) (node (lf 56627600613411) (lf 102260353220648) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125705) (lf 126458065109076) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 8781442895090918227990) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 102263910498362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768634470540) (lf 8486340038001930223660) (lf 96768634470540) (lf 96768634470540)) (node (lf 1513271052682756112) (lf 6124985639985762959368) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 69826438225983) (lf 6494001601647080685604) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 704564) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224209946) (lf 5682263784414951669772) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 8560289146082511536176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 10625473221738958618640) (lf 8633995046589074866204) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412161093) (lf 13422477384) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 8781415872393642328084) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 128652189450280) (lf 647215) (lf 647215)) (node (lf 22542605918217) (lf 112157702848552) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 917590) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324303) (lf 7453376400973216923670) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525703317) (lf 1138774) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 119858310889516) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 720650711733633032) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 8560289139485441769508) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576584) (lf 8486457120597125791768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 125352379449396) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 6493929530858903093260) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359031) (lf 999917876880851032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3422855203) (lf 10469900316) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821732469624815622) (lf 1035937872975020104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 972858889278619668) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581133446) (lf 102258474123275) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32438747488291) (lf 1032232) (lf 32438747488291) (lf 32438747488291)) (node (lf 42336231399437) (lf 15301738596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138928) (lf 1044936278955327514) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84022336846697872777953286) (lf 983047) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795094032) (lf 954863182198259764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65427317907527) (lf 8560036922513145774088) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 8191327237512327004198) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 1026906483658653724) (lf 120409073868947) (lf 120409073868947)) (node (lf 483381) (lf 112162400469046) (lf 483381) (lf 483381)) (node (lf 6778806339) (lf 828753600296828940) (lf 6778806339) (lf 6778806339)) (node (lf 3260741) (lf 1071965570347876420) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 8191327255104513048646) (lf 90117)) (node (lf 8043618172539877081226) (lf 774704901304713244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 368669) (lf 119858981978166) (lf 368669) (lf 368669)) (node (lf 7181459523) (lf 828759097855049740) (lf 7181459523) (lf 7181459523))) (node (node (lf 84122371432581) (lf 3473779) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532131) (lf 8634112140179386712092) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 109959216758856) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 8191327227616722354196) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 139277) (lf 1105972) (lf 139277) (lf 139277)) (node (lf 102816082665643) (lf 126451891093544) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758972044) (lf 15436021862) (lf 13758972044) (lf 13758972044)) (node (lf 811059) (lf 6494019613846566944800) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 1032203) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 100064014286900) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 792708305771692040) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 7010555475006696325162) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 86321998758028) (lf 981870486713958428) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819292319) (lf 112162668904506) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 1071933684510654476) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 426024) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 13691191372) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638233288) (lf 8560027923010472411158) (lf 15638233288) (lf 15638233288))) (node (node (lf 1812111379) (lf 1053942377691824182) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 94566456131628) (lf 3288703019) (lf 3288703019)) (node (lf 16040714443) (lf 8456700016) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 891800691847757856) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945329673) (lf 702645112806801432) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 109959619084340) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311240331416) (lf 999873890375729160) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244321) (lf 7969849220534656024624) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 14966595743) (lf 837755300651417628) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8412634141893413404744) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 720657308803399700) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 3489988619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88859811084653856798556166) (lf 918844280247222312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839325832) (lf 1026937271326900308) (lf 127556839325832) (lf 127556839325832)) (node (lf 129207784521898) (lf 1044936278686892054) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190542357) (lf 109958679560199) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 900814489246040108) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1053925882802372632) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 1035947767908483124) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 6493920523659648335884) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 111063023042628) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 88521357631641) (lf 954848890426392604) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042021381) (lf 125357748158536) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394310) (lf 7969786154746709934100) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 94561490010119) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 119852807929896) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461699) (lf 8053981270) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 8560262110191096102934) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848893111279762) (lf 15301640199) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226791) (lf 11543642156) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 6493992579054663139336) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 8560081975002093977638) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 10201251864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 128650377510964) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 8781325796003048243212) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162431) (lf 1071984267011932264) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 8560289168072744091736) (lf 155655)) (node (lf 2214830107) (lf 774704903586414620) (lf 2214830107) (lf 2214830107)) (node (lf 69823216705583) (lf 12214730806) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 7969786150348663422988) (lf 15369789635) (lf 15369789635))) (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11476983971) (lf 1053928083168247836) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 8486457149184428113996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731139051561) (lf 8781650059574266019860) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288604689) (lf 126453166161972) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 8456634408) (lf 129205167038635) (lf 129205167038635)) (node (lf 647243) (lf 15704506474) (lf 647243) (lf 647243)) (node (lf 2023635) (lf 7305703374689027883040) (lf 2023635) (lf 2023635))) (node (node (lf 819738705199775878) (lf 125352782102539) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 1035930175722176564) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 855785093397463048) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 1044936280029069354) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 2214846487) (lf 85769423585308) (lf 2214846487) (lf 2214846487)) (node (lf 12819308721) (lf 12482953274) (lf 12819308721) (lf 12819308721)) (node (lf 127558718603428) (lf 8560262104693537964044) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 81000834017446539126980612) (lf 100064618266635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569074278532) (lf 7516618792) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745221) (lf 112158642733132) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 6494019608349008805910) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013707411) (lf 100064014286859) (lf 12013707411) (lf 12013707411)) (node (lf 11068262641749675245580) (lf 819749698637578284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583948877) (lf 828739306377019400) (lf 7583948877) (lf 7583948877)) (node (lf 7986667575) (lf 8191246169420499304480) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929301) (lf 83568655400984) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 112158239719476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311240331416) (lf 8560181037701221892104) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195173) (lf 7969885249331675054128) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 97322144410151951708749891) (lf 918844283602698312) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 6125057704176870785044) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046286980775231620) (lf 109960491499560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 109958679560232) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 1053958868554301524) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 8191210135125922136086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801122309) (lf 14227767303) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 112161729380396) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 8191147092427720228900) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 100065759117336) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 7305577262904345001996) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211569) (lf 130854232637508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 10805813401) (lf 1053928081825906716) (lf 10805813401) (lf 10805813401)) (node (lf 97926681115943860034904068) (lf 13422755912) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266164902) (lf 101165002424340) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 11543085063) (lf 1695883) (lf 1695883)) (node (lf 10920940892388331929636) (lf 14630469672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8634004080183119200394) (lf 14630649946) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344681134) (lf 720660607338283034) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 1026915281094344748) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295908500) (lf 8560027915313891016712) (lf 14295908500) (lf 14295908500)) (node (lf 3293453) (lf 909828290939273254) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 8456634420) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967062686) (lf 828750301761896460) (lf 14967062686) (lf 14967062686)) (node (lf 3309887) (lf 7969885257028256448574) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 1946329101) (lf 8633850931400998748188) (lf 1946329101) (lf 1946329101)) (node (lf 11732412989545260630046) (lf 1035927978309894198) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 909828289194442764) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 954857684640038952) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 13690912844) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 6493974572352735019030) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10805715085) (lf 900819985864507399) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 900814488306352172) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1035953266137808996) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 101165807730720) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 128652189499498) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 102263037575220) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 999900281473581064) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 8781650071668893925418) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 1564849) (lf 126456320278586) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 10200743947) (lf 112709673787525) (lf 112709673787525)) (node (lf 125355869642884) (lf 100063611633704) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286921) (lf 8486484175180238897236) (lf 5973286921) (lf 5973286921)) (node (lf 1630361895557480490) (lf 792716002353086486) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 12482723851) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 837764094462738476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052682756168) (lf 5682263782215928414216) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 206716307161192) (lf 8781623044573571514400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929289) (lf 83570937102360) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 116555749425204) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 8560289124092278980616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 8191327243009885143088) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 900805695837372444) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8634031099575349706824) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 828753600833699860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 1105960) (lf 385035) (lf 385035)) (node (lf 1035927981531652230) (lf 981896874993221672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 15301640278) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574767) (lf 999881586957123606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235091) (lf 116556688949259) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 954857687056285740) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7305604282303086018568) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 8560145024297365651492) (lf 3547567) (lf 3547567))) (node (node (lf 7969714099905612644488) (lf 918817894384107544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 983092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 8559955859918876213260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 1071965575314260038) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666164741) (lf 3309935) (lf 22541666164741) (lf 22541666164741)) (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1026930674257133640) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 1071957876316946452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 94566456066059) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 15704342568) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1053962167089184858) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 7305703371390492999706) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836371475) (lf 15704342539) (lf 47830836371475) (lf 47830836371475)) (node (lf 11215841098488869093392) (lf 1035922480751755308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 774704900767809564) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 8633977046484216512566) (lf 104466155389082) (lf 104466155389082)) (node (lf 1859683) (lf 8781370831999322030092) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 972886377069330500) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 837755296490618908) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 100064014762038) (lf 12819325111) (lf 12819325111)) (node (lf 55531981545509) (lf 1071957875780075532) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 55528894275619) (lf 94566053412904) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 125358016593996) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 7969714098252183502870) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 1035922479140732972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 126451891175526) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1044936279357980704) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 85772107743256) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557072917) (lf 13422362676) (lf 3557072917) (lf 3557072917)) (node (lf 12691900403601495359512) (lf 7305766411889671651336) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293467) (lf 999900284157935664) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 6375858207) (lf 7822257242551085383708) (lf 6375858207) (lf 6375858207)) (node (lf 1515681) (lf 12483280954) (lf 1515681) (lf 1515681)) (node (lf 65428391780423) (lf 693635711039127572) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293049477) (lf 918820090991050763) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003282983) (lf 12482723880) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147913) (lf 128657088397396) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207851638955) (lf 101165136642070) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 102263037575179) (lf 1220629) (lf 1220629)) (node (lf 95119165653132) (lf 8633913990591875072044) (lf 95119165653132) (lf 95119165653132)) (node (lf 1513271052682723344) (lf 6493920521460625080328) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 1720444884563640414) (lf 828753601907441700) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307280507017) (lf 774702707247513624) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 126450683002932) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 5903624713299868942348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 8781650074967428808752) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 1297054836638056472) (lf 918820093407363100) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 55530505183301) (lf 109959619199048) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 828759098391920660) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 7516520455) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727112241189) (lf 112158642372648) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 983126) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 8781541974282720559126) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235077) (lf 14630469639) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 981879284820557868) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7305631303900850290696) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 828755801064947750) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161560200) (lf 8634031073187070640152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341803) (lf 125352782102580) (lf 4228341803) (lf 4228341803)) (node (lf 69825364418639) (lf 675616914483101708) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 1044953873154637912) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2886000675) (lf 10469965852) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1035937873511891016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 1071938082557165588) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 102263909990452) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 15301804132) (lf 5167947789) (lf 5167947789)) (node (lf 974947) (lf 8191210137324945391642) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 1106040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914660876304) (lf 12214255668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 8781397851398063046664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 8560262118987189125158) (lf 3178773) (lf 3178773))) (node (node (lf 6862900449933387776138) (lf 1035913683047612444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 483373) (lf 116560447045686) (lf 483373) (lf 483373)) (node (lf 6778806307) (lf 6494019602851450667020) (lf 6778806307) (lf 6778806307)) (node (lf 3293509) (lf 999917870841004100) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8781623065464292442182) (lf 155653)) (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 7010555458514021908492) (lf 7181459491) (lf 7181459491))) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476967587) (lf 1035913683719208988) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 109959619412040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454227497) (lf 8560262109091584475156) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731785) (lf 425995) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 126452293746728) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758972044) (lf 15436071014) (lf 13758972044) (lf 13758972044)) (node (lf 679987) (lf 8781415878990712094752) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 1035953267949748324) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 900822184887795764) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 7305703361494888349704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7305703380186586021930) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 87971467526284) (lf 10469408796) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911309487) (lf 8633995063081749282874) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727093284) (lf 7969885229540465754124) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 88255274378863047984037892) (lf 125351036878888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 13691240524) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 6494001593950499291158) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 100063074762763) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 972865486348386336) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233353) (lf 702645113209454616) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 13690830900) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 1044909887320522760) (lf 14564360344) (lf 14564360344)) (node (lf 3277089) (lf 891809487940780080) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 10671579287) (lf 837755301054070812) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8486421118188385828936) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 7305631310497920057364) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7526974222789667537028) (lf 9328558120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 88859811120685952419553286) (lf 954873077803057192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874296258696) (lf 8634112170965712289876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1071985919098699946) (lf 1071957876451164182) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29138736029701) (lf 109960491827272) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228259887) (lf 8043681230626878980140) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 6493929528659879837704) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 828759099465662500) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 83570400329752) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 119854284357684) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 828743704692031500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 118759604551748) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 10805829789) (lf 954848890963263516) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 126457259802696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 8191147083631627206676) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 94567328546860) (lf 1695889) (lf 1695889)) (node (lf 57727649128485) (lf 704552) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314800843) (lf 125358956118106) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 8781623039076013375510) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954846693886673028) (lf 15301927012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16040452263) (lf 11543707692) (lf 16040452263) (lf 16040452263)) (node (lf 14497259730) (lf 828752500516749320) (lf 14497259730) (lf 14497259730)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 119856968712216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584834533905444192282) (lf 128650914381876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12913288357382309134366) (lf 693631312992616460) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211583) (lf 891817184522174526) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 8781650096957661364312) (lf 548871)) (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 12214796342) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 8781442889593360089100) (lf 15369789603) (lf 15369789603))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12013854883) (lf 85770363600924) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 954875278705459276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642313) (lf 7010456384819777716246) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 270353) (lf 9329049652) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 8456699944) (lf 102816082649251) (lf 102816082649251)) (node (lf 647239) (lf 983152) (lf 647239) (lf 647239)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603))) (node (node (lf 819742003801809030) (lf 1053968765970890854) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550856883) (lf 1053944574500094004) (lf 12550856883) (lf 12550856883)) (node (lf 48934106505241) (lf 101164197117960) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 7453376411968333201450) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 4228128799) (lf 85769960456220) (lf 4228128799) (lf 4228128799)) (node (lf 12819308705) (lf 119859250413626) (lf 12819308705) (lf 12819308705)) (node (lf 127558718603428) (lf 8560289126291302236172) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 81000834017453136398098442) (lf 1105931) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125355869642914) (lf 8053489704) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 14227783764) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 8781415873493153955862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 102260353220619) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583948873) (lf 630578719186059272) (lf 7583948873) (lf 7583948873)) (node (lf 16577781943) (lf 8781541979780278698016) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 10200875032) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 14227767348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 8191327221019652587528) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8191246178216592326704) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8043735289215570313288) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 6493992585651732906004) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 112155286634503) (lf 253969) (lf 253969)) (node (lf 819750800901554310) (lf 109959216431144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174300739) (lf 1053958869493825620) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826572574823) (lf 8781505945485701529622) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 918828890037256236) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7969669054559328321544) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 119309428072601) (lf 102264782405656) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651925142) (lf 15435874356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 7453151215494289850380) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244337) (lf 972886383511928902) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3244399) (lf 1368199) (lf 1368199)) (node (lf 10805813393) (lf 85769423863836) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 13422805064) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 972878684514615316) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 11543830572) (lf 1302663) (lf 1302663)) (node (lf 89464347790445215167578120) (lf 1053962166686400552) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8634058124478226456714) (lf 14630715482) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407076245678) (lf 7305631313796454940698) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 30238650343447) (lf 15435874315) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 1026915281496997932) (lf 62125695688745) (lf 62125695688745)) (node (lf 14497259668) (lf 6494001586253917896712) (lf 14497259668) (lf 14497259668)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 10201464856) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 102266795671606) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 720652910756888588) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 8560262132181328658494) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 88521223397525) (lf 774704905331245084) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070832476190) (lf 1053942376416755766) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442819) (lf 972878683977744396) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 11543085096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1053954470104973388) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 828750302432985110) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456909) (lf 900819985864507403) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 954857684640104492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1035953266674679908) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 891813892027105312) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 13745439023113) (lf 128652189565034) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1044936277747367944) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 6375596059) (lf 819740901605031964) (lf 6375596059) (lf 6375596059)) (node (lf 1564833) (lf 128655343566906) (lf 1564833) (lf 1564833)) (node (lf 61029942616135) (lf 7305586274501646270484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293082253) (lf 10201686040) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 900822184887795752) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 981901274516242516) (lf 7047028745) (lf 7047028745)) (node (lf 131407411962059) (lf 7305703369191469744150) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 12483387450) (lf 12013756563) (lf 12013756563)) (node (lf 792728653582860428) (lf 8043618180232095678508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513252360850833424) (lf 5903624711100845686792) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 206716307161176) (lf 8560289137286418513952) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715631349911) (lf 774702702281457688) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 116556286296116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 8781650052977196253192) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 8560262124484747264048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 18143888220177) (lf 112160655638556) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235375299) (lf 954873079682203720) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 7969741118750436147220) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 125353654517800) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 1026932871938015272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 15435874390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1044917583901917206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670547) (lf 1106006) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 11543429164) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 6493974564656153624584) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3383707) (lf 8560199067492894195748) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 918817894920978456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 1032244) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 999910180299456586) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1026930674659786824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 7969849205141493235732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 100059182432267) (lf 1695903) (lf 1695903)) (node (lf 58826892337187) (lf 917544) (lf 58826892337187) (lf 58826892337187)) (node (lf 5167996997) (lf 119855224062042) (lf 5167996997) (lf 5167996997)) (node (lf 7584210993) (lf 7969786158045244817434) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832446984211) (lf 1106032) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494582086001678942224) (lf 1053936878321745964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 7969741112153366380552) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 891803990382641190) (lf 3260687) (lf 3260687))) (node (node (lf 102815008776339) (lf 85765396955164) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816283967642) (lf 900819988549009462) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913040483) (lf 7969732107153134878732) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 999907975236206660) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 720662262378037388) (lf 900805692213329948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 100064014827574) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 7305766414088694906892) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 29140078370853) (lf 94566456066088) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528713) (lf 126457528238156) (lf 4899528713) (lf 4899528713)) (node (lf 15638249700) (lf 8560009908611962896406) (lf 15638249700) (lf 15638249700))) (node (node (lf 792721505079361672) (lf 12214951990) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8633913991695749628042) (lf 1053936877918650412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 126452293894246) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1071957877122252832) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 8486204919017992585240) (lf 48929945346057) (lf 48929945346057)) (node (lf 1387137825643986964) (lf 1026930672914726964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900403601361141784) (lf 7969849198544423469064) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326235) (lf 1044936280431722544) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (node (lf 1450145) (lf 1026922978078392378) (lf 1450145) (lf 1450145)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 10470088732) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540153895) (lf 1035930175722176552) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906121) (lf 14227996756) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857656139978) (lf 891813891356016662) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 29138736029715) (lf 918844280247222279) (lf 29138736029715) (lf 29138736029715)) (node (lf 96768634421388) (lf 837764096207568940) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513271052548505616) (lf 828743704423596040) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1720444884563640382) (lf 7305658340891777351716) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119309428007063) (lf 837753097467363352) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 7516897332) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 6051198665889813790732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 1044939579503476798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 738671712145571973) (lf 3309929) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1297054836638056464) (lf 116558702215196) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042054213) (lf 119860189937736) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 7010555462912068419604) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 7516520459) (lf 1187979) (lf 1187979)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 1032278) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332299202606) (lf 8560199059796312801302) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670533) (lf 14630838362) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 7969714090555602108424) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 954846691403137048) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 1053968763756265524) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418591) (lf 7305586270103599759372) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424567) (lf 1071975470918910040) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3422871587) (lf 10470015004) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 1035937873914544200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 7969885233938512265236) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 109955995041803) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 125351842578472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 15301853284) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 891797393312874522) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 983051) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 1035927976698888244) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 765686708007419912) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 8781623047872106397734) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 1053928081825529884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483357) (lf 8634031089679745056822) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 1044953867785797700) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8781650087062056714310) (lf 286725)) (node (lf 18143888236565) (lf 7379472334386467536924) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 792710504794947596) (lf 15504023779) (lf 15504023779))) (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838499) (lf 1035913684658733084) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 109959619477576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 8781623037976501747732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 1138740) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 128650377510952) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679500) (lf 15704391786) (lf 1679500) (lf 1679500)) (node (lf 1666396739890462770) (lf 7010555469509138186272) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6715326495144419672198) (lf 1053967664244621323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 954865381221548084) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 7969786148149640167432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 7969786166841337839658) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 1035913683047710748) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 8781541968785162420236) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 83571943604235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 126450682724392) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 1053954470507790412) (lf 7047028805) (lf 7047028805)) (node (lf 61030076801067) (lf 828753600967917590) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10134659219) (lf 100064887177270) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 999887084515262496) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454868) (lf 837753097467265048) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 1035940071326974004) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311240331416) (lf 7969885227341442498568) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293473) (lf 972874282441408560) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 12819095707) (lf 7822320292945868685340) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8633995070778330677320) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 7969714097152671875092) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046280383705464964) (lf 100059182333963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 13422362664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983368) (lf 1035944470044786772) (lf 127557845983368) (lf 127557845983368)) (node (lf 1957999) (lf 855766397136388118) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 13690830855) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 828744803935240200) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007061) (lf 83570937200664) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968320663) (lf 119854821228596) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244874) (lf 7010429357724455305228) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 122058139484228) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 10805829785) (lf 954848891365916700) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 128656283091016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 8781442893991406600212) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 837764098019508268) (lf 1302667) (lf 1302667)) (node (lf 57727112224777) (lf 8053768232) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314768067) (lf 126458467762266) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344877742) (lf 8560289131788860375062) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954848892909928580) (lf 15301640203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040583343) (lf 11543756844) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708308) (lf 7305649318299359805448) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244301) (lf 101166210383910) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 125354526933016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 128651317035060) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967062734) (lf 7305604284502109274124) (lf 14967062734) (lf 14967062734)) (node (lf 3244351) (lf 972881979022803006) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 8781695132953935151192) (lf 155659)) (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 12214845494) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 101164465553420) (lf 15772475619) (lf 15772475619))) (node (node (lf 900803498022609030) (lf 3473785) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15235080355) (lf 94561490010152) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 954875279242330188) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 8191048005539336503318) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 401425) (lf 9329115188) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 819749693805723692) (lf 129204361715875) (lf 129204361715875)) (node (lf 778319) (lf 1032304) (lf 778319) (lf 778319)) (node (lf 1859795) (lf 8781442900588476366880) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 126453166243942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 102262098051124) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 891813890416492552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 8781541985277836836906) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 6375612447) (lf 85770363109404) (lf 6375612447) (lf 6375612447)) (node (lf 1564857) (lf 981886980865081402) (lf 1564857) (lf 1564857)) (node (lf 15369781412) (lf 5903633724897170210836) (lf 15369781412) (lf 15369781412))) (node (node (lf 81000834017453136196747268) (lf 10200743943) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026915284114751620) (lf 8456142888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 116556286312532) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 828759098526138390) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583932489) (lf 7305541231908302716936) (lf 7583932489) (lf 7583932489)) (node (lf 16577773750) (lf 8191327234213792120864) (lf 16577773750) (lf 16577773750))) (node (node (lf 101715094462613) (lf 1026904284635398168) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 1035944469373550644) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 8560262102494514708488) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 8781541988576371720240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 14966841503) (lf 8633977032190565351452) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 116561655005256) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 8560027921910960783380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 112155286634507) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 109959619084328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 116556689178708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 891795194289618966) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 14227767307) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 116559775957036) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8191029983444245594120) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 855785095276511268) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 109961363914776) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 15704342580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 7969660049559096819724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 999907981276201030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3260783) (lf 1630343) (lf 1630343)) (node (lf 10805780625) (lf 85770363387932) (lf 10805780625) (lf 10805780625)) (node (lf 47834058006599) (lf 8486529204579442917448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 999900282278887444) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 11543085067) (lf 1433735) (lf 1433735)) (node (lf 10920940888539839889416) (lf 15301640232) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8634058123378647646346) (lf 14630764634) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 828753601236353050) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47830836387863) (lf 15704342535) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 8634112148975479734316) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 828753600028393480) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 10201530392) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 109963377180726) (lf 104466155454634) (lf 104466155454634)) (node (lf 14966964382) (lf 7305631306099873546252) (lf 14966964382) (lf 14966964382)) (node (lf 3547567) (lf 8781623061066245931070) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 88521223397517) (lf 774704905868115996) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070564040734) (lf 1053942376819408950) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442787) (lf 999900281742016524) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 1026915279751708712) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 119860458373196) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 720658408315027478) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715081) (lf 918834384642424839) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 981879282806980652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 125352379547748) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 972878685319921696) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 6346382606463792283672) (lf 48929945346069) (lf 48929945346069)) (node (lf 837769598262853778) (lf 954873077803057204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691760790363645214744) (lf 1071957875511640072) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244315) (lf 909828291610361904) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 4228112407) (lf 819740902544556060) (lf 4228112407) (lf 4228112407)) (node (lf 12416589985) (lf 12483166266) (lf 12416589985) (lf 12416589985)) (node (lf 61029942616103) (lf 7969669061156398088212) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479126669) (lf 837755296490422283) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239321546787) (lf 918836583665713192) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107668906183) (lf 125358553464916) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962027) (lf 7969786155846221561878) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 1026922976333217803) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470564) (lf 102266124582956) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716463577138528272) (lf 6051198663690790535176) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 206716307046488) (lf 8781650066171335786528) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 119307817394327) (lf 7822194189957278826520) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802102669479) (lf 116556688949300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 5534689831825006821388) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 8781623053369664536624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 10625473221738958618640) (lf 8486421093999130017820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1017928978064261315) (lf 954873080621727816) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143526567) (lf 6494019607249497178132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 126453166161960) (lf 647199) (lf 647199)) (node (lf 26940786663461) (lf 1053954470104891432) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 15704342614) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 1071939182068793366) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321931657349) (lf 704523) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 94566456410156) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 828750301493461000) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761))) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416630936) (lf 125351842578484) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451407) (lf 5903633720499123699724) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 1044946176573243466) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 2885984291) (lf 128653330300956) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8634112164368642523208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 891794094777991188) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 100064886702132) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 983080) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 128658162139236) (lf 5167996941) (lf 5167996941)) (node (lf 7584161841) (lf 999900282681540634) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447049751) (lf 917515) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914795126800) (lf 837769590141796404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470487) (lf 8191102041038283653128) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 999890383050145830) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 10469310492) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 900819989488533558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 8560027917512914272268) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 1044943972181000260) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 87971467575444) (lf 954848888547082268) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 1603338648727339076) (lf 891789696731480076) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 55528357437477) (lf 102258474123304) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 128656551526476) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 8781370837496880168982) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 1026920779927552054) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 94565516607532) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 128650914431082) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 855771894694527008) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 8633778871607937433624) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 1035937872303685684) (lf 1499191) (lf 1499191)) (node (lf 119311307448473) (lf 891787497708224520) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178785) (lf 1071957878195994672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 10805829783) (lf 8633913981795782049820) (lf 10805829783) (lf 10805829783)) (node (lf 104465954111648) (lf 7822338331533634011208) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798918) (lf 6493974571253223391252) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 1053928081825431563) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 1053944574500093992) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557845983430) (lf 14228062292) (lf 127557845983430) (lf 127557845983430)) (node (lf 130857656139946) (lf 972878684648833046) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801122323) (lf 918844284475113544) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 837764096744439852) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 666607516205088776) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 7969741127546529169444) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954912905) (lf 10200973336) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 8456421428) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 6124985642184786214924) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 1071961177267748926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 1297054836638023696) (lf 8486457122796149047324) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042086981) (lf 8634058121173113978952) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 792714902841458708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 9329049640) (lf 1187975) (lf 1187975)) (node (lf 57727649128487) (lf 1026937269984591912) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 125352782102614) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361574202983892762670) (lf 8781559988681230073878) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 702645114753925252) (lf 14630469643) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 8191075019440519381000) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 954846691940007960) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959775259) (lf 126451354222644) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357382577635406) (lf 7453160222693544607756) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522871) (lf 1044957171689521246) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3391859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6644097059) (lf 1026906485001322524) (lf 6644097059) (lf 6644097059)) (node (lf 113812943986883) (lf 1053952271484534856) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 8781541973183208931348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 112155286732811) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267570048622602) (lf 125352379449384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679562) (lf 128658296356966) (lf 1679562) (lf 1679562)) (node (lf 974899) (lf 8560027928508030550048) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 1138808) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 100063074762804) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 7305676339897124077576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 8560289140584953397286) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539944263818) (lf 85769423487004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 434221) (lf 12214517814) (lf 434221) (lf 434221)) (node (lf 6913024067) (lf 7969759128750899150860) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 1071975465952673860) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p39325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c2a8c1c06d06ae03e28c0c4a90a6945fe040917da23a097a8bdc233012a45ea862c3a5218945ee09283a5223145c68b884f0a2f300f405551758a1601842239174a2ef01848bac49d08ed45be8b780daa2e7205429b5171805603e28b7c7730eb601f2873c2830666439a3bcc77901b545b639c8418a2d701840cc817aa2d31aa426a5167873e0b328b2c75b10311d260308748a2c71dbc06d5161a1620b0a8abd15701b521fe44c887f0e0d457e1f18412a2bb066408282dd068643128adc061008612bc03d5159844e4562862c06121f221043db82c1002a001c86250f980c21d7c3c690f8a1df43bc16251598e72105a8abc7750fd321c43f450c781b6431c12f50cb8036036c86587448f8b21043e2515580d609340c45153846602548a947f7910a1fda404c7ed1011454e20981e10fd64546420879a94730fe451c50e9a1d2036a8a7c0590662453614282aa8ee31dc406d50cd87c6036c86681e0a083036c29d90410edd452e01f8061020a081c03d877d0299452688e8256a1b70a0c86d514780b644a28a2c75b0ecd0bee1f182fa90f301b443c51438a8615728a0c09705f544fe89a913d85d644ee3dd888ea2730fe459d47e191321f82886d0f30f452ec640f87ed0ed928fe3e288410ed5276e1fc8a3e9387026c08a833322191d2e3a5881e933f267c4e18bb1028628a24cfc99f0282051c530499f93b605244cf513786ae0b323ddc87b0f7542a606d90a900f543de07080ed21ed426e2a1859321351d463a8882290f30d5c43c51358e321cca899c3330449418644f8833913220ca55fc6c70cc9222e446888a8eef1ddc06d482191322082554cabf07f22aa23dec7bd20c20dca898c247085144be3399036a1cb044c872489b913a226c84b477d8efa225c3ac512d822e06cc043512b8a5217b25b8c11116e144a614182aa940b0fe450250a781c2039c853512780d6092c1d98186a24b22543de512387f22c8a836c05520d9448613d863d058d447e44287b2a23b1e8c3adc8850eb5444603282dd2221446e0cc8256a233018c06d90f102fd445e08780daa22b03d421451138f7e1f2c1ba5111807e01e23b2c8970ec9443e8558374a173188438390b9108d443602c80c2a217225c3df50efa1de1eca87ec06521f943a63b788950ec52dc604d805101851ebe3658b708e9b20243a5c0db0e9a1de23a1c7af0f6e1d0c3a58757100e43a2884c77301b51d2606d876f0ee61d0c3a48757100643a6874807ca20f110c882c0db08ee1dcc881c885100544063db8841100d43fe29085f0a1fb09ec16150fb888e15ec23e50f980f200140bc47cb912e1f2a87bc053010d43d687880daa1db43b406d50f3910a1e22878c78921df22143b950ed8eea416c0bc50eb86ee1f3e3a587cea1d3002423b50e780b20aaa872c09b0436429a3c2c8950f09438e0c88086a1c3018c02081050332437e03c90dd81b642a68548756a1b70d8c03683b105991e664388798a1b31ffc3cf50c1a1821eba86bc23102f1435634c82b0a1a722543d750d180d2021a3cac8970f291ffe44a87fea19f205429a50cd8f2a432e44b8770a1931d0c3cf8258a18f42a43cf41ff813a07fa3c5c78b10e21ed2862c17900f2430e3c290c1912a1d5a85fc257029a42f63d090bb912e1df285cc89d10f90ace04f82b2a0a3028482850b78e961eda85ac89f10c7226443150b3821a095a858c7b701b61d2c3bb42b386be0c62156c2ad00460aca101c09d040542be13d82c0840704bc10150ad86e642ae06d87c9215322543b750a780ae030a852c0e101c610a2851c06d06c621e614182cc811b01a4046474f8e9e21e2850c7190e7a409e8138730a13f009401b82aaa057027410147df8e3240aa3a9c7530fbd4276146828f0e29426e2af88230e6a1d463a888908eab1d5444d5099816e141a84bc7190e7d425644487d391321f4a3aac755110e1cd2849c7190e6942461448038a11f0164157508d8e4a1cfa3ecc89d0fb1422e0ac8566a113150c2af4d4d82e20eaa440c8810e0d1e463a887908b1b01dc2c68d4c906320c444e8886a10f1c1c41a888d1101209644e8824a10b0fc41f98393062d420e13680b7044142060b8857ea0ff0d7c18a507d86ba0c5a83dc46500361fcc44a8740a0f3137c27f50778b0a41d62a0855ca0e70a1c14283f4a0e30fc41fa809f050a0d7c18b506f80d20464043506d80d212f4046503d889a40f2835c0a10a3e11342785069824e057a833c15f00660ac2832c37520c71ebc830c8950f911f8e44a87e2a0bf039407a8270890b01bc242505d900a416e438878aa0b3121c82bc6450c9e1c5282ac0eb01e200e2144c28705121c52829c06f0a3e1212828c52109e1413e29480f8a09b090c2f4504b822e08fc0d98270a093045c03481c9010d20ee44a883aa08f01a408c808aa08b14d4821c7ff2083225440a503f86b61bb281ec0a10a3e13a22f5c24304e1179e2f580f50bcd40ee1458314a073132c35850378e66188481ac8891093226442450338e261c2c1228247079940c626585baa05f197c80c502d8e3219a4336866f0d8e40ae39990298e7a409e4439025913a226a811c71d0b1e1cd2810c13703f9407e65e858719b1407638f8734a03715342a78038a0330a2c1ae82d4a02f15142da501597fe162c5f75013857a0baa808c52f1945) (ReplayFast.packedGroup 6 0x1234913c6550cb61c52912c451089e1c52866c09706964332860d0c10585488e25c8088a4431494246521f8412095a90ec50f1089486e035824b01f1486601e84a909f601ec8a280a8a42f207c29d5215849a061a909c1b9224e484601090d0a41f1824314520d8372445a905c35b0701482625e81d4a35301ac8d45207869a4422902c3e306961e4c8929205002a0c02902c3e304660782901c38d07e9480620f80f8a09f093c82751ff8dda1bac8fec60f0d8547ee2218474a3f3049c0c751f7831200d424251f584b202a48f9c7650f4147c6161801908ed47be29491d4a3db0f141de87148e0f0d0c31b86f30db5112e2258706a09f0d9c82751eb8a4a122a8f4c6090d85479e3bf8766a3cb459429a51e38a4a12128f0c79303c5477e27d80a8a3bb192c24651db8b9a17c28ecc8450ef21d5c40491d8864744443ab912506460bf28ecc07d001211d2886c57104b244340bd5065868618dc379906505851a5e16187b10f721fc4404885d08d211e42c38696a3af15ec0bf5173908a45ca8eac3670dd9474e2ad814ea3a341cc15551cf8c6612328e6c3d903c1472e3ad807ca393015486851c78c7247162218476a387049c0c351c186ce149c07c51138682444c17e51bfa3161e2c86b51bd8ed246be3d28256a343029c51f82fc8f7b025c19082770f79467e11a8844a32f01e486190d6a31b045c0df918180a643428bfc4bb0ee945ee2a1917988b215728bbc4b7091545ae0cc90d687a30fe40a643c987921c341e85101a20211da8b4c7c30fd2104a3b9c06d0ee5458e030917e8f7b0d043de51618126467a8aec06522c143be03290eea0b301bc82c514b8a26465a3a1c0670e85438611590e085f7025c17d51218212460287dc50f0a75419e1a28378913b02648b448998132463244bc34f22f522560339120911b145487d48858246452a441c05b20cd220611591ae90fb01bc8d0487b845645aa43ac22b22b921ce286917690e3024c8bc486b80b60aaa03ec06100f901e6030807880ff018403f407b80c201ea040c0610101078604a81e08583019416040ab812602aa057c093015d0bf604b82fc83c702540f141e7812a079a23cc06708f111de0338476814f024c05344d18132134223ac06708e911f6033847c88f7019c23d41e5812a0792163c065058d0b0e03282c2858b0194162417f80c605fa0bdc06302f505f6031817c82f3018c0bc44cf8132133a269c09909a502a604980a8815b024c0564301812e0c0226ac09909a90bfe04b82fe810f01ac0434867911a220242bc88d10ad1f7644687dc9097223442548139132204a3e3c8990f8d006e442801a90b7221442d482d910a20b23d6c8850f591dfe442877e908b22548b14741912a1d02405c89510d51fbe44a880a8faf1fbc3eb4839908a20e2413c845104d208e4228822889721ec225486190f6219a42cc87b10b1213643d884c8e8f22743a3485f913a2182429c89d10a51fb63f6887490bb1fb442f48438fda210a40fc7ed103d1ff63f687fc90832104439483f90822172417c871107d1fd6438882e8f4b21c43d24745912e1d123f8c8970fe91eae44b87aa8e0f220c383474790fa1c1a225c7f10895006e3a3801a8e8b1d1400d47418e82006a8ddc3e304660d2c209518b80ca462a86bc12500c6435a8d8c229236146e6088805121a144de0369136a25b01a4896507d813e41f283fc09f20fd13a605084e88197026c06540c78136031a817c06d205d0b3603682cc89d7028427544ef814213ba16ac06d05a90b4603682d0859f01b416742d380da0b4a18ec09f06390c5604f8314862f027c18b4319813e0c6281dc09f20750c6e04f831a890f01bc243418780d6061a0c6c06b0319063e035818e811301a4044408f80d2023a062c09b0189030e04d80c28193026c064418b80d6062a0c4c06b0311022e034808aa043027481041fd813a07f20fdc09d03f5080604e8200891301bc244448b80de122a829c44d20a5411e02a9046a03301b480c47bd8f7a0bf28dbc06b00a244b28dac1a504b146ce035823f036a061a8d8c0950246081c0f0517f896645fa8afc615007144460839110a2af01ac11f81b3030d1f2e1a2810b06e51e26035823f03661e223dfc7cb0f7d438e028811100d2438a8a8c79f04bd174e2ea85d322ae1062246c06f09191f9e87987e6a15f43e43f5c8410fd51ece1a780650466457c3d990ae8f6f45443db47b38f6622143f348118fda204288bc05520dd021e0298086a1931d8c3c9c8950f251dbe0858099222e43243b751af8242064c0bc4211842209628d6c2a1206d46ae25c8662a35308fc07c51a785060aba8d2c3610ddd1dd603480550115036e3ba80daa22f142c88b51a380aa41228d0c4bb011532462bd8c90a33f43a405547898f12061a8b3c1b300d606243c4c0212259021e0d680868f0321c43c0477380c2036c0308773110a1e248b38178a33b1bd429b519b812e44628ccc7ff0ead465e03080990e9a45d28cac7951001464e835866ca32321fc42a518fa21a097a8c6c44722d143be87780daa3170d2485751899002203644b880ca30f027c1aa80f889db0284276518580c2036c3b788950eae01f40039160a1e3036c878817a9007036c3b78773112a22143ab880300f6002423a4b0b878210a2278c0a109e12c1e5808b070daa)) (q (ReplayFast.packedGroup 6 0x404e0358189005a03e24cac06d059e00bc07c49939112212430f49918e361cc24c6c05301192616381839c925317dc30f47d58d021f5442686210df61c0c399909507391f563ea888f073a1bfc399492784824b22491c7190e612486110821f00ae031a48fc4df0a09243630393429217182418286be91ef1b242fe86ac91c3030419c48d98142027c8fe48d786d21be243bcd6f1ece125c7b4484b921a03a401782cd126a239499980eb0142026c04f884b0d3a47a4374833906760da414b8877124e237c4c78993057a23167ad8f6b0d523dca43bc0e9005e0b3443b8991125223844ca82bd0d923dca43bc9210e66223c3dd83f911ee242c80988c490972434074802f059a4ccc425892711be4d244c7484b921a239499980a10136027c9a5887711ae47a436188d506720cec36085f306d20a5c36386f91096188246bc8d701d603a446c86e90d923f8a43bc921121a239499980eb01d2028404f88771f163f5c39988891092247c374898d0d523f8a48fc0a10136027c8f486c3130a0cec2f982970c4121de48680e9005e0b34472933301d64d2448f88770dd1247e074802f059a4d244918fe290ef248c050809b013e47a448f833906760da414b86f9253e212e42588769247028404f86c70d921b04491534b921a03a401782cd2666264449488e126930af47b8490f8d1e19e446b490d926a243449a890f0d1e0fe446250c182760e7247dc5f3206d239e860807c91cb239447d88e6a68f3e2c70c83251f394d16412857ea6871a643145341853e189299fc0a1013a172a99ec4f709ea376a472c3fb11c94cee04d802d003e02740b28222a6731b1c39e5333a66624d499c88e587f2239299cc439266d24361fc890ca66f026c04f8338a66b026c04e8222a6670fec47dc3ff11f54cc620487de92431c7c38d8920a65f17dc310532d8d1e1cca995c4cb0d594ca634286209a9b028404e93268e571cac6a649398a8216242af490f921e24e2993c54b0b994c9604d809f06754c8e3218714a4b3144c92c53218d121a0446f531d8e3e4c7298fc75307554c761d588938e6a1d4e3a98892a63700f403d914510e1243e1fc890ea633026c04e8220a62f1d442af531581360274135821ca627219c450531181d203741c0530f8e9a11d2986c35d05160b3a985d15b2613430c0bc4adf86ae4c0a568cadf15a2116c562429385220a4c38a530787261c5414983f4a60b025c1a08776a6070a0c16753018c7a11ea97fc12521e14bf604c851510894bee1748f70a5f3015c97bc115065e031a97ac24707d607ea979c7210e794bc608d824101f14bbe08d92ed848603e2975c4a91f894ba6293848aa5cf0d5419692e5850a0c528e4c11723914b8e70c80451ce14b8602a8088a5bf1a1c3408c788cfb19e433e867318e1226e44d8886a5bb17dc81b52db8d02189496cd0350e65188e2fb8622a5af13dc27a8dc8a5ab49a435752d38df21d3c447523fa47e11d2968cdcf033a36da830d0610b6d4956286849d24aa11ea889c6a922254b3e2d884cea59b016c0b252cb8cbe0b528e9c04d23a54b2604f835f01f14b1e1b182cc8efb12b42ad877d00f54b1609081251b711df63be814ea5871d143ac50f180c643c2960c1170396022295fc611257b1cb438a52bb81ca038c37552b986fe02e419c47bf86820dcc3df9140a56f0d0413b832105f94ad628d863508ed4ace07b80e5059e008c04552b18dea0de2957c245025e063a949c51f252543d611590f502f94ab61f5907ea5570d5c1c052a98d5e101417983eea54f20e4452883710c21b2c35686fb0e751b6620d838d07dd175e2eb86d90e754a960608224954b4a945528aad0d0a2f62552c68f0d022a92952cbe915561a245eb52a397260ffc5a052a197120ffc59b529f8bea188294ec853108d4a6e4248620a17317d485c4169825207ea0b1c1690042058a94cc6cb0e794a5e2a58564a52b14a43765293889a121a948c54b0acd4a3e41088490c3e1c042ae528d8a8220842ae528b8a9615aa944c7190c12137c2e386bd0d8e174439d528786160fd2358c6cb0d614a1630486bca507137c2e3528183e6172293fc8910e6949f63f88816a4f7222439a527982ba15aa93bc60d0c1600e293ac54b0b8d49ce04c80970d6149c618586bea4df0c2c1f7526d850a0c5a935c099012e4992934c88b10c9499e4458734a4cb17dc3595263871610241f252618a8616ea898c35f07d644c292fc065100e440c85b910900220b0a92ec0990a2e21128c8c09b022603e277dc02105553b2e84180f901360882747d1910c8110661f184189d1b3a341188eca9d1b3a3c74682391df53a3e11b823304763a3a765c23504663b2a92dc7651001496622384a324af11dc92ad19900f938161a383531c09494e031857b111a41740bf5251808a018c07f924d1102493e3c28762a49b083c053524b868a104a257c043020e0ba4257807ca493183c35e5247868a49163bb87eb0825490e08084f9009202aa920c043092e11dc91fd19900f548f602880c4a47704bc8ab5239848a04bc0fd52378b82408291ac6f10c6a1b6a8ded1bd014d48ce11b83a502f10c8e1a4827b064546861a4827b234148c6081804909f602aa917c1fb03fe04dc2e3522d80aa12f40455113864209dc889522b8ae205fa8afc61722bd48a601a812b025a) (q (ReplayFast.packedGroup 6 0x4ec03581d31161229e697832304fe048469f850d00da01a46ba805f086e10b46c38d9d0686043c1d2823721da229c1ea88aa9a7f01a413f81931aba10ec697c0690896353c19149499fc23f543548f888a8f08e4266c57b02f5112e24e83239a5e0c8c037939a864710ec19143a7895212d47fb43239a5e0c8c03784a912910c8e13f8d2f00de01b40358105033e0c8c6a983a704563aa475a91110eba1e9413043a79a5e09fc0cf810500de01b425482590f461d6c1d391111ee90e9e0378fa4864709fc10782051a5e067c082806f01be01b4035801d0952356c1918ebd1d523774061831f08723ad46b3911105ba0e8e3af87cf06e50c8e69784a900de01b47ba822b04fe048410280271a5e12a46ad820f033e041401f806f00be34fc70884391c12359c88882dd10ea43143ab8759074e0e8c70e878525ea21ec6fe809706464f5c4228547099a180c2254d3f9a5e09fc69f8d538872354a69fcd731ace03b401381fd03f60f64254806f0b863fd428788ad1a7d35ce6b380ed004e08ac0fd83d9033e04140378d731a7e14b44ba4d73812e02647c68fa907d60b748628fe89acf01bc0138343069e0d247d092f51f0934fe06f801d01860c7c1158121033e041401f806f00be21143b890ed0eae442c03c91111a7e0adc9ec91411f09356e103806f1df9209e38e857d104e49fa6a9cd2f04fe067c09d806b00d207444584d3fa77601bc79e82d91e8d34be034806f00d6352c13f8d8f1a7e10ec6ad822b0242064c0bd90f30f46043412c8205041e34bc086806900de01ac6a5822b0242064c0bd878d0f9e416c0368d7301be017c00e80c3063e354c6bf8d67065e14b46c288ad0686036a6a9c10d00d201bc0358d4b045604840c9817b21e61e8c3c3910b00da35cc0768027069209ec8a083d904b207ec1038d529acf037c00e80c3063e01b403780691ae64f641978d671b0a0b5c1a1810b06e94f5610793d4a7b3037c00e833101854f5e04b827b0e894f5607f80a8a7a70114106814ea793053c3bf8796a193013486451f5841e47d28f3c04501fe479a9e3c6291b4f1c3c2b54d3f80d201bc13f8d3f1b4e4f1c09d848f0b4215ac2a5895d0baa26029e3c06f00d203c407685ef1b5134fe2c5897a84ff4f24037806904fe353c6c7427f9a7e4f1c13f53d181e203bc3764d5980de01a46ac84911ab54f3e0378069279e367c2538daaa79f126c9d94d2d892234b26c1c4911b0535260358069092235229e4c4a927914f361d28874a7970ca405553c9893a09fc0378fc11cee4f1e0e393c5891e16a29e1c6070c514f0644787368e971d2c29c53bf8f4a097a69ac4990966363a45ec71d0e6909fe13f80691a6a4efc45e93bf0ade25529dfc06f00d201ac6d38d4b0ae2255269ac49d096601bc69a53bd84f6457287ec34921f94eee1b482dd1e794ee644d9134a76f447c16153b585ae4dea9d8c19b0456097a9bac1f326e9252624e8f2284ff09fc24e80691292353e2488d8c929334fc13f8d4f2762123c0e38948a76312744bd806927624ece2488da49a9f09fc24e80f101da25542f78d4e917b12446d0427f92f634fc037806904fe25342c888bd1fe7369c69ac4a91fe522f6247806f00d216ac0e3939e84ff34d469f88bd04fd34d669f8d3500de01a44bd848f1b1e071c9d88dab129325d42978949004e007401493ab055635440af53b18d1a25d269ac0f101da01bc9d890031a6a15929d8c97b1a7e165445888bd82b222f4200890284ff22c403b88d284fb09fc13e8746a75f1d1c44353ad900a440c82d9109001e05ea6c4c6070c5535e66c48d78a7571a8c35093a98c0e18ba2f6c5c30bd919ae1a790c48ccf19ac3848666a74f3aec0cc8f12a3cf083c8f34de79bce3bb41068dee9bcf083c1038de6a74b1e140bc53a38e321cea9d0c4df0d794bfe1d2834f21e9354606085069a6b152c2f44d33888e133a694c23125fd0f461e891b09a4f349c69a8d25041234ca693cd271a5208346a84d27841e081c69351e78152479c0a7539fa736363a92bc019000e495a9cec04300f6119c3f887589a8317d430f4d3f80de34fc24e84a91ced34fe03780691a82124469f539b893a12a47e052418886490279ec06f00da01a46b98f3d05c63d7a9ccc2d705b2361a9cbc0f101da17ba9cac7f108c9353e037806b00d236b46a785731b514e4e6c8819b1a8d39067208199033e38ca720ce41032a3a523c5c2c70f1605fa9c8c1991e314e3e6c98ec1032a39ba6c4c2d71b114e360f9821ea7170fe4481538985ba0b647a2538780de01b43038668a70b12f40475383a1a24e0601182cca6ff1d74402849d08ea002403d537d8d721aec331524b845a492a9bdc34322b91d0e3a182c2a6f31c3c3898294a6ef0c749bac38d07e14d7612281bb031143260818235041a16c48ef90c926b94dce221849308e94dc613a936f86a20b0a9b6c56502c94dae29a91cba39620629b4c051022202229b3c025005600c401b901b0ad14d963fb880ea6c7149c24353618ca64c0a585c36316154d7e07280e30ddd4d76091820d03c54d6e2e0902aa6b316c40f3516d84760d4c8b6535780c608e43bb535588aa1c529a9c1ab03114d462e1903ca69f0d24163534d8266063a9a5c23702fd4d26088808aa3fb088411281292055425629186b508aa13aa41bc861106d) (ReplayFast.packedGroup 6 0x525e1c694958e5a0f3aa49c5c50e29524675493de942f0ffc50b535588a64d52a47c58719a552362fe86d50d59522e1ff8a08a913148c07c5487871a106c1f84b1d88062c72a42c0590189520e1b48336a9030da419c547f8e1218a2a3ec2a1253d51ee22f9074a8f30e3495f5477889a147c27554758e260fc2a39c58714d151c62a18322a8df161c66b546d87de091c0fe544f817e0ce245bc40107f222da9fdc453026e41542784a39a7f6100451c4be781422f9680d856497c750c48504bdd97c62f945f3944f17b951ae2ea85b4a8d3318c2ca89e6906320c42dd53aba75618c2a33c26b254926464c88be0a8cb00cc8155463870a0e72a2dc02b28b5426e0a3909aa8c30774930545f84c603e2a2ec1eb0441516e07884f0909f115427843238bfa1c6c19148239046213aa2bc52306c2515aa2cc8370b75515e18e803709e14ed638d93b511ed515633c9441282f505c45054538b22319aa28c59118d1513e3668679214151361e6944b848a04bc0fe47058e0a157aa24c6810df1511e29186eaa88b222439b5443880a07741f8486783ba1014433838307e1510639086cd0e7550fe2008a52a87b17dc994543ba7e61be416b8640a86f50dc6655439884e0f32a1bc6cd198950d636586d51a01163666e8af918da303c4f881710b1950ce36586d5198d26960a48147134950c636586d517bd50be2ea8cd4a85b17549dc542b821e45caa14c5f7235b1a248d65427a5d63642a12c0250561508e15087d4a3f347e40ec5421986e4fcc619541f86fe0cf2664c6c91991507644d8734971b0a1431749db93b62e32a0dc6cb2141506643088a30e7939ce154862e9cd339a473987391cdd505e4459134a82b1b349795413847a03e2a08c40114b943d603190f4a4d349a44c8540f8e3240daa06c8890e61502e93486b0a8130a2c1ae831ca80f2e3c1fe8a2aa807500ca02c40107f228f2a01cb8928030ff45124a3b87f2100451d49db8802276a9ffc3610dd54ff638c871f17052e365c683fd14514fee50e83fd17094dae084936aa7f309340c7510d845e4432866c2332199458e08491628e9b14643a649938ce6264a455c0ff11554dfe084937ea563043c95851b5820a46d292ac10924a9494e11c925288330d2c20c52358a3648d2914c5272451419616f9064a29704248a545818e3a16029e9c12327a54f2e02393caa7af01949eb538386ae4e0a9acc23526b148ae11c922aa603146c98052df8ce64b7a8efc10323bd4bc61ac92f0a7ef090c2f7524d808a493290cc10324310bee1a582faa1f7043487d50678216419a44ec517113922662898898912b0d3444a488d80ce2232442c19f11094f3e14693ce9e8f142c7a34e1d839638729fac2491b0d11be124846ea7ab01149ea5353847e4d4a585c24b16154d76097935ca557046495553f38ce24a7a965c3652595484e08c92129103018c44053f1823221f2438c0fd10e1409e12490269ae7191c6b9534980a24d2291bc249246d40ee1ae903aa7df18f43a153ed83e6172a9f5c1f327d3172438983f4a7cf14a449cc36101f122fe20088be8ea324e43a89022a7cb19e439953e383e63f529f0c28305994f7e1c683ca9273051c49c532985424ca29eec677053e4a7a9edc35705a54f6601980210561200e4018003002648fa9e7c3af05a14f1614182d0a77713a48f453b5a4d21cd29d7c1070e854e16861807aa2530154894536f888611e28fcc18d23f2076a9b1c3210f95495e29183610dd31ae43744743a4ae1d0a9a7c27b269d4d6e02d8166a4ff3f5c7f186a91f15188e22f86228b03161c2a08580a47b10042018b209c8339046c851f58e4e1c743918d1ca37b39046a38e410336355a348c6830d21444624e83a6a0fb1b343658c7698f71cb4303866298e71a44639868f15911a46348868d15fd2b0e22f845d158531be33886830d0231ea33ecc730cfa31ba813c13726b53fde13a834f05813fa6088923c9fab152c2e44fa9849205a27c6c1030a2245827c4c61300713dd638c90270e753d1e22284f5099d3cf61fa84289dfb192c9b14ea9851641f270ec117270937f602784a70c3a119a6c3c5210bd9360e09791269aff185426e86bc8dcf028403583c7077e427438a845500711b9637280f70dcd35f618583368fbb1b3439e88a10fba215c1d487030c8135ce384870f213a35c61ab82ce9acf0d1408786f72081162625284fb020614342218589208a4dca2c4c4a509f60124081858908ca49f429a4d5d8b12163c65f474d812a019c2b782350e9a4dca6acc4430a1a13ec024923122c21d9c0b7910308e9354e08c93849a93023c04680e51a5f009424249938e3617d44c987329a5b25342c3895486474ebc399427f8c7a4dba0e9c1d304fe0c8a3d6c7670f5a0a9213fc49d1a91074e13f93c503a51d563aa873a915701148fa48a784ea4ed2237c5c303f9112e155862e84ff0c8c22588a700d222ac6c1834303a634bc0e68d5902164f3c115819104fe0484247805f1aa634b4248825f08de025c6be914f2755356e8a087c52609354e191844b114e01a44558d830686074c69781cd1ab2042c115819104fe048402f8093041e095c237c7a30f3e43cc422846f02f534fe10788b181fe46f2455c4391a5d229e0368069092235c20e9c44b0646074c2b9895483a734fc453806904fe)))) (q (q (ReplayFast.packedGroup 6 0xffc5e7554381b620bc2f0554196aa0ffc5dc54b3a9662f02a67c3ff17a950d605e8224a2e302848b845d7a86a175c6874b6d96da0ffc5ed54a1a9420ffca6754a1a9422c8aa0cd4192a7f17dc35747af8daa1ebaa9ec117044954ee2fe87290d9254e615e8640aa6f06bc0da821eaa6b148c9aa84f0aa67498441b86acaa6300dc2aa532783e64c9aa97d2250919208e22f914310461892a96c21f0442015c0b2552b81ca17ba814d0290e6954a6099818aaa4f0dbc37c55258d9653d2a30c4c928c1540e754949987620fba2ebc6c91a090c36a818bd30bae540c5d6830d24cf161c5dc430d861a07cc93388a11116540ca43901d16f5499e186950317a22f3ca4c926717a9540ea818868aa471b2c392873aaa070c34a4c85d107fe2d9c5b08b630e325404450888b2a05548614b951f8d3218b2983c52109d541de22c9076a4cf1744a80430d861a4c1c9338868aa3b0d941665267a4ce52caa78c2852a15499e186926729e154563a087f308cd540e9968a94a4cf150ca5d83ff16962d9c38c9503106a499c2c38b54aa07132c2da94ff8baa2d52a7cc543206153c62eb94f0a57b181c95e54ef994a116463652d5a5aa1ccaa2dc7250e792bc6578867915e946f61b794f4a10b0e4c1f747dd8e4a1f72720c3850e3e0ea2609cbfb0b222fba186c30d03e65264609895d92ba17ba609c0e72109257626b84fe929b14842f7458d8142140a2c2d51107dd0c8e2c683230b0916366568cbf0b16313a191c5870b223162186c58d0896141c04d80bd061a243419185d70db21cbc4818c128b0b31ac2c28cda8647175c2c6890d0896141c04d80bd061a1b643978c1312f625d44a6895d12e2246c4b58543070a19e41914c138a0e53e404d80bd29fe54525c6c7190e3e1c6c609458d889653bc2eb85a10a0e026c05e936929f20c3436c8b8d2a2a5444019858d07de062c9b68595085e10d48de89ee971b516c27f458d8db200cc1c9860d03164db41f78629080a10bc21a866f1c8216344f689ef283627aa186cb8d01de0c34a8a54f98e1e1c4c2aa862f03de41c2a77d4ef089700dc012860b089553be2eb85a109fe141ca7c80bd0136516c27895152a2203dc07a8033171a063c1f783f5085e08649a481d6a9d317f436486aea7f71594a74856a8baf540c2eb49918a5e2e6a2ebc5d713224c1e5e08bb9174a2f3c5ea8bd117c7132ca774bdd937e163c5dc4bc98482087a5abc355163b04541c04991aa3a26445e485650b5224340ae84ff0a0e2d5c58e82190e5e18bc98382aa97931c3c389862f20e228a610c85069323175c2b6856b0b52160c29f870f0e262434317862920e2141c33781dd017a13fc26493fb050a0fbc2028bdd17a626445f1888914522f22a8ec15904d615b42b58225043e1c3c38980b70c5e18a491694f9255e07448a7842f07dd53e61ea94f8aa371b2c7ba499192462642a8cc3f107e6027ca885517813a027c1f95515aa2200e40f794da8b2b54542c7859518b154564e7858b13c5544e07285e8aa230e4c1ca8038aa1f03dc0728380aa1b026c283550b86aa0c5aa84c71d0e3e2ffaa83c457007154160a790bd04b1175e2eb95038a9607cc2e693e30a42353484285eeaa031b2c9d154ff8726183438a52a98bfa1b5495492f2a9fb0564a76c59f0ad952fe0ac94be8baf52b42eb94b291d7106c1c683d327be0f540c445d7a976175c434c3ff16c9175ea7683ff16c613fc5a584cb0d9623ac38c83d910d22ca42eb868f152921a6a4386d903ba0bcc81c886510d2222c41c87352062160c29f8564a9f719bc9e154f9a90e1b6420d8217171a0d5421f54f78baa4e8aa7ad2d3226953ce2938484a10b03cc1279084a9e30ffc5a754eda9760f645ab83ff16522d8c5b394ed16c953be2a285d5254e16d2a76cb5911d613242eb868d0cf22d1c4868b5e8baf1b2c39291350fbe22244478887081e1044431874f204a1ac435686f90bae18140878d5aa9bb0a241554b578db253742768b5709dd2c763878b1ca9bb521c36c8b8d01ee13c422994dca9231b6420d9490982f1c6438f8c16963b15ac388860d08aa536c278812901ea53740fe4a29906616ea509ca13163a28a2a75c2a305422a52a74c1590b51539e39686130e29539615182a11535538e2ea8cdaa9c32c8c2018a2ea9b31c3c38594d8a9bf02f428354dd8a0e08642b554db87ea0fc41af8316a9b30b2433654d781ea07f2a6ac5d519a5534e38883eea9a3162c669523da47a28b250bc401142d533e14f8aaea99b40d439854cb853a2bba2b3c59f0acd532643288570c81531e2a5805b0ad5510ea219096a98b0ffc5a850b58daa523485a92f2971b2e3418b4b2787fe2c9aa61d2d9125149a6a46867324d152d6a4690b5296953061ff8b5494270ffc2008a12a97f09ac11254bd8e1a0b343364c4788be11746234b8d8c1a2e32a5dc3ff16c152e62fb82a10c4152de1ff8a0ca96b1b54390873aa4f70e1443f927aa9670ffc5ac54b188be4a3aa57c29f206d52b61ff8b66a9570bcc19d4b5781ee00dc18b49bb96562d5c0b889ba9393050c4e454a98af6374250fcb150806287a9c1c1192705529e41f8806a94b229c6df54a385e61b62a50c2a11539527e011913690a7214c443512f8bea1c6c897549d870a1ca43a3549b8d122b72a4cc1f30b921c3c38990710c5d) (q (ReplayFast.packedGroup 6 0x5d43a256139236260407780ed00de01a41b788ed0d7e0c2c2148931071610241d4873f07560b742bd8d9aac231a3c89a8887204a222443188490e3217dc36592992a0252bc99794f50d5e4cc411d85db0532583e0878d5a9af71c640e9894100da01bc333869912ca1a3c03485f30c1e40dc4b886cb29ea0b8c16b8d7a9a5b1c3c2c185651a5958361b0829326ed582e32f958ca5630d1c958441984661062a2bc6b928ad4f2e08093caa49b03fc9265353824e4d4a6acc0631ab145661a99158a5ff019497f50ed80c643b2923c22d248d4eb603193acac13156c234537f8c7a440413f523f8952010c03d487b83324dfc24e905b10f6005c002923eac0f0254694560580aa4242b01c37f06fa03e2b00c053011157fe4248624abfb1c742c78730a5df0d6c9775453a8a632ea491ce6d1b22065475f489b9136248aafdc33d06760df418e55f9865a10ac1f9541f816a507aafbc0f301ea1baaafac6bf207619b2af9d5d3070157c68059003094636b2af7c70b0e1a04e2af6c111018d57ae30586289a8b067c0c98d44abd31c4438483ccabcf1e543ac55e58cba1c52af1c72d0cd1304e6098c0cabc3152c2a7902aabbf08f481552cd844a088409492ccabbb0e4481555dba9c633b2aeccf6505b2362a8fac03903de5462409d1f51025575e1dc8714abab15342b55465813a027c1fa4fff9ffe3f9a7a1d465062937fe12783f09beb37d47c38e0b064e3d226facdf506420ca46ff4df59bea0c947a14fff9ff61ce47ff4839a0a6199a0f8c1f11071574e1aa835b0d7d57461228188a3bf01248ef55cf848a04bc0c355cd848e40aa77dc0331df5572e305862eab930ffcac2512387f6448aae3c17b2b8b003c42255c3824205eaae0c35f063956fe1fc83fb163156f635482fcab77114c27455b9879e0f2cadbc24b031156d6387862eab6736447cc82dd1ed9544e0709512ab630d8c16755af929a1732ad6c2170432076aad5c3670ddd3e06292848690eb3cc46d78fb51dc621d47bd4f379f763cdc7c08db510ea3ba2ad4c57b1a51569e26d84feab4b06241e455a18aa607c4ad095a3a60e1732ad0c5c70b9213ac0f89054ab3f07b42e4559d8c7a490298fc719263e424aacdc72d1ebe1c529c4c03f00f536066c08d6527123ceaacccbad2b2f0fe46135595879e564e0998714ab23126c25a8d8e9ebf0e3c7af41d9849a0762ac2c3f9166d3606ac28d80ab1f403c7f6873920153d7e1c880389d4b3d7c2bd8ea49b0b36142bd8d44ab1b0d9416750298e3240a23aac7190ea9562637e855cab0f32942658ceeab0b0b8c16b8d6eab0736547ce82dd1ee155fe2e8846084c7098c128545f8182140aa0bc713079532c665685d519614fa64f285d513c536067ae93891b01200e0338802a5e704ac09687148e4b1c64392426984d2517a854c73b1eba0b846c0495f87f2308a4adcaf7057a340a452c0b5044120e62a985c890271c6c670473b85be0ba46b74531881240b227ec5450b751186a0b93a28057182418586bf0d8602849f48d510616182436186bf0a465604ac187130db2028426486c708c213a4015920107e607740f580f906fa0ce410c856b19da32bc2dd8839114a344439294e30e751186abf830b0c121b0c35f85232b02560c38986d901421324274802b0c5e18a414b920107e607ac07c837d0672085c10c843f07ae15ac18586d92b0248041f981eb01f21b8c5c6866f06fa0ce439888891066064405186a1091e0cfc0ee86c72b0a2e343988887204a223c3dd88891026325c67584fd0a62118465845318a5614c4673895f12b633bc601958725e61044854558795d6339cac38c02a40310749005587857a0bbaabfc30b0c121b0c35f80a12afe4fa6ac081f327d20fcc9cbd397209d55feabf830b0c121b0c35f8523099218a4191866f121a5624ac3558b83d60fcaac4c6d9171a47541f981dd0e6622244199584ab0f33442c38cb0ab0b16ec93085451959560e05083f507de07ac0f9841d01f200ac274843311c1560605a837f067155fe2c1860906161afc36185232afe1c4c2b2557f87ea0fbc0f9843311c20ce4274821926cd55f63448a98aaf71c6438f8c1aaaf31754a80557585e655d2abbc1f30b9955d626486b2aae717dc35646878d0e1a243408aca980317546004ae38a822b8aab8c6cb25a6248a600c545210114e65d8853897d30ffc5f447258e461c94600556f901a205aab6c2a317d5418639185d50a8a418439d556b88b61a2c9a04caf8a861514657503199a6162c2c79030a95b279c2c78cd2a063318ca7e89e6906f20dc818430da95a0c34aa355678b061592aa7c6ad106e16e2a5dc6f7221d3e263088f88a95b559ca5d85f72a9e559ca568719235a0ffc54a54ada95a559aab4c58719b9559e5e78b1917a62f5438c94af154555965a785931371558e2a195618baa510aaafc58f13e1557634094172a01556e38c8735288722244438833204a510c2db54af8bee52baa0ec71928394f069e08620aab30d1408790aca68b4d144434a9d955e0ffc54e54af8d1252baaabc4c90b6955565d88534aaa7043c3df55518fde1d8a9e0c84d2781356e1a08d5aaa9f2d941ff8bd2aa9b0ffc5d6527b8e3e49ea81ac731206a4cbaaa5c5930b0e278a22ec45f08ba3122aa4c45f08ba3102aa3cb5d07fe2f2a5b0cb612a8b) (ReplayFast.packedGroup 6 0x5a4e0849240ad23170c8264a0195020a8450054eb95462f2c14f8b18a99753aca658b5cad1f1ffc414568d83e6521a2dbc3dd0b6d46668cc8e30ad170c2c36c56898eca4f52b43c7ff0fe552762fa949cad0b08dcae15683821248fab40c5290cc559fe2c989e8acfb29940a38a2cacf7164c4f65679830e00cc16a5677a79e33f2696c04d1a5959d69f489f0a157043c855554f8e5a0f4aa2cd54f099640e43809458aa9f132caa756738c1e1afaa9cc30b06260aba394c7292a7159c67b88ec3074a3ef296ac5fd0d9219e496a566f85e6520a077c36901dd59b6b11866cacd7114c2df84f0acd34bcc01c566787f226fa7d4c5cd1f52171ab31c7150cda4274b315665860e0fd2b31c36307760b3255fc2b5157d4fb608b8270a5df0ffc4df4f63937e0fe44e64f418a524bba451c4df27d91d4e204871f0cfe228c3a991349bff14a429092489af309246ff48a3857a228a6b5cf411af235aa7a0cf4105ba0b647a64f419e820b8c7b14d4b80c2018c0338d4aacc3041c17486f72c51597e03081070682036ab2ed63d05c60e8aa82c121045654129b2c44509a24d9423355ed80a257b27dcc69d15f63ee2b2dc6cb0d5d5966a4983f4a9bb1c7c996412d825204b42e45417869e0b129f7c4db08ad4dfe3859416a58f0a0c1e092c69e8b146c9f74eeb81fa01f271ec22d021a1de26f6c361063937966f28f511f3a0b5c7b84de59bca0b9416d8f5c9bcb3d1416f8f3a9a2b345410682071bd934566f2820f1dd52c0e5818dca9a2738ec1048e42960739141048e3c960337246df8dcb0a3609d4221849326fd2bee57d8d1515fe2c243388b0295372bfc55682a315350a7614e829f17b12bee6898b0115fa19e457d4b018ce61a045804d138cfe1a243478d129a2f0154a6e4d15acb2345c33d8d14acb319dc3428d1a8d171a2c68b51f381fe083c9ea91f304c11eb602383290f5a4f2ab1ec0412c79595e1748080acab010403d5393a72606940cc8ebeaca73bec0af56518066057ab27c12502f55936979815eac971b8c18786beac930a4c18a522f848e0fac91756478516193416756458bc2047c2d681fcac870a4c83f5641868a431ab1fc6470e2958f61718078ac770d3c4225639888e144c23b5637807a01eab1acb1f07f22cf2b19c24903f53516126818c92e325c46a28d3aac630f041da843ea1570d1c85592b08f7f09dc19087be8f7b370c6de87bd1b8158b6115962cac5f08acb15962da31e05e2b15c1931b8958a61a08378ac4f1ff43b6562580aa18a4158562385160d741665621a7c2015407190d0aba304bcae8506980a641a2b0fc05302c9587628f844d0919217631b93710f72217434a561ba4be11dcb0cc01300324572b0bcd7315be18bab0ac4990a69584e28e86deac23137c2e6560f824e062aaf3c36505a55566125818caa5f142c29b54758e1e17242e68455260d4c4e989873ea877148427453ff8d9a19e499853d18d964e8ca918c0ca79f30c42048c04a75f1b2ca6184f52ae54e4611d850f24894e2e2ed80daa70f143c11d9558a2d3099c211843ea283139c2e348618d9603ba262c65f09891b461ea826b087d0f6e36587190bfa44d43ef8461056e2224447823b10c62164357863f00ce0f6c368428187c20a048b49140909b043c28790ac81df17dc426886101de188202fc58700bd4c5e1a193aea5872124410862507361582946c31106060c32927c23d03f54676087919ca2df01848b751d7807e048c103810503c6579c03d4dfd89ea37f21dbd3cf091a54bc01b83b705a146f611c85712b8546d628c93729e9714342b993729d4b027c1ae80f89c63144c22384749b4f08bc8da4d85825e11ba3bec03f0ef935ee11c91d69a5b110c24989818ab611924bdd3d5249e22024bac6b927fd25c60cf81991c6125ae30486be92cb041c03e49418fee119a498c60f24e1246e940890383e651d22a4c1210a9215fa476cec12722364a469c6b909d5159e0ac856691470e2c1d448a1820a095c88e807a913f167c2b248938b3e4a5a42bd2c300f90eb61c288930759007600e88d283a74c5c39840f1871a49ba077d53f052e0bcc19b405fa1264a34444401d81e203bc02f86eb1206215c0e989411142227c34c897500520074158897b0d1e017c3638981056e53d447683f906d235f449848a192ea25ec347885700be1b1c07880ef0e1a1cb448d86eb13024cc43ef82b71262101493788ec913f25d44bd868f1206215c037806d0cd24e1c2f98965054234b49e04857a7a2017e02f897a81bf17d444f88a11146212442b874f2875017e4ba80df12d6260438d932d110e409444788591112218c34794410d9a505411d8405056e4e2c02f49559b4e18ba02fc8ed00be24c43688971115b49c418594d28da31b3438d88f70bfa1abca7a85150c8209ecb0742b78d1e46f206fc9750d1e074c4a080f101de03b406f806f00da017c00e80290cce1a644b28981226a1c6444390250fb235ec33689550bde1cb448d961112e2584ca7a82b70e721024498927107020abc476829f1e950ade4c0897503a62504036806f0cce1a644b2868f0e3244d444390250fb235ec4aa866d0e5a017c48d961112e2584ca7a86d10da622b407780df00d601a439f85dd271624c493883811b0a3a9415b868f05b2042481b92db0ee21c0c2fc80430756))) (q (ReplayFast.packedGroup 6 0x19bc08b846d0b0612fcb95c08f2e5307246e25727a0923712b92c10f0dee14eab91c3771c3a374ab90c4911b915c7e31980991b9a025c6e0837724ae3752b8ec32105ae0dd2436d6e71b7e0a0c087886d2206210428d80672e3218cc98693031b820d8c9828dc7046e36dc168971b876a3712b8cd6df10e55c5e9c0808a892b18d46e496b3092a4ad4a53d4a70d29527ea4f808aae2b588cb89c3b11b895c462228dc8ae1f01943bc915d1022006426a53bd812e4ef2b86d1a31b895c2e16b97099b7a5b9e31e851b021e1bd41bb8dd32e0234946e296d31b9e5b0c24c96e710315c1e31e851b2206447c23b801904fd5c166e79703839e3712b80c10f06a20b7424e8f44adff042c1179064a04f409c6e090fd0f721fb436d86a50d523734b7cc5c320d5409e292824f00d20d7c96483eb022e409c6dd822b1b6e48e495783c5016a5922383c0cd0c6e0b7c87e87b90fda1c1c35496f91b991c1e2888706a0cb1bcc31b82df06865bec04b8095002237046dc906505860fac1af831f0f720c643f686a50db55bee1a1806522ba1ddc887827304f6210418f8dc10db64ab483f86a507ce536a999c6372dda4ccab7cc2df1b071bcc31b80d7044e0d0c1bb8dcb00de147c22696f92df6371c6c192c91b8243f43dc881f0fda4674b7ec6db09e61a9427556fb847608cc6e885c31b715be6226851f0de640f427884f30d4a14dc38388411039360e1bb8dcb089a147c03786f30c6e035c11388cb0686360c6dc8229046208d46dd8db71ba216fcb0e96f903120634010839f2b360b1430787b928ea207c279919cadf306dc6e79291203e2c226c1c63701ae170c6e88239045e36dc6dd812f1b064bd46e090fd242e1ee26c1c0e3119609a46c18dc4adef36ec08e822d209e371a32ac63306865bb4465807106d2461428685110a1e372c6ea8dd100de5bc46dd811d209e371c9e68db7049a195482956ed8006004447354178132142c8c246558902232c16f86550c6601bcb76839f282e434c3ab965700fa064401d81890266566ab7ac42d1b895bce8298dccade3090cb77c5250bdd5bb60c7934d0262489a862cdb725a24312b75cdb9044a3612b74d1ef1b8e08cc9fa8db8adc71434b71886d2dcf440cb72d6df08ed5b8e29080a100da089c1a386f50a1a1b6c35296e308ee440c40c919d09e64c1c9fa80351b7208cc11482311b8e36ec6db8363078203e41378186adc7110482885c31b7208cc1148dc7086a36eab70d1b31b895b7e2218dc8a46b4c346e043778a1a019c24d96df25620ba416f82e51a4a37146df8dbd2346436c6dd8dc7045a0ddc95a80131acd0ddeb6f92b105ca36f41748d251b8a468c6dd82df1b7e436c6e3822d0dea043c1a38377063e14340338807220621048849235012e1a947548dc0adbf126c37a810f0a1a485c3e856dd84965b6e0c68dc52d5706e40de8d250942373a8d9d6ab1b7646cc0978db904665b662168dc6ad5708a49d9d2af1b7148362158dc6a20310dc6dd4895912a374c16d8dbd241a371244ad3b3091e372425d8dcb0a2218f4221910111294ece08c9213adae023a44acdc90232025c1a880650c7a225428d8443073e1e246dd8dc5242606e46e3808f091e5aac23b486fadae023c86884bb0042372c9d981868a670d4c288873904761b74437880b105e20542f185330b5a13cc27496ceadaf06e46e256d58c7a110c28d847cada7073c83653238c924c8a05ac0b504495b46248849d1b41355e78b8d57033a3a5288dc10522355596ab28b6493c326944f049b7936e5b44504814714055b460a08143162926de4db8997029226d2b67c4fb09ea3732b66c3e306015b2e1a2916ea39704248e58abcad9306640be56c78a4e582c32f803709195b16115857302f95b0e28684990a755b060128486ad7f048487656bd812e5af2afcc51126414c6e07e931a82cf015c0b3558389ea2af4354952f902e203426853b3873e225255ec4f52a5d2a9e55383f915794cce1a882e1230946be11891aea6430424259853b22ca01ea854cbb10a6d379e9868adf067535b628e90e09ad743c49d68d65802e11d26b1cd631ea23dc416c8d949ac7358c17082db1ac9358e79d82e71add28be1fa824707dd26764ce8a5f028e289a4e4d0a92b0526964d289c9145d358614b8d7c931f04d40fd497f9ad6263c6f3897f1ad6263c6f38d62931f35ac17282e705b635b24bfc2df1ac1251624e93b291bf046446ac1cf011d232e4bf88d51196243446f490f813a57e499948df92fe243c46f867f131d232e4bf9321128a1a3c465532192fe1a4c34688de931315042c3855e91ab4c8446a868f13114c86990897ead7b0d2c87656bba66e0aaab5cc71328c95ade38687110cc53ce68ff86c0874f19bc25183a69bcf0b8417482e71e712c0e6f38b02ad6b026c04f8dc11b7a0c846e156b39b7a18746e45203813e027490156b18142027c36156af814202748ca85caad5b440c23b56ab901238f28cac0eb01ce17ba446c88d232a4d62b54c6cb056d59b6303966cad4f00d42a896338b9a58cc2e354cda99a24a2b52c26b02b24a92b51d6a3060e1612b51c03903f25462b50c609006a0c2c1ca927123d20fd429181f909d15a7e04f80a123d15a761858d7d06760454062569b8c1a0a9c3175699a61a35cc35f569789b213fab4ac52323a9) (q (ReplayFast.packedGroup 6 0x37f2915c527022e01a404f892706c2371c07c91a9069e090c11e8db71ba20e94962922b0f1a42dcb86979584ea0b0416b9730a9e710dc6e1522ba456373c25c92c1004a53cab95c1172e555e4e1b38efd0a4e00c407c51c1919618e431b8dcb23823752b86d70d1b795e36319835d1b820d5c6e183651baa018c19f93052eda2104881978d0dba1bcc6e986531b965b7eb6f847caf1b03dc07987392f1d5e261ae8dc1012e0d5c6e183651baa018c19f80f701e6043c28886f50ef21dc43f687950db61b7435487391b9a37442f885ad0b8636e496283e303cd1e2e11b8063074a1e2c8849119223e0054163478b801e00443c5542b8dea50aa92ac22b045a20fe6db87ab8782371a152c0970cbe372c033864d1ba603ec07280e101c603741528d25022e5dc46dd8dc30a1a1bdc1a0832105ca443c1ba87d1103e5d4cb618dce854b09dc14b865f1b9619346e980fb0082128c173807d0eae1d6441f87ab1b860c84b5982a4907f20fc28685111b96197c6ea483f823636ec07d80e501c201043198097107e372c92a978906960d346e38dd50cae1974bc68db70af65e3e2f78dd0af1b0f040c795938262564abc4c06121c221146db8229045a36e46e383c1255d20fe02086531ba612d4b9a8633052e1d5c3af90d3107e5e246df865f0ca637546e982e7096a1bc4b598694af1309dc1a482d905855956bc680fb0232349408d8dbb2f1236fc07196551b965e3c1675655823636ec08c8d25033208ac04b806101f6127443d857b2caa37443ab875b108a5db41a68dc72f2347bc6ea578f806e0394246578d8a161434bc5cdcd2c3a372abc4c19904560b643359787a41a3712ba3c57b2e8d48ee11c8235045e36dc6dc8dbb24764ecc69257858ffe5c4c81790191b9618cc326847b0946374abc1c36904a604744d880851b6e37141d9818ca083143c8205781849e5dfe35c91daaefb5d246e149b18232370c25d89b11ba60b7c1728dbf2ef7371486d8dbc9363045c6dd81191b86021425d84b91ba6373c37b819b13615de6352831cadab5b546e455c79032205487995c6aeef12ec32992b3090d5dd600f80a101ba232c6e68dd3011612ecba78dcaaee718cc376577180d2046407c576780e25d9abb7c22d068a2112bb6c09706964422bb5c1b51b895bc6286850f1b965bc46e85769837a3712bb3c3d503b55d9616c8dc5076a36fabb1c1b722a95d860218dc8aebb08dcbaccdc5076a36da95ac477256a18cc31c8dd51b7e563401190d0ae9f5c84ba75753844e08ac1148db71b7206ec0978188ae9f5d4cba78dc2aea70434223850b00d2046496b97531ba25d64bae822d045608a46e38db71b7206ec04e8dcf209e58546ea8819220611dc31e92af078236fabaed75903224b5cbae8dcf097a5d7e46f8dc4aebb043428596152eb74efc40d5759aea6374496b8dc9023204342858d5321a2373c01096151032440c7a591551b6d5d4e96b810d0a1614d440c91031c6215ec2b78db71b9e06ec6a9574f8a16043403380992c8e5d4c6e8822f108a2054ba757578dda3752ba9d753045608a46db8db92dae5742baad70320d95d4eb2380670132142c0868771101a211440a97552e065d4abaac10d0a16373c96b9614aea712f40478dc901c20394ba8cf470b5a17a2a52d1eb0c66194ca525647867e0d041a183471b8236fcb238dd4a2cf0b5c13a83430a1a019c08785290a4637446e6809922ce36ec1178845102a5c84ba7c50d2d974b5c29a56798376373a8b3c0990a1a019cb909167100e440c85b9109058208e411a839f1b6e48ec6dc5167888e459c23b86391ba54eceb9080671b86043c171804100fa1d5c86996791b7e0d0c13a9701058237541cf85290a4637446e692fd047208d49d98db6acf35c846e1810f05c6010403e875f0f9e1d5c3ff85092e3218ccba68dd50a52148c6e88dcd013238c42bd856f1b6e373c0db96792ba20f046dc8dc704665b2aba6cdc305c6043c1a386f5261a0dd41908dc0ae97045c692972105c60104b9a574988563712ba3c18f1b6d5d162888dd4ae870a2c141833aae830a0c6de973d0046022c25d8dd3051e18b4b598aeeae7f37046de8dc3066a0c84b9f573d851e0a2c6e0829701ca04646e1833506425cf425d8dd30c5a5accb9fc2e5152d5cf61458dc1064200dc24386531ba60b9454a573b89725ce624280e5011552a682794a8ae6f5c9c6df83431c3a373c6e48dc5234636f413a82d71e96201c85b82c12e670e94b6c5727a09a37541b2864d059e008cb93504dae5e370cb94904cae470f64214504d822e3724826851b1c3a023c6e7848f26e6440c37a810f103214ea826d04d0ae6373c0e58d532e46370a8b3ce311c3a373c2b9904c8b475ccc2d1904d9b6e08fc8b345a38ae615ec6e78dd1039612f4826928b0b455cce07a85291ba215bc2bd8dcf1b6e072c25e818900424b02b8fc4432e42143446597332e5e18746e1810f0dee529c31c8dbf06ca5c7c23a97370a46373455e927d1bf95cde08b8069235203e46db824329515c7e30e844310021fc46fe8dcd100e20fcb9097332e5e148c6e186f72e3e1a52b9ac10900f95c7e31a8dd50c7236fc1b2806d10121d8488188cb0a1a019c08784af2e3e349408b80f9044e090488483451b8d529ea538476ae6737541bb97319b865cbe21b8dc4ae5b) (ReplayFast.packedGroup 6 0x371c11380f501e60184857839f10f236f402095e7059a588c03c86330cba197c1398dc10eae1d6c84e8dcb06965db489292590a3237346e8966b04921a94b668db8a15f249c6ea8d25020a089c8578dbd0082465c03c8db90eae1d6412487850fe23744b6481790af6005c6e5865f2c3a37246fe8dcca15f249c6ea8d25020a371cb9f8dcb0946200c0408dd10eae09243c287cba2d636e23dec9271baa34940828dc7044e03d40798dc305d242bc1cf90f90fd61f3c92587cb07b20c7c81d86ed0dd6370432f86a507c6372c3de8db91006456e1248dd0a15f34941748dc7068a04149f08dbd0082597418f83211b820a2c8179019062e372c31986b924b23732493cd25020a371c11380f3124e5cec6dc82491ba21ce48578dc30de60ba4bcb9067073e1f349f0875b2c7a36f2857cd25020a5cec6dc82491ba21474493822701e6018485782e71b7a4f841cf8dc922b64c2cae28756a15f374428e90af073e21e46de90e12f37588c04b8dc0a15f371c6e88739020a089c8575797820a0ba4857d0af082d5cfe079865f2605200e082822701c203cc251857b0a32200c1a2834b1b8637041968380ae77249c1138d25012a5cec6e586350a36128c3a4973f05ce0a0c6de573b84a605ac0ee8251012a249c07a86c71a4a5cec01b828f05060a2c6de848d05ce1984870909d0a2e5cb46e6573b824a03cc69297972e755e663798378af2f089c0798d2527c20e7cbcad30b1b915cfe0928095044e03cc3b9492781ea038407980ed1a4a033c1a68353068e37046e38dc30516249c12582471b7636dc6dc819923825cee6de804105ce465cb9bc39f0599470643c842725cd1c1e03788cb01f24b241b183591b8236fc6e1809704f64704083937b096a1c1ab95c509096a042429d40298592197c32986611baa5ca46e9909d1a4a00a46db824b269900a61418dbd00820b9c1458dc1069a025c1b1802f005235b407c85090a4a374411c84b5021245ba6b6c241049e36ec6b68dd0ae530a2c14183630c2600dc01780230b46434404597291b96194cb9d84831ba6486c31696b303aa10acb9f57298046022c24790d1051637046ea834d012e0b241418363006618cc28d972908f65cacb408db6ae5706442d18dbb045604349d6572980665a046db972b0af6093c6e841738516370404b82831b7a36dcb9483630af6374412782730c665cacb9b81731b995cde164828b051a0d8c12795130b863cf2b96c6bf2cd55cae6de8db70ae6373c2bd8dd104e600bc014802301f214846e681731a4a5c0c8684173888e019c0209175229620040b98744a9530a2c6e082831b7a00bc014972b0cbe0a94a548dcaae570a2c6e082831b7a00dc01780292e3e372c2bd8dd10a52413cb2a93f702395ca61458dc1050636f401b802f00520d346ea9715209e37442bd8dcb2e4f197cb8fc52709195c561a68dd50682370c1529654ad03092c0c75383ae2a37029bed6231b814ad611b976ca45736dc2d18dbb24aa04641ab8dd311960e7c03682cf0c661cb427790d101160644247922b03aa12e46e48dcb0886143423b880520b6435c0be81791b7215ec08f8dd10072092430896812ee148ae08c83d521a113be3968db70b4636ec92a8dd3004a00ec02a96b31b1237141d88dc707aa37246e984a70b4636ec08680630232023c91584b91b96143422192b51002201488187f1105e5db42338dc109e65b3c9be930709de37442d6857b0bc148ae6dd8dcf0336279a2e0cd730a1a0d5c084849d0b825d8491545c180ce1d5c3ad87ff08ee18cc98682cf05a63704019828d07820f1c38a8dc72eda089c11d82331ba236e42e09085205548ae24e81090a1a019c1ab973500f60644ae88db9012a46fc319864d08ee375488191c90782371c1a98233221147261668033031546fe1ab8adf05a65d946de5117823646a2826c50b088a1342824c5a31b765d3c6e686c7021a1434236848f097a373c6e48b0108863a94b6196150dea13cc6e192ab209236dc7a590d9276141261ab85a31b7604342868de70c6611dc40287a52e36588c16693832ce600dc0c8930704be08bc6e84ea5809e110c086850d00ce206440f91031e964dcc23b8db70ade18cc6e8930d049a370404b8277069a006c3bc811f24aa063a24ac6f11b92110c24a47898a4602841b380f9048e36e48df92571b81168e75287891b96168c6e9904d2e5a373a752cdc50b463a946e947898b46374c3c48dc51d4b468c6de82e529e51e2675286972e361e22752cdc50b46374c34b8069022e41246e882431196149407c83651baa460c6e186f31d4a37048d18dbd066a0c8454c50499b6e445c34b90491b8e375439c904d1b9e15c457451178d2e5d04b05485d8dee2af234bcdbf0b46374c08b86971baa47246e19729222e023c6de848f05b65acc378885ca3935ca42d18dd30de60b7c08b808f2392123c6de96b310b91a5e6df85a31ba65cbc6e186971b9648acb9491c92d6618c4b9f4697ae52168c6e982df209a373c6e48443093e18e41a1811721a2472401d8dbd2d6609d434b504d8b46374c08b81cb011e472425c8dbd2e3e372a2d1d72b1b965cc470e8dcf0a1a3724b938dbf209a3754b2385a326e65cdc4038db7216e1e240d9839f23925e546de571fae3e3722824cdc506c60ec49c09048ae5712ecb95570d888a))))) (q (q (q (ReplayFast.packedGroup 6 0x6644018dd508f20a0c1458dbd1b82010403c87570ebe1e143e78d2f1b8e19749b182da9a5f089c12394a9258a05ea401cd250332041401482270a2235b46978003000a01048768dbd068e0d344018dc323823702697c199005235b408282271a5e01e400793089a5f1fb40308029044e04146b6919721be36e41a982471b8d337e07a80e1097234bc0454ab980ea168c3a6c3d503a901d6014962301e60b3414680e100464344ba08dcb00ea36dc6e281cf1b9e15cc57240759b82092c122824d0376371c6dc83f71ba2373c1f1856f157100a607080f3005236dc3a6807519be0b3401190e1adae434266fc0292eb11d360148db701c203cc0c8874d1a4a4344011971b059926ae6e78dd31aa6370a3a6c0291b6e03cc3f68dd51b8a1d341da93e0805303cc014839f1356349403a87ed033201dc6ea8dbb0e9a08f4121828326064b146e8960b0c66372c6bd857b0a3227ee3c7880908f500a607080f3059a008c14180290322434469287ed0e9a3752014d6231b82025c07982cd006e008c169806301c201d42d1808b1b76123c4fd97770cbe00a46e98dd51b8e0d3428886f1021a485c71e49fb81e60b3403a82831b7a0b4c4fd864d1ba60b946e180f3059a588c141833b255527ee6e580f3059a008c07080750116123c86896231b82025c14182d30c66089c6ea97290a360d346e389fb1ba637140e78dcf0ae611ec402905b02f65acc6c492c521c2337a4fdc48f0b4636ec25e90f91b9d26ae4d586330b4636ec07089fb0c9a194c6ea8dcb1ace43d60c8819b011e12f46e74d679b920e7c2d18dbb0a36110c0868491215e11dc6e38805048e093c82d92c51af637424fdc2c902d6374c9158dc305ca36f44d7c0550562181cb1249ab81c203cc16782d3004643441ea8dc4893f168c6dd84bd2eee373c6e48dcb2d8a41747a5407581e6349403a930305a636f4bb289ab1b6d01d624f8dd31a4a18cc32686531baa372c28d80751b6e08fc6dd81050f790ede1c08dc280eb127c6e9864d1baa194c6e5851b1a4a26bc03a8dd1049e090c1db49af81e60b341418dbd135734946e282e31b8610dc21583b7876e36ea03acdcb0af637543198227073e05f43c7880924b211f403a8013002e43b41a9834d2706371a24fcd2501e60b9c1748dbd1b8a370c9f083b5076236dc32e910088f303cc167864d1ba6582c6e582cd073e18cc11380e1093e11e44d58d25094626bc6e885192e3636dc2bd925913f341740be49af849a093c1218db70cba36ea4d5cdd321a201546c496b3135d11e66e980f3059a060c6db84790af6374412782431b765c0c32e447981e60b340c18db71ba60e7c1678633044e05f43c7905b10121d74b818d25094601fc0048478893f03cc167864d1ba6582c6e582cd073e18cc1138dcf093e26ac0c18db70ae627e40be49abac16372c07982cf0c9a374c6e7849f059a0e7c31989ab1ba209341218db71b7615ccb6289f98f1e20249b78dc89357582c6e5856f13551d366de82e705c60b6e6e990f51b8509566e780e101e606448ad8d250b4636ec868819b004636dc6e282551b7e0ed416642559b9e456c69285a31b76066c6db82451b72025410e819101c2434402a8dbd044e0d3c13a874d1ba65acc16d8d6722ba09544fc8d8913f5359e8ad8d25032203846e785a31b76066c6db82451b720d3c3a68dd300ca0254047848f044e03d43198d67207e370a299c0e1048a36e41268dd1047e36ec1258dc706a61d346e981a51a4a064407a80f3011e43442478023004a372437885330c6618dc1678dbea2ef15bc8da85e5105e20123a6c1a51a4a06446e4808f0976372c086874c8fdb1fb48adcdcf25a2069411f8dba8fdb456c3f68dbaa2b7064407981991b6e37148ad91c91b7d456e07a81910a2258f46e981991b6e45dc6e58105044e01841258dc706a609146dc80952212440c8ad85a9091e5b928bbc4b7090a169c227856aa2b718cc31e91771b951fb6288963d1ba6018411f823d048609046db8db91ba2371c9058dc51b7e456cae283530e72025411380f50ef2225c3f6857b0dba372c3199176ac7b3714288819101e658f46df920b1b6e47261da91c8ac7b18dc1708351044e58f46db823f1b76041425a9332ac7b0d440cc8dbb048609046e88dc7074a0b143da87e922b1482e0cc8dbb1b8a018c90595c5820e53ca92cc57b08f5482e1208dc706a6090c6e887390a3a08f46dc8095044e03cc06d87790fd21fb48ad86dd0c660b4c986839f083237028adc4370dea370a870c73922b535b6363839f01c203cc166962305a60a0c6e08dbd012e0d348708d6d2e523492870c39f2c4637041a6809701e60b341418dbd00460b4c11380e11b8a4384868808b2e82073c2478dcb1b9e146c87cc573021a35aa870cd250cba43846e9851b0ca6372a1dbcd2501e60edc1cf93e11b8a36f417184391b850ede32e8dd31a4a04146e380f5100636f41718dc31b8a43d46ea90af1b96194c1db50f581c21934905930d067542be11383530a3642bc2bd8dd1049236e4962809521d942be9d690f5012e249e0098dc108fa18cc98648038cba374c692810501e64d849818dcb0c6619346ea851b0f7b49046e4465d9a4a04146e3822701e6249c6ea865d05ce36f49f0973f073e372c4018dd104924b14bca465d8f7a249c6ea8d25020a) (ReplayFast.packedGroup 6 0x133469282551b8e092c123824f1b6e36e49628dd115721e246e7820b22191e262668d252e06133469280ed1b9612e43c44ab981a60aec0768dcb005236fc11380e10322066cb158dcf09724b8446f8dbd114e370a12ac2bb00ea133469280d3057e36ec0768dcb005236fc032822701ea03841a780db0f4a1ba46db825f0322095425c87ed890a009404442559b9e093412a8dd08dd300a46df80650576034c113834f2212447c0768dcb074a0b1c00a8cdf21da1a5e0cd8dce81a70aec0768dcb005236fc07a8099012a034c6e68db9089a091412382491b6e371c6e8878b0ae2121425c8dce899b0afc6dd82bb005236fc26680950006003c6dc8245048e36dc6e38199270a48ca266c2bf1b760aec03a80291b7e089c2668dd305c246141a78dc70496091c55c8db71b7202043ae820b235d133615d80ed1b9600a46df84cd1baa192c6e48697069e0d246e38dc11572495c91f96cf23c91a5e0768dcb099a37543258dc9057600a46df8065044e44243ad923f22b612dc35044cd857600a46df8065044e1fb41a8849fa2121d6c20bd23f1b910afe15d8075005236fc1138697047a09046928db91b8e02541a7918505ba5cc215dc109021a105a03ac63301da372c0148dbf01ea03cc03a8d25057612ec6e98dc90c6e375424f80ed1b9658740148dbf00ca089c0798dcd2d9e111429a8819102e20543fb880d108a37f42688349068636f43528dc11b860a141968316857703b46e580f5091501d631980ed1b9600a46df8065044e03d403a84cd090e4a4c2208dcd1b92026496b8043221245bc3fb82e108ce374c30c86a280eb00a46df834f057e0aec6e38ab91a5e01d2266c6330dd237248ad80291b7e01941138043247e13343ab82bd0f0a211404a800f1b7205e41228db68dd303b46e580291b7e089c07a80f3096e374c6e482e11006010c6ea916f093f025c04c8dc10dd2373216dc07b001211da076c0291b7e03b46db824b1b8e0d3c11382451b72025411f8dbb021a019416d8d25093a143488491032dca18f46ea80f501e65dca16dc0ed1b6e0b6c24f81bb0f1114ce24891fa893f03b46db824d1ba2373c24c856f18b10b6e28680ed1b6e09146dc8095044e00a46df8065047e36ec086824b1b8e0d3c8849103049a374407a80f3091e23546e7856f08f64c04319975684ab09542998dd481db14340148dbf00ca089c16d8dcf093e36ec08680ed0af6374412782491b8e36e4962834f074a025488490ed220606440cc8d250f12235624784bd1ba6471c6e4478981c2023a076c49f1b76043428680291b7e019411380e110f6349446a8dc7048e36e404a80ed0f12581c884910308f6123c6b3478981da127c6dd850d021a00a46df80f506a20d241a18dd51b82370c3c4848f08f6372488188190a6a25d4b674789893e36ec286810d10f6349416d90ae81db23546e382471b7202541278dd1093e36ec286810d10f6349416d8dcf005236fc07080ed0c6618e431e8dd31baa5d3c25e8dcd1ace56a415f82bb0f11235624f8dbb0a1a043443d8d2505b6373c0148dbf01c20d3c3c586391ba612f446a8dc4893f14340148dbf0d2e08f412182411a4a36e46e88dc7021215ec44b42db8a1a00a46df857305b636ec34b823d048234946dc8dc70212225a16dc227021a066c8c7819b005236fcb6282db093d42bebaf8dce9acf06440474d2fa186020255cc241049636ec0cc8db6899b456c0148dbf00ca089c86f80951b72091412384cc90070b841a893328f970a4c18e465d8c1e1ae433244cda18a371a24fc3a51b8d125625a8d2e886f042c08384179b76168c69242db844e092c123824f1b6e4b142668dd0851b0d1cbcc40758482092c1238dbb0f9636da014c28d00523494b8d807480530a340798029032247246e24029aec20a3411f8dbb020a09146dc824b1b8e00a407080f300f21d5c3af91250f9e0b6c166962304e60a0c6e08dbd26c60bec6e1831f07010b6eb8d828d85b636dc07085a31b760a3487a849e851b01d41468dd5005203846e984171b9618d424a84370cb9105e6e98075051a37546db8063005203ccba082cf24561cb432c8dc30de637146ea83470b4636ec085839f0052089c1d883af1b8e1c5483387c90fc6497420b8dcd0e7237442df85072079197624f8dd300ea0e7c2d18dbb051a37546db84952456370c08590af09475c4c6e34495851a375401482830929127e03a839f051a37546db80e101e6128c6e58d670c660b3c0118037093e022a251c02901e65d0423cc653059d0b6e1468dd51b6e34943f682db0cb90a366db802901c203cc14682cf059a11e4b0586330c9a0e7c6e584371a4a06646dd8dc5047a090c1208db9258a37446e384a31af510de6e9819121a248ac04780551b86123c6e496b308861bdc28694a6851b0384011828d21a25c0c55c428d851a0b6c6db428d85060a2c6e0828d005236ec11e82411b720fdc6e38dc507c610dc4014d6d896a0424697c50f22dd200e6e08dbd1b860cd41908a9089471e1c3c7910b1012128c1398283051636f46e082fb064253ca251c2cf2c1618cc3268dcb1ba6146425192588cbb36ec1208dc70486374411e8db9005203cc32e82cd08f20e7c6ea90d70f1a1fac8ac465d9b7609046e3823d1b7200a4146828b1b820fdc1f18267134d0b6e6928029020a)) (q (ReplayFast.packedGroup 6 0x134c6e8879daf02154c2f844d39b7e0d246e083511baa1ae46e686a5069e371c35b83eb1b720f6406c811f0b624d643ce881125ae134a35bcdbf0686370c014802d067e033c1a78dc7004e03e41a48dc100660dfc83f40cf9b7e0d246e083431b860d3c6e383511baa033c19f811f006600a4857842908620c741cf83911b7610ac35b9595078a58bc6db50af86a237542918dcd0a5237441a48dc1069e371c08f83d907d636e42d893590f3a204484acf471b914106b9193589d4b10ac6e14e3d885a36ea6fec239046a08bc6db8db91b7604bc014976b03111916030806f0b06143c15d8029221221143ad8815247e448434a819125a213cc050844d0a3e40f42d6848d1bfa063432280210aa6566a6fec061057600a488495430eb615c491f8db71acf06440c44d2f8a223734b6786950d521114a97428f806e1234b0e971f091214246e68dd51a5e36fc145828f1b821b143548d67097634946e492d7088a54bc8904d6785060a3c6e9862d2d6633da697c0990a4a37442478509057609cc03283511a5e374c3788d671a4a168c6dd8d73845e41026b3c63706a20b8416187b9103e5caa697c48f097634946e492d7088a010c890936b102e0b644068dbd09a20a143548dc09a530e94bc34adf869637024b2c2370eb6018c15d976d1b821d5c3ff816b001e005c422834f068a36fc6e189651a4a4c34319865f10e6372a4b2c28b261a588c326922a92af08dc03182bb033223a43ab875b0ffe1e140bc800f002e1e246ea96c71b961434439976d0c6648d2474c2bb082d216e11b80630576000c0048005008205e46de878f21e62b7c404863310e6372c32f8dd50f1314441a991088dcf0b744b24643845e372c286848f0c8618cc31a863d1ba636fc25e8adf1b9e36f48bb8ea50d9a43ea321c22f1b96110c286848f08ee440c40c90fb0de2374c25e8dcf0ade45dc36989570f1117066e48dcb0886143403380a1091e0aec01485210c863754b978dbb0b8201a408c97712306461c1ac8dbf1b82371c31e822d2d5a5db22e0c0a10a42190c6ea972f1b76372c6e4848f0052349426185c10c6618f46df8adf06ae460c6b98dbd00ba4c349ed82cf1b8200ccb2a972d0dce36da2e0c4430a1a019c15d924108ee06440cc88091b8a36dc2e08d452ba236fc1d98db906a2371c04a8e3c8c8714846e58dc9091e00a41ad97710986190cb978dba8c8700a4290835b2ee2349428682bb10b618cc9208191033236dc03591551a8a008401a81330c86566a42dc0430886143403382bb24ae47bc6e08dc7012e08b41a5916f22121dc43ad923f032206646db91bf22aa36fc08f93d6866b20246e4848f057600a419a8dcb00ce1434b6184431e964dccb0a86f508ee36dc2b784f31baa18cc6e8909524ae47bc6e08dc7012e08b4bb7879f04be06440c48d451b8a0e4409995d6866b123c19a8dd10a1e43ecb9286f51ba63754325961c866b372419a84bb10b634946ea8043034a1bd4afc4335889a123c2c182bb1ba6131c37b97250a7a14442798dd5212a40f419a85bf1b7a5c7c32d82892c49216e2478253057601bc1b484bb1a4a37240d2923f0eba1d843d2881f0d2a0284b7b825e8d2b0aec6e696cf0a1614d219ac06f06d20a5c34a84bb1b92216c04f80a12d6a0cd428096cf11d1216e12983692dee34a234acdd305ca232c14b848f00de00a46e496b30d2a371cbc1904e8d2b1bdc15d90670f9a1f4442d881f0d2a14f4319961d2d9d34a669282e3034a458a66fc52700520d6cbb8801f11964fc46e9476f8132143c15d85270b4636ec0348029033615c497f8dc706ce1dbc6e181192ee25e4c4658dd28edf15c40cd8065013208bc28782bb00520d0c3b787791a5243c410288432c8a36e255cc343021609d416187b1216e1fc455c8dd10a1e4d5c580c0992de52ae629391eb20a612143258dcd1b9211046fe8dd2935718cc31c8dd3097a1a8249ecb012e091fb608281a500f51e2615d80670b4636ec6e4822f0dd3124488344cd869a56f2243c0970642443a105d3ad08e9034e8f180d31ba603b601293f11b86591c2d18dbb021611346e680991b92113c01a80290a025b3c28580ed1b9e129429a893d102e205440688452ede3d1c11582291b8e16b46db8db923d6063ca3c95cc81db168c6dd810b2ea65294baa8dbc81a7478c2268dc90a025b3c2538c4080eb00a419f83472ee2370a014c0291b7e0aec1058d250b4636ec0698dd1049a093c1248db71b8e4b141d2962d0416349403a848f01da372c07a80e103221fb2069c20b1a4a01d424782bb01da372c0148dbf044e03d4070850f099a064497080891b7a00942438dc90c66129c25280d3114e26aa266c20b1a4a01d424780e1099a484c6db44cd8a1e082c69285a31b7601d424780ed1b9603d426682471b8e1ba4319848a899b082c6928075091e00a46df84cd0686370c6e288df1b9e12946e444cd9b72143c1058d2500ea123c15d80ed1b9603d407096070ae212146e78dc5004a073c044420b80ea12a46e44075857600a46df80750a1e3744126824f0492090c6db8dc71b7236ec1d2820b1a4a06648b582bfa0b61d7420b420b80ea142c6e680ed1b96082c6e782558972414a105c0291b7e01d42878dd1049e371c1268db7074a090c6dd8249258a0aec0cd962c80eb0aec03a82bf1b76) (q (ReplayFast.packedGroup 6 0xecc07c80fb055e371c2698dbf025e36e4067863d0a361ad46dd822915bd1ad607d85a32e423d1469245cf8d6a372c1e28dd50a2e13241ef802d004e00a41d980f901f60abc6e384d31b7e04bc6dc8133019e047c01a848d0c66173c8ed8dd08d6b0f146ea84d31b7e18f457643c587661bb4014812f026204cc1578dc70dd60f146e68633244e2bb46e543c58d6a1ae41e287148dd70ecc3754aed87be00b40138029076603e407d82af1b8e134c6df812f1b72033c2898adf045236ec2d197210e86349256fc09521de586c1cf96dc8b9f019404a823521de036c1cf879920810f7e01683b3055e371c2698dbf026604c401a90f91ba60f7c6e5905909761f0a1efc2af1b8e134c6df83df218637521efc02d09a636fc1d990f91ba604cc09893230dd90f161e28f3c87670abc6e384d31b7e01940978db9012a033c08f850905760ecc6e085cf15be372c86183de95bf134c6df82bb076637042848065025e36e404a80cf0a4a147c2938dd11b9a375411a85b10ef2204444ed71111391f0e69282dd2ef9173e2698dbf05760ecc6e0812f1b7204cc56f8dcb0a4a147c2938dd10b9e37346ea82350b621aa43e18aec95bf134c6df82bb076637042848065025e36e404a80cf023e2b7c1efcdd50a52148c6e88dcd046a036c3cc83df26b12b7e13d8509025e36e4067802104fe18f43dc93bd101208d484a8dd1088e14846e643b3855e371c56f8dc5076646ca56fc509055e371c2698dbf00ca04bc6dc8095019e008406d877722121de43cc90b72206204416d8dd515be147c6e5863d212a006413f90c3ae165df284ac50901ca11dc439848f09323494b3c808895bf04bc6dc8095019e14242698dbf00ca036c3cc877910220b6c6ea9109220603941578dc7023e00840198dcd0f860c741ec93591ba214946e5863d088e45d423b8d25091e5b740c080888f8737346ea8509012a033c032877910224424881877710821a943e185b11ba214946e5863d088e1b6c23b852f09a11f0e284971109a90b6e284811f0066149c29485231b9637446e685b126b2111c56f42af89a636fc032812f1b72025409880cf023e00cc2028233055e0aec3e18799212a142429385290a461de46e58dd11b9a20442d89359088e0f8c16d84d4a12b1f0c3cc82af057604bc6dc8233080a134c6df8095026604c4067802d006600a484a8633244e4c8c6e58dd321f2441c6e090c321ea1a9435c8dd11b9a14642d8970ea20f08cc067811f006a09ec1f193bd21fa079c28987b10b5a373488584f10d4a0c0287cc02905be0b846e197711a4943d6bbf90c2a12b1bb41574d458b9213c23e1c2af057604bc6dc823309a636fc0328095026604c406780db0a1a142c6e58dcd244e5872157c2bb055d0b6e35290c31b810abe6ea82af025e36e404a80cf0466134c6df80650dbe1de44088777108242dc16d8dd10f8618f46e5961d1b9a16c484a47c38e7210142698dbf026204bc06780330052584c35290c31b824d3c1cf87c303190b6e36f80352442372c6e284d31b7e18f4032812f1b720254067823322121d6c88190f51a8a06440dc96ab05b6349287ac4d31b7e18f4032812f1b72025406782330eee42dc202813302620084019839f07724d3c16390ef0e2a370413a970b26ee36f46e186092a724b9a36fc51b0a2e5e2a157cdd509a636fc032812f005218cc157872d031a1f0c36f85090a3a5e3a36fc6a50c6637546dc8233012a033c3bb88410dbe1ce46e890c59bfe30f601485ee8f8704bc6dc8233080a134c6df80650262033c01990c31b8209ec1f187c305f6371418f81b91a4a14449de82d91df636f2157c6331baa04bc6dc8233080a134c6df8065012a04cc09880cf023e00d401080330e2a183c30390c31b820fdc13d83e30f860bec180831f0d52373428880db277a1e640f382af0b5a36f4828829f1ba21ce461e47c3812a033c08f87c322161e643b881e70a36145c2d68dcb20d63732861c3f10639134eb8d84d296171964330871495bf13541ec9778854b00a40c8818c819f0cfc01980cf059a2c2c6ea8adf1b960a9406780d9023e00a41cf8391218618cc32686e10d6e374c09985531b6e17c46e88d7b0f1e202424d9258a187033c19f90af80660b3a585c0cf067e00cc16683531616371a83fc0352e4d2b7e0678adf0946033c01a83532e4e3752585d713019d2b7e067833f09a700cc16642a5819e0cfc01982a505990f1e9ac8dcc854b033c1528dd506a6128a0bfcadf02fd0a96067833f023e00cc15285270a52148c6e58dd11b9a134c16a839f2e420f1c6db857b1af62b7e82e8e30878f00cc067833f09a60b540978133078e0f046e3960d15bd134e15285271b96148c6e684470a52374406780d9023e00d40108027005a18cc3268dd3093611dc400879509a60f64a8893590d6e04dc6dc44d3854a18cc2918dcd0a5237442938dcb019e0cfc08f803300520c746e0834b1b8e10a4585839f24a636da152c0cf067e009c0168033005203e4269831d1b820d2c6e382cf054a5dea269c02d067e009c0678035004200cca8884d30ddf0b3c35bc6572bc9134e01a83d9019e0cfc08f80290266154c09b8db709e236e46e686ef0c66197c6e5888d069317c46e840cf867e36fc1a88dd5019e1bac6df83491b820d3c6e386b707d6033c1a88dd50052) (ReplayFast.packedGroup 6 0x36dc2d18dbb04560b8420b8027005a00a424184bb1362374c07c82bb06ce0d641b18dd51b8641946df442d806a0084b9c42e1885a0b846e3442d882e0a940da8db7074a1a52170c2e11a4a14240da8db7004e00b401483b301f20d9cba243b39362034c2878dd085c30a941cf81b51b6e00cc17083b3033214446e28dbb1baa4b2c21642e18a12105c152839f036a36dc016803300521a5c07186df1ba60ba41708dc3230636fa36fc6531b7e0e9416e86b5aefa371a34bc2cd1b7e0b842d3cdd30c965d121d9c5a701a2142401a83b28d2b36fc32f97448b4f01c42848417054a06d46db875721a61444b788dd50d6a192c6df8dd3074a0b842d38dc71b8a10ac08e45a7882e18cc15281b51b6e009c01483a521fa371c9648dc0882f00d420b848c885b5ccc6df4417854a0e7c0da8db7019e047c010803301ee039428485250a3e149c16a8dd11b9a37546df823901320aec1d28dc71b8a105c87881910b4e02242168d25033236ea2d3cdb7091e1a5c69292d1100612dc6e94417857606d46db80630a1214946e88239019e147c6e68099108a1d5c152803502e215c42448dcf09720f166e4923f1a490a960da8db700c6033c08f8035054a1424292851f0a4e37446e68dd50472026415d87792232207c2b88dcf078a122424784b71b92374c3788abc878b0a942928dd1036a36dc28482390576047c067851f1b9a026488c85711b9e43b40c884830b4e0cd62a7856a854b00d424281b50dbe416c3ae83351a4a1a546df83c51b86105c96884b7054a372220bc437082d1ad6288907f1ba90f1601983c506ae1ad234ac3351a4a1b7c82d875d0f1a42dc24780cf0dce1c1c6e180d107890cd636f878f103e123c2d184b91b7637246e78695066a370c1e28cdf2e891c1e24781b5019e1bac1708dd3096e4b4420b46eb8dd601f2373c2dd0dce1bae00382c08dbf06d46db86df047230f46e846df8dd6371c24781b51b6e033c08f8035004e00b40bc8697091a349431992d1033212dc6dd8dc51b92374c978804305765bc46e186df0dee0ba46df916f07622492375c48f036a36dc067811f046e05e434b8d2525a2066425b8dbb1b92374cb78804305760f146e186f705d223748b746df85c25bb487746978b4612e434b8dba878b06d46db8063019e00d436f835706b20d546df8dc71b8208dc04b83c50576442236fc1b51b6e033c08f8035004e00b401480f92ee203ec08d8d251b760664115817921da416c04a80030eba36e403d8135026e123c25a90591ba51ad62888dd50cbe0b3a2e7c35709a700ccb9b43c5a23e473c9a742af873e0b42152c4af1ba509fe3cd87eb074a46ea0dac03504fe375426981b52e3e372a0dac021055e038c13f8dd506b6370c1b28dbf0b9e10dc1e28dc50d6a349415281912d5606d4040917d1b750a96157827f1baa0d946df82a506c2370401080e306b6370c2e7918b073e00a40c646b5837243422e7c2dd21c23492152c2af04fe37541b28dbf00ca04bc6dc83671b8e0d846e083e304f60d6c6e18437078a03dc04a80cf023e00d43d8911f22161e54884830103ce144c35282a489a70abc13f8dd506ca36fc1b08dc104f60d6c6e1843706ce371c07b812f1b7204cc09880cf0c66489c9918dcb1ba60b7c88387b7058509fe1e282af025e36e404a81330262033c13f8dc306aa0d5c6e08dbf09a61ec42e7863321fa22546928dc505c2374c35a90571b951ad66df80650a361dc408291008b9f0abc13f8dc306ae36fc03283c5025e36e404a80cf09a61b7c15d877089a704bc6dc82af04fe370c1ac8dc706aa37041f183571b7e09ec1e280f7019e047c01a910b0f2a0c040f386a50d520a962d684f11b9909fe15780f7026604c401a827f1b7e0a946e58b0b09190a9613f8dbf086e134c692851b006604c409985cf1b8a04bc6dc82af06c6371c1ae8dc107c604c41fb83c5012a033c01983b505a218cc15287492d56269a2e7c2e91ba637141da82d10ca258fa269c2af01c60084870427f855e038c010827f05ba5c2c16f8d251b9621f46e943df886e18f4453970887670204247848484ff14440328437078a0abc0978db9012a04cc09880cf006a1ddc3e790b704fe371c1d98d250b4636ec37a906687670f14032812f1b7202540679109055e03dc01a80290766372c31e970721de0e7cb6d43b3891a1214319848f230909fe21b80f701c600a41af90651b82374c13d886f04fe34941d98dca878b0abc07b80e3025e36e40998131006a009c01680d7046a08a41198dd11b76371c82785a325e20d8c6ea8d251b8636fc16e83b32e02372a1d9c0290e0e374c82b848c855f04cc0988035004e00b401484d31b7e0ecc07c80fb07be0f146ea85cf1b9a1ad46e586eb1b76445c6e182af091a12142478d8320ae374a157c02d004e00a41d980f90dd636ec1e28dd5222e370c37a851107be03ec1578dc709a636fc0978db9012a2b7cb7d46eb878a375428886ea95bf1ad46e585cf15be3732375c12f1b7208a435a8dcb0b9e37343758adf8c665872375c4d31b7e01940978db9012a033c016802700520ecc07c80fb0eee210406d87990d6a372c2e78dcd078a37541ef82af1b8e04cc098811f006a43bc9de839f1b8210a41ec81e70b5a13c435286bb0db61c543788dd30c9e123235ac3c51baa0f7c01680270052)))) (q (q (ReplayFast.packedGroup 6 0x4e46dc8137026a00cc37743c3857604e46dc8137026a06d46db80cf023e00cc1e18d250b4636ec11587491baa1adc17082d5073e43b23a4c1391b7204dc1528dcb036a00d40108027005a00cc16682cf2b36191c6e9922b06ee370a1e1c1b51b6e0aec067811f00660f0c3b982371b8e00cc1a446958a524fda1e3c5212d210f0e16d8dd1027236e401480991b0e373216dc03305b636fc1e383632e6e0b6c6df83c706c606d46db8239054a372c2bd81391b7204dc09a80cf023e00cc6bd878f10120aec88c80970132004c6e08dcd08fa0fac319940905aa1aec1e187148b9f18cc16743c79b8e0a946e5811f036a36dc1e38d7b0f1e202487982db1b7e08e42bd8063019e0aec88c976d124d0f1e16d8dbf0b9e370c21b839f036a36dc11c82a51b9615ec01982d12f1a0b3216dc2bb054a372c1e38dd50c7a0b6c6e181b51b6e15ec067878b2f0d0f1e16d8dc3036a36dc11c82a51b9615ec067811f06b60aec1709119078e0e946dd84178862371a170c1391b7200d40198097013237041708dcc878f0b6c6e182bb036a36dc11c82a51b9615ec067811f21e2446434a962a85b706d46db8239054a372c2bd8063019e047c010843705b634942d18dbb082e37541e390f10ef206440cd88090e0f373c36fc8d501190f1e0198097013237046e683c70d2f1ae46f64417886e06d46db8239054a372c2bd80cf0c7a5c2c13f43c7827236e41528dcb036a36dc08f83d907d6371c1d28d7b0fce492a16dc437036a36dc11c82a51b9615ec09c8db9019e00d401982dd04fe18f46ea82db012e02646e08dcd06c20b8629186b9063a07e427842db836a36dc06782391b8a0a946e5857b023e43c488c8199074a5b646dd427fa4be586423e4139854a372c0da8db700c6033c04a823105c2370c1e384370c6604e46e8857b0a321de440496de82730a946e5850d05b6371c01682e11b8609fc0138029086e105c07c81b51b6e08c404a8063019e047c3b8879502720e7c21483d90d2e079a09cc095027236fc0da8db704620b846e18437078e18cc4538dbd054a372c067811f22323714877857305ba0b7c6e7842d9a4a5b4c6e942db85c2370c09c8dbf036a36dc1d282da85c30b846ea81391b7e06d46db8231012a0a946e580cf023e009c016802906b60aec20b80f92ee2046c6928dbb033214346e2869521d9105e1708dd5036a36dc1188095054a372c03180cf0a12148c29487791b9a37444048416878f0b846ea81b51b6e08c404a82a51b96018c0678dc3086e1b7c3bc8809078e148c2948dcd1ba2105e223857b2e4211d21e3cdc3036a36dc09c8dbf082e0e946e3839f04fe077401a8021004e00b4014842d036a36dc01481dd05c237546e1827f082e0e7c09c8dbf074a371c3838dd1005a009c07c84370462033c04a80630dbe1dc43ca811f00524d7c21486b907b20f1a383c02d004e03e401a802126be10a4a88879d07e91b7e0da8db7027236fc20b83a51b8e0e7c6e1827f05c237540ee82a51b9600d40108027005a00a4284851301f237349af86b9085b10a4a888f3c882f0a946e5850d1b8610dc1708dd5036a36dc1188095054a372c067811f005244642bd8dd107bf14a42f742db84fe10dc1708dd5027236fc0da8db7046202541528dcb00c6033c013802d006600a41ef8771112e105c2168795101a15ec6e083d91ba20b6c18e80f90d4a1ae46e6844709aa1a5e2d6951287bf0a942868dca84ff10dc1708dd5027236fc0da8db704620a946e5811f00520d9c1b08dc71b820e941f1827f082e079c28c85ad22563742170c2bb054a372c28d81391b7e06d46db8231012a0b841ef8dc285c306d46db81391b7e34a41704695874a4832170c2a51b96146c0da8db70462033c04a80630ef220243bb90b7027236fc31e811f21da43bc157c2c72e16006413a8dc308ee36f42478077208e349209cc03305c204e421b8d711b8504e60ee82e1027200cc34a835d06c637046e382af082d1a5617090ae82730a946e581b5004e00b401980290a12146c28c8dd51ba20d9416a80f9072204e42a9951285c300cc17084d386c60d26b8982cc85c30aec0da8db71b8e0b846e9864d1baa191c1a482a51b96146c11880cf012a047c88c857b1ba2105c6e0842d07b24314a04442d836a36dc04a8231019e018c9224417836a36dc04a8231019e018c3bb87eb23750d261528dcb1baa146c0da8db70462025403180cf023e00d40198029073e173c6e18437059a588c3b880f71b821e541f181e70b5a1afc2788dcd26b20d22170c2a51b9614340da82a503ba19bc17083650576195c6db8231012a372c03180cf023e00d40108027005a00cc01480db20b6134c6bd8dd10a5217c42a9959b05990b86af796b70cc61c3c09c42a5854a06d46db86951b7e0e946e38dc505c208ac71e42e1836a36dc15286951b7e37141d28dc71d4a10b469282e1082e18cc0678035086e0b7434b8527090a123cb7691848d2f033c17084170c6610b469282dd036a36dc15283a51b8e375434b86f51ba91a5e21b96fb06f200449db87cc8d2b10b469282e1082e0a941cf81b51b6e018c019865f0ca644dcb1182cd1baa374c6e18dc106c61bcc21b82e91b8e08dc98287cf2c5110b620b8633054a0e7c0da8db70066168c6dd822b085a371c1d28dbf2f120b32216c42d036a) (q (ReplayFast.packedGroup 6 0x5bca2bcc4bb0ca64acc24540d38b4636ecbba85791baa034c6e245798b4636ec0148cdf0aea372cba78dcc81a7034c6e485a31b7612ec6e586432e9e37442e08dcc81a737242518db711be373c2bc85730ae2372c0698dd08af3373c2528c588aeb148c1ad97708947009c01496d70311121e6dd822f04525bac6e84473845615cc105442dae0610b2238c50d09224712216c4bd0b4636ecba78dcd0a1a354c047808d07c2370c07180e51b92008c012880722060d1c37a8491059e210440c919d0c665bf220bcdcb082e36fcb73863d1b7a4dc488f87cd2561105e1bb8dd3097a4ac43e691032e060f86286808f011a038c6e480230922110c167863308ed0abe2d18dbb0a1a148c6e6974f2e425c946e9427f9b9603946df827f1b7a0f846ea970106ee34946e99049127a023a13fc34300ce0aec28480e5004e00a4b738dd50a4614a46e68dd10132111cb90827f2c361ddc42291090c7242dc3ab91031ba611d4ba3856f073e373c375922d1a4909fe0138029045e08e46dd8db70b4609fc6928e31100e202485b876101021bac0c882ae87c30d0c1b485231b9a14a46e8972101320aec28480f70052459c6928041276645bc1178dba87870da46ea85231b9a14a46e89721088e02641398067057614240138029056a0a0c1458dbd1b820d0419083c3090e1ddc8848d5b0dee1f1488192b708ea11dc35597470af215d42bd8e8f1b6e0f843d543c381ee00a41aa923a8763370c37b84370a4e147c6ea8dcd059e0a0c1458dbd1b820b948894355847208ec41f428f851e11e21a4c0290a4a0d541ab834913290d562928dc306aa12321afc2bb06c60d741b28dc71b82375411b80970f110d561aa8dcf09660aec01b8441089a37246e6850b261a56346e08dd50dea560a1aac52506aa47ac6e4848d2c3a12dc02180311b9a374c1af8dc305d21bdc8e5435f80520d248c14355891e12d46e9865323d50d269ed82e1823636ec16dcdc5073e0ed41d88db712ae371a15cc2dd068610dc01380290eb6447c04086e703224b44157c39f030d0a9616e8343086e018431994172dda373442286550b4d0a36304862e837b06f40c4427f804e00a42b78189036e373a0dac027005206220b6c357069104e6014806d0ebe1f3c46580f923060d946e18dd5086e0ba414640cf845e4bf2039cdc308723712013c2a51b9604e46dc80270a32144c6e893f51b99009e01382b91b75009e1aa82af04fe375417082db1ba20aec03983c31b7e0a946e581b51b6e018c0678027005a168c7a097211a4a370c8ec835f100e202485b87610dce05b4040435f854a372c1e18dbf2e4200b4013827f1baa0b6c6e88f411b860d542d18d25262e18cc0da8db7019e018c03982af05760b848ec8e312dd237321aac27f1baa0f0c6df82db1ba2009c01682b91b76168c7a08d2505ba370a15cc2af04fe375417082bb00e60f0c6df82a51b9606d46db8063019e047c010822b10f643c48848d250322066c881870684ff0b6c6e882af057601cc1528dcb036a36dc067811f004200b4014827f1b860ae46dd822b10f63494bb881190a4243446e68191013243c215cc27f1b8601cc0da8db7078636fc15d80cf054a372c31e878b082d09fe1528dcb078636fc31e82bb00e606d46db80cf2e1609fc1158dbb0b465c0469242af80e60f0c6df82a51b9606d46db80cf05760abc6ea863d0f16371c1ac835f1b863704b8590fd0f722024b6a42af80e60f0c6df81b51b6e033c08f836706c2371c6e08237074a466a039c2bb054a372c0da8db7078636fc16d8dd100e608ac11b8dbb1b8e168c34a8d251baa5c042188dc280e70f0c6df82a51b9601cc6e382af06b20d7c1b38dc31b82375404b827b0c7a5c2c9bd42af894606d46db83c31b7e37140398dc7054a372c2b98dcf05b6374415782b91d4a229c16e82df085a36f215cc3c31b7e04e46dc81b51b6e018c0678033277a45746e0827507d64ab46de92e7063e42b46e142af8c6618f4bc84073854a372c0da8db70ae6373c1e18dbf05b6374403180cf023e0e941aa82af1baa0b8429491090ee243b4881875b223e064435b863908e211cc6e980731fee1bac2e78dbc80e706441e18dbf054a372c0da8db700c6047c01082b90e8a01cc36f8d248d6f06d46db80cf023e43b40c880632212447c88183c31b7e0a946e5802d21de0b1c87c801904ea374c23b8dbd00ee173e8368d24855f0d541e18dbf054a372c0da8db700c6033c08f863d0946442487690ef2206447c15744a385b6374409c8db9004e00b401480991b9a14842e1951301f10d5616d8dd1027236e401480f706aa02642f68dcc86ab0d546e180e3078636fc0da8db700c6033c08f8021221243b488f8191094637541b08dc123160b748688d2489470a946e580cf0c7a5c2c1624355878636fc1528dcb036a36dc03180cf06b60d546ea8dc10c7a025c858934e87870b6c6e883c306ba37041b28dd5012e033c1ab8dc3086e06d46db806306c6371c11b87791022128c07b80290bd1128e09c8db9054a372c2d685c3113237321e1c2db1ba200a41e183df1ba90f0e1e182a51b9606d46db811f00661d24692849d215e18cc23d880520b60b341cf934b09450f0e16d8dd1027236e41528dcb036a36dc0678033078605bc35b8dd50e9234940cc8dbb078e37342e7914a8d6f) (ReplayFast.packedGroup 6 0x38c072811921f2034c6e142bb81da372c0098dd3036a36fc31c80751baa232c2d18dbb00d200a415d82c31b860d6c2ba80f91b9a143424d8529088e374423b904321f50b0e6df80ed0026374c465806900520b7c161827f01f10b0e0098dd305be03b46e5863900ea37542d18dbb06c20d9c6e08dc721fa418c83342bb81da372c0098dd3036a36fc31c820b0dee370a105c0ed1b9601d46ea80131ba6232c01485751b9a0aec286849b088e11dc88188192d9506d603a8dd50026374c46585a31b7601a401483652bce4c34ac6930324aa37040118dbd036a03e4868808b0322123cba1820b0dee0eda105c5a31b760aec284975b0a7506d604b80ed1b96019c0098dd301f604646e1834106420b9428694ba81db01d46ea81b5041603b46de82c31b7e5cf4ac642c38026374c03a8dd519be370c37b80ed1b7a0b94161881d0f9e10dc1a1837881db082c0098dd300ea375466f8dc3036a1bdc07185270b4636ec9818dbf05be0b0c40e87cf20ce03b46e38db71362122a161c20b0026374c03a8dd519be370c37b843707665c7a105c0131ba601d46ea8cdf1b861bdc21b88cb00d2009c319865f1b7e0d0c16f820b0f9a1f4488f881f058609cc13a8dbd00aa0f8601c83b3889a37246e684a71579082e1058dc100ea375466f8dc30026374c32f8dbf05be0d0c31981b50dee10dc2d18dbb0052419c07683751b8e36dc18f978307662ae46de43b380aa4532105c0751baa337c6e180131ba6197c6df82df068618cc0da86f7086e168c6dd90fd223e1f3483380ed1b8e36dc11583b3277906d603a8dd519be370c29380131ba6232c2d18dbb00d200a407c833f06ca0d841b38dbf1b82371c16f827b036a18cc161911f0f9a1bdc83341b58b4636ec03a8dd506ce371c11683611b82025c66f8dc30026374c1b28dbf05be019419f84370dee419c3e488450a163734226971e80eb004c6e988cb00d2009c03a86330c6e18d46df8dcb261a370415d85110de2082c6de805505064c0c01c80e3088211340da8dc91b9a123cac1420b8026374c03a86351b9618dc6df86330416038cb9e82ce8417004c6e980750c6618d46e586f10a220aec31b8dbf261a37041a688cb005206d42478dc90a7634bc40e851f0f9e460c6e182e506420dd20dac08b25665b0203ac1b51b96004c6e983771b8601d46e7975f036a372c0098dd306ee370c24d86f10576168c6dd8dc908e2190c8818dd1103217041f04075841625b40da8dcb0026374c24d86f10576146c03388cb0b465b0c40c881f220611dc23d84470ade15cc6e68dd11b6e121c29080750ef1082e6e481b51b961b1c00986670416374c465802906ee370c08c918309361bc415d85a31b7611c432191031ba2206429083e1957a3732105c0131ba60ddc6e18119011e022ca4f96d709dd06d60098dd3036a147c6e6820b1b860f8424190471b92140496b8d892d66129c62143e18026374c3788d00841706d428f8dcd0132168c6dd85251ba208bc0098dd30de20aec28483470416236c96b874a84170da407280f70026374c16f82e51b7e36f41d884830ee906d60098dd3119601a401381b50416370c16f82e51b7e36f402a828300721144b12420b836a004c6e988cb00ea168c6dd8069005204648c39771230637041ac8dbf012e09ec44a8dc700ca36dc11683a5058e0aec88f8788836b004c6e988cb005206d46df820b1b8604648c1420b836a36fcba085a31b76134c6e3822d0a22004c6e986f311ba236c85541b58026374c46580750b4636ec0da8dd1045e0f846e384171b8610dc379820b20cd105e0da8dd10b4636ec117851d0026374c465807500d200a408c91871b820aec9de43e18a3a004c6e988cb0b4636ec01496ff1b860d64bb841b58026374c46580750b4636ec0da80d7045a08a46e38db90de2409a0dac0131ba6232c03a85a31b7606d46e184370de6082c8338dc70a224192105c0650026374c4658069004e1f343e4911f24ba0b0c9b88dcd04e636f42268055007106d60098dd3119601d403480290232461cbb88dc106b2371c10583a51b8a36dc0dc81b4841743f43da87e90f62203401380290f66104c6dc83d9205616b42e1889d1b9903b62d18dbb004e419c6e38dc50372449a069c3430a1a126c31c97251032440c88f91f08027128c6db84171baa004c6e584bb0c963bf49498037004a03b46e6960b011a37446df876f2e09004e20b8dd501a6370cb2382bb0b4636ec2518db70456018c286842d1b9e12f4009819120da37246de84910416442488183e108e226ac6df420b812e23246e082d71b7e193498640138b4636ecba78dcd094636dc01380130af6374410580951b720894237420b8b4636ec2518db70576034c6e19647085a373c25e850d0456018c88491032e42082c4d483e120da36fc16b8dbc8417034c6e19647094636dc2d18dbb057610b4b8240138b4636ec2518db70576034c6e196470a1a08ac00997211ad5004e0698dc32c8e128c6db850d0b4636ec11582bb00265c84105442d8a1a08ac0cd84990ae611cc0098d6a882f034c6e196470576168c6dd84a31b6e08ac03185110dea169c6e584171b9e066cb6185732b8d105e6e5842d1b7e5c2c20b44738336126423945a789762c0415d8511094636dc03180d31b86591c2d18dbb045612ec37a874b25ae))) (q (ReplayFast.packedGroup 6 0x34c6e4407381c60b32008c06b1b8e001c6db800501c6025c0088dc100e636f41428dc901da034c3ab90d302fe4f846df417f874a0b02076c00501c6004c69282dd059a36fa069c01302723492039c06b000e36dc6e380131a4a0b8c0398dbf074a231a039d79b00d7371c0358dbf1b9201cc0078003073e001c6db8237000a03ec0098d2501a6370c08d8dbb09520664984807a81a701cc04a8db90132373404b8dc1000a03ec0098d2501da1ffc0bf875f0f9e034c6e982e9031f1bdc1bc40d385160014071930d08f2034a0bfc00501c6004c6928139095e0b8c6e9930d1b7a4d8406940ed80263494254800501ca1d5c40a84af1ba64c346e2864d0c8e1cb41d78dd50e2a46742e284f32b7501ce0038db7046e001407d80e300263494030884522121d5c88180731b86372409c84af05c6374c6de93612606034e6e5863308e101ce002801305c23492035c39f000e36dc6e38237000a03ec0098d2500c201ac037c49f000a001c6db80fb0026349400782bf02f101ae1cf80071b6e371c11b800501f6004c69281991b76046c6e182dd1b92010c09c84a922de1d5c00890d3058100a6319847a800f009c01481892ed201ac0038dc280d7004c6928027005206240c7800502365d9a003c013004e00a40c4800506d25dac08e400580d6372c0da80050a4a37f46e8400580d6372c0098d2500e600146df82dd036a001c6db82371b8e00a41188db9013a01bc11c8dd1209e375437a92c91b820d0c21b817f0eae1d7c86987cf21fa0dd4b8e8633063e36f484f848c800f034c0358dcb00de01cc0028dbf0686004c69282dd004e00a40c7839f02fe1d5c869918b05820b146e080070c66027cb0e80f91b9a37241b080ed1ba905fe0098d2500e600146df82dd02fd06d6069806b1b9601bc03980051b7e0d0c0098d2505ba10dc01481b51b82027c6e48043095204e48b7875f01321f3c6e6851f01f20d849588dd4836b034c03980051b7e0d0c0098d2505ba10dc030809722121d6c0bfcdc90273010c254973481a737240098d250086035c0358dcb00e600146df82dd0a1612a4b9a8dcd0eae0a94b0e4075836e0622035c46d00e600146df83430026349416e843700525c0413f849d0a1a37543a1863300ea370404f836101f201ac6db80d311520184422910922de47643ab911f000e02040b882c081a708dc09c8dc680eb00146df80131a4a01cc16e83430a1a10dc24e87430c665c046ea846d04fe009c13d80751b8e0d9c06981391b6e486c04e80a11b72373411a8229088e37446dd97632b560ae435287c1101e0c040ef84d4827308e48f78dd081a700146df827b012e14340098d25093a01cc1a182dd086e01840138029108a44248ec8757223e0204160819102e2034a03ac0051b7e09ec04b850d0026349424e807306860b7421b8061004e00a403a884522121d5c88f8081058206441d280d3831236da03ac0131a4a127403980051b7e0d0c16e8437004e00a411b8db700ea0b0486987571ace020203ac2371b6e0e7cb70400580e610dc0098d2500c2001419f836506ba0d8c6ea8dc11b8e025c28886f501a6372c24e81b51b7a21b403a86330dba1b6c39c86a91ba23734b7186e91b9101d6039800506ca37540698dcb06ee374c03a86a081a701d4002835d1b820d946ea80131a4a04e43298dc92526034c6e64075800a0d946ea80730dea14441ae8dc1012e0d8c6e3833f01d201b421b80131a4a009c014848f036a36f414181bd02fe372c03a8dd3041637441a486330596063c6db82372f11082e0098d2500c2009c11d8495108a00ec40a83e082ff123c2888437002634941058633278a05fc00997611a49082e15782ba837b004c6928073000a0cfc1ae8dc1012e0ba46e98075037a372a03ac0131a4a194c03a83491ba106f66e480131a4a01cc6e28437000a0cfc1b28dd506ba370424781b51b7a144407b806108da110c26081bd278a0b6c1da8dbb1b6e0d7c88184750af64fdc6e841bd802634940308027005218cc43981bd22060d7c6db41b580820b8c19083a300f904e66e980730026349400280f7027212bc6e4417faeba45ba002c06d00e60da40098d250052082c6e988cb05d212d407c828f0762372c1bb8dd5078614a429182d51ba237341cf83552eb215ec0bf8e31000a20243b081b4851f004c6928dd3096a01cc37b82e9051e372c2418aca851f18cc0098d2500e61bdc174843706ee375429186e11b9a45d440387cf2cc20dec6e0831f1d51082e03980131a4a00a41058dcb0a1a0a3c319864d0ca2191c6ea83470dea0abc15d82e31b7a371443690db27c20ed436e86db1b8e0ebc6db86a50e721c5411b8dd12296373429085bf22e10aee0098d252ec206d2157c0131a4a1d5c3ff9718851f082c6e5807306d2004c6928029260636f402082e3036a1d7c3e7974d059e0f0c4ca420b8ca60a3a0dac49d2e6903b625496cf23961114b9a86c90eae1fbc26840d38d52145c02184a92d9e4d9430c869e80eb372425b8dcf091e004c6928dfd0c89004e06986330026082c6e14013836a034c31980ed1b9601d46ea80131ba6232c03480290a1a126c37b82c306ca03e429182af1b9a206422396ac836b004c6e981191b8603b46e5849b0a1a034c31997251032440c2388dc881a703b46e580131ba6232c0da8dbf0576) (q (ReplayFast.packedGroup 6 0x208415782bf04160e2c20482d50b0e150415c9093263e5074814887f110e05dc0ba85d50bee17ec3ec83a906a20fe44c4805f08c605343bd91250f260bf40f183e485ab082c147c3f91771082e0de827b055e0afc419882110921c5c16a820b051e2d546158cd10a860b6ca338c9308be158416f8cd70c460e6c5dc42df8e121c34185817f28c20fd216dc8210fa604ec2b08bb9070a21fc30d839c851f208410581bd0e1a161c2a09093051e2d64ab08b36851f15042c38821051e20cc13d81bd0e1a0b6c16282df0baa33a42fb927b17810b7e2c39093110e20942a087170e1a50742bf83a110fe17dca218ce885b715046168c230baa16d4264945e841709ec386870b05b60a3c2c3854103be308c1058c350bee49ec5c442d5837a09ec15782bf0e1a1c2c16a82db0e1a1c2c0ef89cd0ea22e2216dc1df18550b5638b82d513c6334484d8bb885ab06f4aa5909304f60b542ea96750ea22f0216ac541110e209438b870d0afe05c44f2944313990afe5a782bf19620b6c613870d05aa10141f7830b1976557465e42db88120b56a4d93b8857f1c3438581df2b310aee1fc8bac857310241c581710b1e4c7a157c3ff175a0abc1ff81bd0e1a2ee45d285870a82424c15c8bc10baa0feca218b8885730c7c10583fb061a2e22157c82107fe0a965dc828f175909ee396827b05710a3e2c3947a84f71cb41578c05037a0a9489a8889106620844478bff04f62fec2c3947b17f20a3c60482bf18150a3e3968bff17f61504105828f28bd09ee39682af180a06f415291351112218c48e8bff003a1c24386870b0576159c4e5858f0ad605740aa8b7b07f22fb41628c0905aa0bcc18392650072132413d42d587ea0fbc0f98405285a300a162c93106161b1c1f7840520510b06b3983370d8e235a15dc72d18161cb480a82af180a06f41529135111e0afc15d8c08857f55c41b4886085771cb45f79015037a2ffc16286c70eaa17542978c0304162fe2157c72d0e160abc5f78c0b05760afc160852f17f10b16396870924e20b0e5f683f916f50b062b296a50b510afe15d82af0e5a2fbc0de82a5226a22244108bff17f641dc6a88bf885771cb415ccb2907fe2dea157c70926850a963968c0b0d1e2ac2147cc03099251aa105c70b2c224a0c0f6820a84ff0fec5c4427b8902115a0decbd50e161c340de83f91876077e94081df2aed082e6ff85ee83bf35e44a641bd8e5a303c5ea83850e1606f444487d30e12082c67e81df0ad6159409d8159073a54842d441df841633f45ea8cef037a2224410870b19ba077c38b8cc1213641d44c489f102760ffc5b3826b254a2434a77420b9a1e33bc66e8717037a2f5438581df111220841ff868116ce082c660909b20ea26244f8845f027609ac9528ca484172f543858cdd0e5a303c1ff8b6719de151438b81bd110e0e143a385f71a1622243e987090ad604ec0aa815907f20e740c589f11876186c0b892710c923b520efc5870b16163c6608c6d0ace27c20deccdd0e5a303c38581bd203a160c2c3908b198106f681189f0836b093c2f7417f86161b0a0b9c4df0d8505b606180e320f20c5a076c7110e120f2a06bc50f04762112069c053244501be2d88c9080d7043490e40278cfa4b7c6378c8280271b9437685230d85004604d80bd23e9001e26c9248800b009c1cf80d71b7e001c6db8011000a004c43c8dbd2e2a4df2009c027073e035c6df80071b6e004c692806f1b76066400880d9000a03ec6e1834100d637046e590190c661ef2013c01300de001408e80d71b7e00440038db7000a05cc6e380271b825c546de828302d9009e0b98dc701ae36fc06980071b6e004c692806f1b76066400280fb004e0a2c0768db9232e00ec0208dbd065a0aaa0b9c00501ae36fc06980071b6e004c692806f1b76066400880d901aa03ec1a9885b1baa01e43ab8965274903b697a80b52559035e6e28011069e371c1a18ea481a700440698dbf06860d3c35a40d380de36ec00880d90026349406b8dc7068a370c16d80d281af004406c80ec80df0044002811b1b860d146e383411b820d1c6ea83431b7e03640038db7002634940358dcb00de1d5cbc2857b0d2a3742037c0050236370c0358dcb00220d146e383431b7e5d2cbbd406b80220d146e383411b820d1c6ea83431b7e5c4c817401180225bc4009806b023a0012035c0110a1a372c06b80071b6e001407d80e501c603740098d25023614446dd8dd500d606646df8dc50856371c33590f91ba6192c81f406b8a1a372c0098d250a1e14446e88dd50cbe0d22008c01100d636fc03780edae26001c6db800501f6038c0098d25059a0b4c8518dbd05c60b9c6e18dd30236194c6dd8dcb02e621ea037c011000e36dc0098d2501da01ba035c011002634940038db700d603b66e281991c7901ae035806f8022001c6db800501f6004c692806f1b8603b43ae875f2dea1e943e78dbb06e608ac201911a81db001407d8013078901beba4801080d7004400987c28023001c6db800501f6004c69280611b8e08dc0088dc3023636ec0cc806b1b7e0e94037406b8022370c0358dc701a7004c6928005000e36dc08d8dbb033208dc07d80612c463704bb6875b11d1004603580131a4a004417182dd01da36f41418dbe8023001407d80131a4a01840038db71b8e08dc00888450eae) (ReplayFast.packedGroup 6 0xd76347932d22760bba1a8c45f0c3d0d26303951e85cf1bf42af42e19d52553a16fc035004a057a145c28b0286051c515428b94c605045d941df9aba077c2c98cac80db02840368365291109eeb3f8cb88403028429092ec83d3018c0338e3483bf357466d40278792009c0ef827b05ce07a414583570232434401182cf0e5a0f341c682df040208f41af428b83d20f2421f823d05be0a2c81541e987220f3439681df004e09ec17383c92bd20ddc0f482e084f70d740efc27b042a009c1a88175087e08640ef85a502ba0d2213dc12904f60f22013c02702520f241bc827b84020e341e6872d04f50de601383c9042a086421f835706f2008c01282cf0e5a0f3416f80f50a0e13a21bcc027042a10fc10c81df06930f241ab82db2bd20de41c080e106910de6050806d1bce1cb4164959b28f2113431486630562515c19d435180a60ddc10a906f087d009e013835106ef0f241ba843f023209ec868872d004208041c683cc86eb08f49f64351804e0f24af4835106bf46e41124027804e0d7616d83558ad61692013c2db0ad2077c1cf83552cea009c113823d06ba0b9617289ee86bb36b47708ffb1d06402c7978121020a4c2a013c3c9004e0e34145c6d9079a0d74145872d059d009e1aa95e920560e441e686290e5a58742638323201657c40134355849243fa1a8c23d06930b8439683cd05bf0e34aee41df879257a40ef83cd0e5a0b7c11e82e085cf248c1738e330346351a173c19d032e34f2172d54b13ad0b8698686d9205600cc01a82cf2b1a03dc35f84f085bf57a41e4843f06ae4c3416786d9006600dc81580f500265a6427841df83be123c05083c900da0b6c1c7838d072240ac10080f301c203d41138249047a081421f82cf08f20e04319864d063e0b7c7af84e9007602f427992a524f243dc2d281752cea0b846f8931b1abd0b8645888a11a610b7e01290d11a960c7c102848f098216942b582191ec60b7c9d382e11bd63c747888e951e2a040c1a98d5885c306640828ebd04ba436423842df9a5636346c58d97009213ec1a98f8c83bf0f2403682db2bd2077c1c683912056080407980e101ea08f421f83810d4616a416f802526da44cc31742df81423d7ca6f84e885b71c2c38983cc858b563435f42bfa91a17f4a64428f9dd236d40ca8e8a84f74c3436c820103fe00cc07982ce83bf1a8439681bdaba20f320d4cdad1b621ce46ce41a789964a9c2dc4175a726355a020c70b0e1a06f40ba8041034e09ec0d4831f03be52ca0d4c1a90b06163c84592ee84f7069c385870d0082077c0ba81bd04f62d6414785830b1e422c4dc428f8e1a06a213dc1a70e161c340208175037a559c8498275037a1c2c38681750082077cab39093110e40944448863058a33a4675870b0e1a077ca32801d0e2e1c2494c86cb080a0fbc17983072a7e339473991f52bd61a649fd42758a8a55820d4c5d50a8a556a0d3cbb90e161c3402081df19a205d40de8717035222244438863034e10141f794c105e60c2c66b8cd90d9640e46a88c928353559c39a41a7808206f481287170e7a1b1c1ff8b551262335c94c8cd8808301040bbc28f185501060ba827b037a1c5c385863302ee0afc4e681710b1e408c44488910fa61e442b593fb0276123c0d381a9171204141c283ad073a4c7c1a7827505b2010447342bf82ea1c2c157c56727f5082e27386bc82ef05d413d81bd0e16102415c81772cce422c2c1941d0baa0fe45e0417784f606f420481750e1605dc105941c82ef05d438581770417160c84583f917b905de0ba85d10e16171c0de827b02ee0ae4204838b0e2e424c81488870d8e1f641fc83a9056a082c2b389be84171a8c41c417788120e2c38b870b2ace424c98e9029283a22242bb86c70ba21f8443f8fd503ba0fe415f417584161c2c386817503be05dc15742bf87ca0bcc353896b179d0abe16f8c308417082c0ba81bd0e5a1c340bb8cb719ca523c2ea9093283a0abc9e74177a8fe082c0ba827b037a0b9416d82bf15d61c2c38681df057e2aec1fd817715290afe0de827b041605d417282db0e1a1c2c15f82e103be0ba434c82e685d330c41fd8b5c85cf1c2c38681bd04f6082c0ba82e505b60b840ef82bf0cde44d4adf8887204a22244108b37183e30dc61390772d52308c9448c3485b716b42f382da85cb0c8c2c38699196d0b6e3379135110e40942ea90972746151441286510e2e18cc60082db0afa15fc2d084bd0a360e947bb96931aed0b86a5982bf837a19bc89a8887104a1c3438593230ca2082c0ba827b0e5a1c5c0bb81df1262179c15786990646168416d8ce919d6506c3658405057e4abc1f842db8a8a1754a0e857f074a3de2157ccb72ac633920bbc1bd0cde44d444387d9204a082c0ba827b0e2e0abc1c5840902ee4c7c9dc857b05b60b7e1fc8bca85b7193c34c85a11fd610bc7e642af837a19bc89a88891042082c0ba8c2718621a6460f90771aa2308a105cae5051e30ac0ba8cd304f61cb438682af041610141f883ef255e588c15f890d18b20c8c2d0869305ab3dec1d28ee2857f1c3438593230d320c8c2d08f7d074a3b92157c28f185605d466981bd19b21b2c66b802b2a81082e0ba8cd3037a40a4486832282eb1c5c0ba88890e661a2457287170e6a161c56e4177875615c4846417584f606f410287170fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a14804810306a62262599d01b0ad51f9622187e485cb382c78692511cc5077e0ef82e495ab15cc2b88fac83030a0c02a90d515c9021614189a1010a2b544d7828300aa01a49e282cf03020ac407492772c492b5604289a115aa4f1414195b107aa2c8eaf4962495ab021457247e580ce146c8824419846610641f187e50f2a0792042c28315aa4f146b88055010a44b4b18408593422b549e28b23010a48b459982530e992cce4d08ad500aa0a0c59182b12b1a18646b88085245a15e42478b3323463a4c7178e991d363a7c74b810f009a110c2ad853b24fa11a2599ceaf021e2ccc3fb88190a763b12599cebd1d763afc719804d08865822591c28315aa56c46b889a1140b46345024ad580aa2b5258ed40906711d463a88103021a375a3a8d5550a6a206440d91030f4a11dc3a88ecf1bba490c76c4b0b8e2a2c062a9855100712bb67ee86f51f312b9614189ae95bf3b546f08e911c723b9c8648edc95ab0a0c86a4495a67a125427d8dde9343015486880e326060a0c4d086578c9a195cb1249a1934215e456a49a1ac42015486880e326060a0c4d082b095ab015486880e326060a0c32c9624833708ac0cd817895a302643cd4899808a2262564d2511cc122367578f951de23e5c4468f9a8ea33c2c77987511c112b062c38ae495730a0c63d82b094cf142c06d453b8a221bd429d49fb8a3627ea520c2372d7928b618f9128940b070c21f43b583720ed4b1049e1a6b618ba173c82105cd277e399888910c61a9c19086ae93b31c6c96a49d782fe148c93849c780b20ac24d8c3691ac126ae1fe83f9145926a680f8d0c934f185c18486be934b0c2c19c49a38bae341a4d0c69918f5234e29188d290bb043c253885c933b496c9184995813e4f9a4c7c095233d1d2e2b8874a819f142c08680cf219d262612383e9131d26165ea85d5177125d6a6a8cfc92cb13d43564957845e08e474e407380e6022a4a6c06900a659a24a2ce8920023cd471684fb23e524f620083ff140924e614f82a11645249e0a8821c924b0a2c4d081491389248e288942a923b03ac27285cb0b9a413c38786c491d303cc070838080f300fc082819f00f1239e04b834122111a0e2ca8c6a8cfb1a0c33e48df8fa2462471848dd861625aa46dc4a30cd9235e2a7815e91ab56d42b248c9849207fa463c1170ee922a638d867f0e65229e2fe8728913b148c2744141934a27845338141176d226627b850b22c1050e44c967d028605045da489993be268c0a489c6912f03fc05548959d863a8430e8eba9123164c644434f869e0d2c7ad487d88022a2243dc70d0e261f2a43cd40707f21004520486f82625a02436c409211921865a383ff1735216e0a9815b00711d46114875086cb0e441b244ef845213ba21bc043086d20fe28c9258885b04342164839821a5b0a41bc49b1289207626d96a69027025cb2f4811820e595a401c51123391e4601987908fcf0b7497d47d18a2634ca3e6c4f5209914ce28685328f930cbc5ab40d3838a034a2bac0a10ae901d611f80748f8b06b483447c38c26592a3dec0fd2c6d1ee601e8eea8f6f148c4ba4197832e46f23dac56f23691ece1ea91688763086c1d843b3842a0eca101c24504051eae03496048f3b0e44aca479b8216491a3c8c0212b411c8e3918c008f171c644094789871e539a3bcc0b30a0d1dce35e86c30a4e24e23b7c05b21211d4607f921e8e9708c4b27474986662c723a1c51509ea3d1cab791208e0f049cadb40b587d6038407195cd1e8604a405a46fd8b864142379c3610d7249b2377c19b22191bae37584992da11bae7f984a50966367a374c15d02aa3e22169c36305a51b9e2fa86012a291b7e1b486a68db70fb4a2795108d6f03b431746b5896e3bf2355c80908e10a56164829481bf1b3406f944087170e2c39546a9a68a1cc2353d2d30e651a7e36687de8ceb124433a46958b2245ea33ac5f50cea18fa341c6831a361b5468f46838d961b3468c467d9a3a348c3648d208cd73c7476281991b2d19a61c68135249d199e117822d1135198e36186bd06c21bb232acefb26b5194e33d953a8ca30c4c14a46459e023a9c0cc8d6e8c87132c41b86ac8c470fe459f461b8a1a14da2e7c04908ca589c05445c18be61bec99c86be8b7303b433245a79c9e3bfc6fb8ea31eaa13dc4bd4397a13a0e5a2d1c6830d02321a22ec45d18aa116c646457d87f22b022bbc15d2a0d074e2a0871d03a5157e11582588a2f06848e944ef833e475a0b6c60902e60a3448f828500b20cc40b644d58c9a579a269ce751cc638dc6a18e47279a395224ad33d1da1122e245849515a9128e9128484893f2e745ca845f172d1256568848b08b22b22245cac315a1121e4ce8487028605244e0448793b205045d744798d9654fa239c5190ade11d4231d68f0b2d0346400875908ea034403d4451a07a130221bc4ad1b4e44743f64417834242cc85e91d287cb048c3be43e18a2a4b3a1e2c05b00b2088a17bc2f729d10f0e8d295ab07dd0ede09481fc876704a411e81fc8763044c1d6c05701890eae33686690d8e19bc7ba43a587f20ffc5a08b3520c22cca1d1d5db1a210e860f9938d25f2088218dc037062a0c6c1b08d7e86f71a043ef408d80aa02321bcc30b06750dde42487d3130a18821b2d4870db2106c097930d07a50d7e0c1838d2871) (ReplayFast.packedGroup 6 0x14ea0bcc181011a070c894831f24623f0206cc181011a05e406c81c3038a3f3206cc17903024d2404680d91c4a073c70840d982f2036403780550302022c071930300d2023406e828300e62ae4323872d03220e7c07d88c701260bb47228f2d02421444876823704723c8424a8f2a85db05e406c806300aa06049a4828300e60234045806f03220e7c07d822b05ca39fc73b851109f60124516916085cb08ac049812112f643b42888ae482f3036403780550302022c0719303011a0a0c0398ab90c6606441cf80fb208e231c9a482e5076a0efc2488471107e2014403905b108205e40e181c51c2905e6337863303220e7c0028121110205e46f982370dea0bb444d8c82877f0ed40c09349011a38840e78e0e876b0a0c0c0805500e60234463808b01f6038c981863300de0364286806901ba2ae4323872d03220e7c049834d076a07140e783bf1c860484876823704723c7c793849587762c2ca8943bf8a1a08ac87681211cd50ed62868191073e3c9411590ed024239e40e18fc4869b11c40bb88010c321d948d3831f24610b9602a82e5038a3edc7868e0b1f4e08ac04984910fc90b960c8839f0562186417280051bd2381c1a6888085cb143404981771e12397c11596be82ef13ec0248491088611c4b43846681b3060404680d9039e411c463843f00d201540c0808b01c64c0c06e828300e62ae4323872d0ea1036606c805503020a0c03988c7011a1d340e18ebe81b301540c0828300e6411c463963080df01540c0808d050601cc1cf9047118e4d240379129063e03640bb83bf258e06ec7f583451f5505de0bb83471c4e40147969251038a39fa0bbcfab1e1638240e28ac881b30604823806f13f6015404580e3260601a406e828300e62ae432391290e5a039407093490b060ed406c940914820b945a08f5f09ce17a40bb8353068e3e820bbc177200d0efe76d83471d690ed62c18181208e01bc02a808b01c64c0c03480dd050601cc55c864722521cb49a480d914820b945a083bf1db60d4c76442e5850601540c080730116038c981872d118e023496390db07762ba40ea40d981ba0e345a0406fa252035402a81810116038c981808d050601cc3198191073e231c1da806f01b20b9479981c51c920484794834d02f10b960c09349011a0154045828300e60c7c07193030c660b940e181c51fb90b961cf82e524a22204711834d8d561e3a172c0051cf6267423840d981b203540c88b1c80df0ed402a81810116038c981808d050601cc06a863303220e7c0378573093227e2037c347076a01a402a81810116038c981808d01ba0a0c0398ab9069a0c7c323872d073e03940709047118e4d2424a83bb161622341728ae9148214041f585f100dd223602a818101160374141806901c64c0c04680731572191c396966307762c2c86d8347076a05ac3198191073e03940709047118e4d240e282250a0e4084add8a4107b217c4591812111192c8e72f8e65092220fa24ac34706a638147838fa324a2071472e43b58302023482383b506a60d1c24a8b23258e06ec7d14b2380aa060404580e3260601a406e828300e62ae4323872d208e3adc7588751acc6406c2d04495876a0d1c1a980550302022c0719303011a0374141807315720d3418f80d90c8e1cb43198191208e231c9a4858316463ac486d83bb093207544a68ae90882290424a83eb0ea12c8e1a3835301aa06040468191208e231c9a492c7035a38147838e5d008a34fa1dac181208e2c8c75c83b51f3d2c8e0c0808d063e03641a28b3f16464b1c1da8fbe96472c8c02a81810116038c981808d050601cc55c86470e5a03ec46393491bc63b3424c90db077607545748edf092a55549218ed6967f06ec0e78ec496473b949638fee869b0c7c02a8181011a0a0c039839f208e231c9a48b23069a2cfc5ce83b503763f721a6cbb1069a0d1c7818dfb1f0e49440e28e5697632ec41a08f911c023c140e292511cb12ec67db8e0d1e1e07149288e66973b06048238b3f17392c8e02a81810116038c981828300e618cc0468191208e2c8c59f8b57173b3ab41a08eb896af01540c0808b01c64c0c323828300e61cb406e8069168f0efc5a0c71520360c8a59fc181208e0d4c1a683471d564b1c7c14b2381b2035458ec39f0ae605f43c78809093211ea4fdc9fb1f5e0d347c249fb86820d1c7c749f993f605f241fc2390af627e441f4ae981421c54229894c8b7f16fc29095ba95cb3fe427d8e2695ab3ca427d8df294831af458e4181810a015414190d50301281604e903316160eda4d0c51100c602541188125124643b40868f0a830306044d082832b6235c45024085830226840e1808502d60a0c57293c52b622c8a43ccef91f923c6c70c823110f101be7d58fa71f663ec477a84f500dd21e6024820911611b7628d847a85db14441a386f50db9060614181812b1a4c349e28055059e038c86882b112d6064419f80f701e60e7cad88d71010a05ac14b82b500e20f5436886d9087e2c8c70e866f0af217bc43c82ed148205dc7c98fbb1d163fc48038097021e048411b85730a1a43c20bbc57102ed290637a8ad50bae335a176ca410cfa1e2c398888f0f761bd47d58fa31f660bb439c857b15d129067db8fef1d0e3e44806810f0242143c5204b358a1613dc29a8bb101552266715900f1fda)) (q (ReplayFast.packedGroup 6 0x10045298bf118ae2f2464283ff16921f54997813b190215ac389854b09fa31825f8cbc907fe2d2496d845f1aa2312a567c5f526522b3a27ec93106164a1c37086e323fe077426484fd18b52fbe36389a097cf064ca824be58d8e1b343658bf112622fca5e4c2a1159d2ede62e85d518b12ec60608220973b307c1fc8b9a81df1b2c07745a398ea168c6424b858e6644d438f8bf696af1b8437180f894a329442008ba0968f211c42f953e96831514a4e48fb852e23ea59fc1eb15c92cce59984f709ea383a599cfc309f6384a3eec7dd04452cc62d4856c81fb386401e80fd23412c4e4c994cd18ed236e387871311b528761238bc8940f281c20084031625281e50e83ff140d1aae33b86ab253e0a8424f4b23958e55243558c64803b00745994995803a26520c0c01d03012c2e00e8b0a96030074580476f803a1dba42dc01d10b5247600e891c8dd3007437446db803a1b6a2bbc01d0aed080600e8200802300740084b1d803a5a8a584c01d2b352bf600e927695d300745f24585803a1612572c01d2c052b7e00e8f40959b00748fa4269803a09a2564c01d24012ae600e8f5e949b0074a884a41803a546251fc01d17cd28b600e9186942b00749644a05803a46424fdc01d1d9503e600e80f88073007401c49f9803a406a4d7c86310a9268641c9270933b2e7c2008a4c924f1a0449349858e020d424bdd4b12819253630795f48f6703cc07083810f6525164a283fb07f22c4a4a2cb2d07fe2e1219dc0c1067503be3a780ef0df1250e0199530924f52c4a2249038616534c0bf48a5803a07cc99384e72a31226602b856a8197032c02c828c911b240cabb488191020facb08488189be05cc360860f23dd21ee94188a30e1e137c0b9922f0b9521e600e8b01228200e2420c8390e2920fe1ca815e907300748af48378eae4e22403c1ef124d1f9600e93eb25020c1c58047ddabbe0892193c01d01362f940b342fb87d607fa023c047064e09dc0538a3f05f51236396848c8ee7049c0c44751ab2606223a6c44308c91b9e1eb843e85b30af433d87dc84c3394469d82d91c99096e13080cd04b51aae33b8d408d23143423a46878cf21a1a345c69d12fd1a1e38d86c90d4d19a6066807a8cc34e8438792828cb317fc373465785c635d230fc5f50ce2187a2f8c26d114917a618983f48b4f152c8104579a47204bc957824511d5125650a8401163d11ee38a83ed2c9110c635e86c306c25922216d111106e36aa1e0c60d050618aa1dfcb550b0e2d3a176c05301150b96a6594ea833729c453485d514f9060604e941280d306040c886590cc2197c03785791b124d240cd82c9059601a408c838101160c7c010805301b20b940dd81cb090a03d428f852505da106c11281fb10f22b7a1dac98517810bb61e6838d0d7a57ea172c31f030212142bc81910cc2197c28f852505ca25140ea83c10ada0c8c7f68f311c563ff474284fb047622aa172c1b3086209ac1e682db0cd215a47468adf0646018c44c406983360b2c1cf93490302197c03785791b1201a417283c105da045c8c681cb0482022c00f80d901f214242928fe31f3a38647388fdb1d860ed47ef83470126048411c857122310bb60cd82c90cb21984176819b05ca4d240c0857900de0f041cf83bf085a3e7470c8e711d863c6c1949250885b414c2d343bf9b1203621dac103021e380a172c19b0596060432c86610cbe01bc2bc82e4869b38641078f1a85db014c4a680dd01150b969a48d8900d21ecc368843f01b206cc08b918d039615b41e6808b071a19a400f80f90a3e14943b98adf1d1a0c8c43d80631bea22620cdc48501ee0394b8b4181ae72008c1ea82cd01ee12120bcc3f91661036606c868718e631c43498afc81b30364641868b161103663488c730d0a2b32039cd0d28a232f2037c0550506060404580e3260601bc2bc89ae80df015414181810116038c9818657050601540c080730116038c981872d0c6603ec07280e101ba411c463934900d22ae4323806f01b22d5c0bc8067093214340cd82e505da3acc74b8ddb0dea024c41c8d73102a3b4cbb785f11d8e0eec58542ed893211c41a691031bb2206429d42e59bc60d3476b419b8a1a1264216857308f6440c40c853515aa14ec29a8f0909f637a20bcc0550302022c0719303050601cc55c80d916ae4d24823806f073e03ec46381791bba37bc7138e091c3e018c1158511094a14ec40c881521e62114007819a82f301540c0808b01c64c0c046828300e62ae406c8b57208e01bc46381791d9e129427d8e991db60b9404982ed0dea250c49142ed83223ad47d281ad09f622ac73042e582f2060482382ed045a0b9437a8eb5258e3e82176c0d900aa060404580e3260601a406e828300e62ae4323872d118e2d1c74c42e582f203640c09349045a0b9476792c71fc90b9625284fb0a0e31220bcc09301b2160c02a8181050601cc04690470116038c981872d00d22ae4323806f03220e7c07d88c700c605ac0bc8f2d1e163c8c28886f5094a13ec024853722e6268440b82371dda1d9479080a921b60eecb318205140a07520bcc05503024d241418073011a022c0378191073e03ec17281791cfe070c7e9417983024d2402a808b01f60a0c039839f011a0644037904705ca03641158063012614444228763102a05e473b8e61094a) (q (ReplayFast.packedGroup 6 0x2554a8695d50a0e016400e969b1a33030c07284f109fd20761c6881d1571337eb0e84fe992332444aa4985930a4b0a668c58712f532c64aa8cadad363246154801c991b4d246b746758bee19d49974c878bfa1b543944c85a4ce2eb2641c15928ca31f442d4b23aa1a5a6c5914c7fac3a130263ec393060e31ee1fa8a2f076d31e6204941a98ef152cad18fd498eb04ec2b6407780ee3642639c79103e654b2638c08f26d22634a9e4c6f8d3a3f6a5f3c9550c5e27760ae815515f924965d6897b17490a2e492828b13b919d614b833a8b7304345f341f58d9219d2016c02d03e90d5e1ab85b88fcb4cfc3f2453b821e14ea06fc72101bd179628785e498b7043462d434b821a0d2a17dc24705f51e4601a879090df0ef443745778ac615da632c06121bd3186285958290af018442b42bf8daa0afa62ec0632b8d248e1a3892281bf1a1406f43e583460f92035c22f00d5179611785e498b71434b0a434b845e0972140c34b05011df60d1877c87b719fc1ed4b1daa2e2c722c2d5170b090cee19d957528bd2e5e96e8bce953f3f242488fd091b71c2c46d4169953e13ac07a8169172d2fbe89a80ef111d2e1e05e805c9227244c01c417982f22c541fd8b8682f30ffc0bc4b07861a2c1c24d42e9861a0ba250dc611090215449f7492181c22482501cbef1436280a5ffcbff17f5315e58c8c558806289250dc3fb1435314e200948a98a3100451a4c4b80b615b2624c9f9113e057c00e4bff8b0e2ffa623d569198131160fb8c450b961c4c6bc4c4583ee17320fac03500421614520830303ea03e2547d48f196d27d6a178ce693e72a3c4f983ff13e92a3e2008403151d310e89192a2964b2c941fd8b7787f22c3a592cb2507fe2dda61ec05b007130162c98a5c980730ac2c789cc97df100c1fe8b10944f2fbc19b4a119422289a341c58321161a0a24dcb1f07f62e3a1d3c3a70936129c6cf4bf5abee10a224ac49517ea100c5154c01824e45525fcc05900b60892134c26904492fde13d867917c92fd61ff849496370e349544a2796360fec2018b8b061a289a508c3ff07f2100459c830d14212f96b3d8cbc960f0ffc1fc8495061a2cf2382c735111220843e9870507392bc694c8b070e79168e2d18af10d1e19fc6804ac1a29a1b622bec57d155518b65608adc810b021431645a3a9f6168a565cbe50cde57ac46586290e1e1c245654bf382aa15aa5f0c58719250b1698682c496e72bf4314442396e60ffc5f042cf859e03b20c1c3d50846060c1e44bf1a8e629725f7d48506712f96337863083af075c46381d4979357ac9e386290c1a216a4bac97519c92e5e7ea8521153d248613281ed12412a7e2a58fa895232a7c1fc83ff15212a7e54f83fb151d2abe1fc8aae85c30e3420d830d05c10f2e070952a85c3521c36c944b05c1061639683cb079a0b2c0c290128b4f41c418685a6970b152c38a4b49a372141a213c9f91611021604284c2884b109421380f8879f0f2c1e7842524352c8e2b28b138a9a216c2b645038a4a179c2f782490b9902ce28185c701662c020dec38d0379271e19b89c706712b2e3b7856a958b557c66e4ac38ba23f546164a5187f230c2527c52906b603e2503c38d08365134a4345a38b4626c6344868115e9267666c858f13d916e6396835906b616e20dec1bd07e1249e1c683f12ba20f4a48ad27902aa00e2489c15500391e7609383ce8d571e74adc461f884603e22d1ccf90d1e2bba22ec0d908b913f61868a0688bb1174430448b880a170222ec45d14a213f46318b85111e117424580ef0b2b293c2008bce8917318c22e84fd170a223c3a78b9d091616544ce830b257224c446c86c70dc21b8c8ff9449159213741b483ef0db60fca2cacb9d0616318c22e84fd170a223c3a785951262236416086c728921f7c2308369080a17444d283ef07e6521402c8393072a038443c81fc8b2b2e7427e8c63170a11744ce848b911e1d3c44488490d9a4fcc4d8944888bb13f45c2888f0e9e221c6318719173a244c22e848b0b2a31fc2fb8ba1070a1d1c29f93fa8b2b1c642d18c79174217d48d68aca8917117424585830b2a05642b6448b88ba2e7427e8c630916168c24f826b02b24e345db955d18cd127e35183d70b523f6a245c45d173a13f4631869b170a223c3a78913091641f423085d127c62eda245cb8506165604245826b02b24c649c6821f044a2edc0f780bb17de1182245c08f07ae36547c5809718ca04244439025111e2164444884928821b342fa93f30c3e50542878729009e1044207916e88bb13f45c2888918c62e742458c5528a231544318849251e1174a2f80c10992127c63c85a318fe4cbc93282972955127e8979269052e0de463f448b89fa2e1444788891092318c5ce848b1aa2127c2d180ef28a5127e5918ac50d563142245cb9d09fa318c5c28889111e1d3c424848b0b4624546a8849e922b2e5c562943d18a5127e424928f1586311ca1e849e8b4723642d1448b90921c645a48369122a2c4c6a889270d56122a5a4d4490d9a249a48ac30b1afa238414b912f1229249e6a8891598a2249c622491387b22fd4489891517ca51243ef8461068a043c9c84acf959216122d1c30b126256042d14a539262168e37086e31592562c07c44fd973a31d42d18ba3190a2fdc5c2888910922b3c63e88330e3e) (ReplayFast.packedGroup 6 0x840ae87dc956b2fac5e749e1a5e62782557d44b0791280e31786312c2e03b20b4c169251524f649e8a02852b0e3c14a45798af2553a548c30d174d265e20d95c0923357441e987090c5d162e2c58cdc922f2fc41fe8d9a8ca71cb41c6841b290e4f7c38a864d0b8a1af2161c3d5132d01ce329807317ce2a42039c073058601cc1468a910b46302c48b8c13181e0d2438c8c070d9a1a9c1b4833718120bcc4ec491780e60a343298a91162e302c1ec85a30e6e22244438863204a302460795252a02506c3658369068a08ec93983370826043c28782f30fd21ac406d891709962462548c28d00e6194c1868b2480e701cc548857d156a0d245574a91956e194c0398a91051a168c38f8733110e409431793ab06921c44306860b28ca31441b4833d066e02ec1798acd080a2bcc57889d9160931463538af32a4a1b245824ab780e62bd255acab507f22a8a55acab70a5e2ad2557caa715764ffc5574a918ca60a34186807315212e9eae48a848d5f0fe460140738ca60a340398ba70d5e2f9e9928be695fb160c94b46af87fe0c34ac242bf87f230da039cba7070a1c7c57e828d00e64cb4444862f0be6181c15f871f1b5236f215fc28d15fa314403985a3057e0d2467a8c88857f1c7c996888910c63324353836919760cdc42982f3191640e46594073851a2bf43578ba7070a1c7c2d18ca100e60d246788ccb196a331c26582bd057e343a678cd0719d651c468046af98a218bc30385f319e2168c38f8731111e21644448863051a36fc3578cc905e6520c3534dbf8b461c7c3988889174e0e1431785f310fe181c57e828d19e2150c6decce910a6339a67ac52f189d33c61468ba715fa168c38f873111120e1431785f30c0e21fc2d1871f0e62223c42c8cf10a8632f2678ccf519e6321c6784afd98a2194c992828d0f222c5c317860d15fa02ecafd4c51974e5724329828d06192fae1ff9138974f2e941468bcf174e26444868dbc974f168c38f8ba70e652c5e0f994750c5d2a1613f8b188ca7194c58b8653150a2f7e2008bd0974f223c42c93ab06922f7a542c71f0ca60a342d18a8913fe1ccc4478859275228c65428c871519194e518865308022dea518ca310ca7314c5d3828d0b461c7c3998401111e21649d48a770ca629d25d3c28d179e314c4298ba706922f325d3d3a9173e14bc5d34b1798a22dfa511cb170806288a5d9cbb316f52f7e5ef8c8717d536f65e88853179927f620089fc98a7287c5514bb3880228c250fc40113ed05a616f8168936b2ecc8448bc4932f265c2c9899998a6287a4cbc99908020ffc4cb4999936a100c4cc4dbb97fa331650783ff14492ff6201840116312b86325903d25091abe66486af17fa33143948ae09b73214c5954db7a61a52626dad5d91e9d1aa638e86a8898b19342624db19b462d926d7c4d901f10cae1b7832a968f2d1c9974dad9866214c61a4dab997225ec64e4da98a8621fa602c5931399266e602899a91ef132c47b4d47ac4659ca4d7c6991a8d23de47b89af0ca5214ea6e88530ca52b8e2a18ae28b1f266c2c78a689a374a2c68d4da7a8de32ea6d2c2d11a420f026d1c9b90b1e2d52316c62d15ed36861b786a69b3f03d40fd4d1599ae163c4f54c8f8046030a22bc457007129962978a54814b2d4c64780a514c9344e68a8d1300093556b4e805706f125c64b88e3f1aaa0654749484f8a0e015c06184ff01ca213a6a7cf331efa36c47728fb7279a3fba580cd4f07e1115e580845684171b0404f8839041600e26cec5f50c8114a6294866298ff31fc27f4d9b984e161c6154d9981e60c5c51746618ba21b1c3304bf78e6a2fdc3994d8b8c1e1afc81d86649b0f02ec3ee4d6b9b16361c6b54d8b9fca36642508fe69b1307648fc4d87895a124c6cd4ce399c615aa6c1d33f160217226bdccd91aa61b24a0a8d0a999f4a743104cc9999250cca1b431b8c2a0c6c6af4ccd81c603943764cc9999e3324666445789ce115a6bbc5d71a1511fe226847f0cc535d622b847f0902198a6b8d01118d5338e38796b113f105c60b88ce29ad7367424b8fea9ad319f47f04d6793ea5404a208cfe9ac303d433146c58a3e1b126acc5e71ab1357e26e86c29abb56bc2e44d5987463f626abc43d0441354e4fa8d049a731bdc66c4c938b1e324a69bc839002524fe050809b166624fa559c4dd23d112d6a86883889632acc25884b496072c0c69384971a2a001469b82091c7534de72184971c892b9e69b82d71a712ace25a84a50966369225ac4b5094e12a46d7487593662b9c55942d59fda0b5443a4d4faba20f2269ad05325d24a12690d62309aa25aa31ccf6d033a3a9a31bcd351a4118d631a86370c723f4a31acf690c6a3dca6a5cfc909f63862009c0130d7d351e829864b2509350e6d184911b51350608d95f28d831afc36080a1107112d67fe84b51b41195e32b93991ad20b747a446579ec2195c79f4bf581c603cc138432d865a53c2251d22520aa128a31ec63d02ed0d9e1b38bf4976f2edc636442d820a097a1d3c3a7085934ee69d84b5094e363269dcd9509523f22699d5911a6134be697939e9a63365424e8fd099c31b2c3648ce095cf05c45734d219a423f1266cccd91a1e17546754d2fa736353a694c0f72229349612781b501ee10a2690cd91092e3f3268fc15d2515347642987329a37)))) (q (q (ReplayFast.packedGroup 6 0xfe4992884915760a841bb942102760b04945856b0612153c6c389f892bf0b340138427119e257a213c2cd004e01cc52842cd859e44d44448849004e017418f807306f2109c4bd82cd130b44d444488630e32261489a888915e60a841bb813b0ad64a2c3898cd704ea33a24c2c5f7298646b41778af492f744d4443902519ee33e4a8085d127c625d2213c05d059e0de4013831f084e24a689a888910920eec166c2cd054224869978c9e877744d44448849054a0eea213c073193601cc1bc8cf719f2109cb379524884f44d444390251112218c38c8cf719f24a6436586b1080a40e4264888d19c90de66be8379283e026c05d84271592275c388883903de4a1a467d13511120a94acb48cd993252e456943bb997652e456e42cfa806009c02e82cf07761004466830b2d3a3554010802525161a2c388946d250d0b3e1678026919b0b1c6298401226a2224424943d14ed1a2e0bf89d709d10eee89a888f0e9e2224424840113ee0a84997912f0c4a1a2c22f8a5b14b20eec52b468b94c2298c52f83bb86160b02167c073080229ca166d135110e409438c8ad915ae233c46692992a4a4e1caae42c78e3227fca148a88854b21244c24027804e2f52105cd790bdd009e0398aa5058e009c5e78ba5226a22244248928804f2e9402e82c7124244d4447874f00e60a9499283bb06d20df421c8433084e0b3401386c70df22f42013c433084e10f421c837d134e009c19786bf2ce60b3a013d4bf04420894094815d1072082c35e8203004d0b365e8897b0d8e1b345518b8916f626444d38bcd08120b343078041205a3ef425d8db4884f0c2c48183f3115a148c59f43bba64a507c6be8337067a0c1418480bb13f2282c1dd86c70f6e11842e885c707690eee4fc8aa30d1618cc30784270e5a4924501871509c60ebc1dd80f904ca10fa345d30d0d3a1a2c6f283d523711a2e986868a9417588c5e8897b0d8e1b34501cbcd0082183c33686652492414c25b8a3e854b44d44448821054925ee3ef8b8908122dea490d135111224845d28849179e24a649485f710c60bbc5e84921a8061ec66be8369061644d4447874f0e322f4435382c10d9a2f32177c6cb12c90b1e0398bca80bb017455442b587fe100450c41db88be56244bd405d9406248455382c707fe2d2c1ff8a950f62168c1ff91351112212438c83f9054246b41bb86250be61c0409d845b251615ac3898a0b03b62cdc2b5870b266a4a2c2d19135111e1eec444883308361b64a4381eb061a249c0ee8313056a4c3400e82ef00e201740588b570d7a13242dd8b5894172d0c596827516891ec64f982a10b460ffc89a8889127a0ddc200838d0276282c945827514190b1e55385571242168c89a888f0f762224424871914060e7c0398b19150a2a8414f934127ba40dc2fc85fb17520dbc15b86d3227e0bc416384a900864e543d84a85954631542d191351112212438c829f27ba55ac81b85f3155e076c2d19135111221249ee829f07f62afc1b7913f179a2a1415a872d0836249a55fcb8f177a0e34b46827517892abe2d18b9f17421a8c396836f056e2afc89f41db8b3e076a553c5a3154d2a5e5d6845f1749280e0399546924301cc4908a0307fe2a92501ca030d0255f2501ca970d1e2da2490ca03155201cc5578af107fe2e94aa39135111221241ff8887104a55ac5bd8b9b18aa53f45ee8bb9137e0ae43918b8912422f02578c07315e22aba582c2a1163d24862a5892103e63572578d13511121f4c1728b191652518cae4813b251615ac5ac871304ea2d52557caa71553533c5b34aa780e6551c55483ff174a0ffc89a888910922a9c5d64aa980e644d44448849169e2d2c553c45f05ca18924c2c45f13092a0639983ff27f929d622f862494072a541ff8aa288472db449c912f084527761728625253e2f34682913511120ffc1bb855b16a1266e540840117b50e9e1d381cf153d24fe1ff8b5c923353145d749179a5e24fa3e5c1031669163e5ee84010b1d1e2e94b928b0d6f216c2d446af880229d213dc751079901ce9d5834904f601cc5f387ca8caf1abc5ee457d8e1e27742b540738afa10cc14687cb00e615f420d86b68afb15f40398439140515f613d87cb066e4cdc19e80bb12320a3498682f3122e46e42d1878b0b4a077c39886570af9246618395cb1599245e48b843300e6245c20d87cb051a1ada2bec8891552218c55394e90af9245e03983d504f6280c36847cb84f60a34548427b84f610cc039827b08360a3457886b7960a0cda13dcb1727560d24039827b14062c5c21c827ba7560d24039827b0d6e32ca13dc27b051a24f419e83370c5e1c3c38487cb01c60eb44aa46b786920e34a438db712310b0e36c9487261a2aba13dd3ab06922fac35b827b13360a340398be5058632cc1fe840113b62aec1ed8b9285870a3403982c308721e2c5fb888910c62f9413d833705e653a462846b780e62fac35b891697d74eac1a48b1700e62fac21c940319670e3436c930d1601322e11f827097d72c5c2d28bea98a32f3c2008a7697d72fac19e83371fd24c3432b8c5297d7168c39b888910c60a34039893d0db20bcc31785f3092a284ca74965b1a092c5e9d5834900e6500c35bc3d50db24c3435b4b058c5e1834ae04af1883624f20edc3d502b209aca5f95ed03b5162e2c58c6c956f) (q (ReplayFast.packedGroup 6 0x101405a83e90fbe21ec54e80391272184c26a8f508d670da40e1811c8b8335fc35986be877701740778ba702ca055c35d83bb01de01745d3816502ae170435dc0e3016e333400988071afe1ace18980388b83186434e8737110e03bc02e8165174e09fc15286c72bce1704a87903e8b83186415685c112fe073c7ab8f7b05ae3ed22e0ca9d08c22b7455889f5076a2b8ca4e4165974e0174077861907ae122c2e0869d0c4a02dc8418779044a07bc0b2462596ae0a922e0c2ad0b270b947a8448b91d2107c21f415782ae50d222ec6170c2a1c441f780110d7614121efc7371112223c410874f289226d41ff8b6287770a945ab83bb087e5a5427f43bbad2e40fa15cd56507fe26fc2c98bac854b1afc35e928d1b5d09fe26f93a1114631141ef41ed87fe09fa0edc4df2742076c5ab866283b7137c0f685ca80bb009c14b805d0b06076c15282b90df61ccc4448c7506ed0a960ed861913be0c7c07783f9054a0eec61189290d662b6a1ddc027052e0ae42fb83bb1a150a960ed8027052e01741fc86190e56277c07782a511223284611826b0faa04ec9c6868b0be6183c5c69036854b076c013829707f218644ef80ef05721bec3998889054a309c50685c119810ae6a07888283b701742c180ef03b615b40ac8bdc83b7009c14b93fd0e6622244248a970c49017630c80270e564f6414b89df01de1cdc4448849265e0ae41bb83f902764f042f981db251615ac389845d00ba32a44668c2504ea325202ec05d130a30d222ec68b0fba0cc436186bf0a4656ea0edc027052e18644ef873711120ae41bb813b07f203bc22e81db262a122a395c0372849122e39b888910924cbc4439025194a308c4718c9f27820c2c2458a0083b70ae430c89df03b603ba22ec027052e1cdc44482b906ee03bc22e89d1028e322222ec61903b6277a1cad5811591076e39b88891042076c66088cf0b82238a15cc027052e1cdc4448849265e18644ef80ef179e4f042f9892505720564a5f94fd0ada4a2c198845d0d460e9c81e86c285730a5c9e0870301de0a5c39b888910924cbc5e78887104a1f645ea8b7b137e2ee415c87230e562e245e08405072924969fe8924912322444e84621980a309a2e0d135110e40944448849054a254450c8cbb06f20c2c14b958127e618842e08cb9080a24c4ac58b56943344d444488630e324eba506cca1054a32f2500d1351112212438c8379061622b414b958107e64fcc0f58b571b55238e65094b1197922964718acc872b347c4524187ab9e061c1ca83f0858f0b1c5c149df855a009a330d0a10cc2226a44fc59f1626227a471c3130b0903be2d180ee8f630c4c63d42cd88022802160c2c117a903be3d880ef05991efe2008a368f6303bc5ea445b96be2ca45aa8b4116b10b1e1ff8b2a81df44d444787b10f7e0b1c0778bde858f1efc89a87b1111e03bc22d82c714551efe22d8bcf0802116c53b47b1a26a221c812888910c6212438c893d07b21ec44ef85f7265e1254aae95252532596c087823b04ee143c3df8d5b287a238a4efc45b14251ec622d91351112212438c83ff179e17dc99794af0f622aaa47dd1351112212499785f710c62cf45889525287a596c14d9552893744d4444884907fe2f3c2fb932f09361ec638c86cb13bd116e22d8dbb141a100438c8bd128061ec448388fb061621ec4ff9271149a1b1c05f948129e928366dd831f14322832511c6c71261283689a88891066212451289f714f20fe499485f30e0228323ebc4df02fe240c38787d6943341e422d4a0994461004a5b8a2293ff0c2c93789d725722b224aec4df0a9649d4b08824912b926462a593a125061b1cabf445b8c32116a441d0370d131c7c607445b8d12116c2008a548d132e9422dc68908022a94344840117aa1a24013829708b61c642008b9688b71c643448027052e100489a903711122124312845f08b62eb422e82ad226a221c81285f328062ee493886c708c253dc1da899111064a2a344ca7d0e32009c14b86890b4640dc2fb8a768d132824340868913fd282601382970e3244d481b8889111e221c2f987010e0621243e9874f204a189422f8a2507f20ffc1ce813b14124a2c89a88891066283651e8a0f14e2066caab817e94130ffc2f98a0914760c2c93885c10d8e298c202944907de0da414389c694170e4c309456188be1582501c60f161126465d68893178125ee6d183ff17b9257e539840117950ad615a94e0923b2224431896491030e2c5c74651977a2dfc84089c48c27185c32842958c260a5243dc6151abd0e462a68564830b0e440c245a78e26169a2bbc1550aed1a0e341832284d34cd413440b381ba02ca193c057064d21e60868d7290bf11146304851960e1252423d33f10f11f5e440887a8db7039448e40b5816a0bea04ec09d0db51bfe1799038884f44bc5b740278b46009a167cac9057f07dc1f9405d95f20a8468585f7265e4f0481b88510b061bfc3eb8c750739009e167805d057e009c4af842715f21ace1508d0b0bee4cbc81b88470e3e217c607968d0db20bccac386b292bf0afc0398cfc80bb0afc013805d059e0de4213c3f918750b3e15f8027059b100453e42c188020fe452242bf804e01cc16682c114a244d44448849057e0fe455d943d18690b0601382cd084e0174167895f226a223c3a78889057e) (ReplayFast.packedGroup 6 0x3a047238e751cc607a473e851915a12106396838d0c1e1c5241cc0270f8519963328bd2900f182469a81db241d1fee57f829d16d51f0e50b923c8f3b25ac942903d2cd919ce3048e7306162acc52689fe87bf0f541c68db7124d0dee33994550d9a0dec1ef94f48ef31a3c6d046e98b465492373c2a916391b1684f8efb29ae13a235ec2a9054e00e235dcbf114f50fde52683f68103041404046b3821a097a0ccc1992d051aae11282210252587a34fd53523251a26943871102fd0946153825110b632c2343c609121a5a5c331466587fe559232bc5a30e65194627d904508e118fe32592e88c4b142c27a91208c37124430d46238f0a1ffc2bd85191aca151a30ac943051114766cc81fd29b5146e28e851b1f9d184e16f815f15721e722e0c15d170d0eee38583ba8b7b1b942f383a31ad1164e2b184c08a533da428c8f6e89bf168c3ef44b5851605043668486893b0c1c14a449b8dc225aa0edc6992c3a076cb8f9284891715f431443efa61a56c41f7447fa412074222ecd43093a12a47fa445b8e1e39cc4fc4431a6921402214c30d05690b16304801285070a0c162431b8e5a0c6a213cafb0d3a3d32211cb7118fd107e81995e08587106c151c2c30e5a281a14fc29f160a2a6214fc29f05462aaa206c60f16ae03e4362866c87f70b7caea43e9817a49d21efc40b081a21321ddc70f0e261aaa1d3c9ab1722100452143a5874a2c841fd8b90874b0ffc311439784d6055a1c5cd711a1900b6212802c86e7152c6ae4367a506137c05e427b871a106c36c9487061a07ac0f795a5261a1cb4307827a86c72f84644431ba92a049cadc430f96ae1afa17bd431179d0b1e9a4850684d30c1c842415182a209a2159c0bb156d0a4e19686d084ff59cc36186e12b75094643d84dd066214120e6c41b27bd061e2b288d70ad905d6a6f88a502cb137427f40bd8a521af205ac1cd038e4a92036c1f1108d017633684b70cc9013e4d880ef00ba3544077804f02ca017430c806d061a10d4a8b80b50e1e185493c88a4816b10d4a8b818680db239402e80ef009e0eec444826d04d609940b2861902ea15ac945854f0fba02f400e80b509fe136407c830f0d8201b4156937882eb013c077821b0a0e017205ac84912f62d84621932f093623ec05a8c7916ed02d6b1a849b2ad9013e077805d02ca05d498c804f016a0c3422e88a50a9a13746ba93fa83b7120423f417582ba50d205ac27f016a03bc02e81db043e07740b2861907d215ac2b6928b0e1605d42d48c4304a21b1c4a684b71b15094623081f5874a0ed20bac0f5063653f45ce84850d460e9a05ac0ef00ba076c10f81dd286a059413f83bb110e209444488330636186467183e90ad615b4945861701ea14fc2c180b50cc6132462181752a120ed432894550b7a2f0a0edc05d04fe0c6c0b280ef263205740aa803903b61f0c0ac960f009e25742f381f5145209420fad02b2d2e27ea0edc05d04fe0c6c0b280ef263205740aa803910720564027861903b6152c2b185e71886195c0fa80f301ea1bb434e958e83eb01740b280ef04fe05540ae931910720c6c01c81db02b2013caf0908309fe136407c95d30dcd076e39783bb110e10c414984df0d82310c3638461076a05d61ff845a816b53f45ce869b09120e9a027c0ef263201742028373009e05d41869079083e183c3129083016a1afc36387df058e2b145ea8385263a0ffc4dd4175809e10140b280ef2632017469490a51a4a07d4374817503b6310c9dc95c9076905d6077816503ea54241b9897b009e05940779319156a40d414b80410dd205740aa836705663494694955905ee0d8c214824704423f541c5854d0ac613c41eb91b9129205d4b3a438b872e1c5217bc6650cda0bdc9bc89f885ef4fec25b8564809f0594077931900ba1cbc027830d083a0bdca1a821f226207bc69b42f782aa057441c801306260f9c131c9f91081013e3978373080a059407793190c3234a4027842f23aa0eec1c582632262590c10f856318de2b1434f899c84c71afc387871124f22fcc420404f80ba10141b9950912f61cc41c581650aae13cc30c89932a1225ec39888891092098c4439025156a0bdc027929908450dce0b280ef263201740ac94bf02ae087c50e80b707be0dcc18681ef096a18921f4c3e9043d0f7e077805d02ca056410f913102ae0dcc18681ef083a12d4009437381de05940ac81f5843e28741f4404f809e17d45c6888f10b2222455a82f70d921a1c4ec81f507be18fc1a0810f0e9a0dcc3e787fa85ef221c3ec88892c6a0ffc17b8b7f11022ef21c5c8870fb2109c4e08b7d17760e2c5c5442787fe0fe459c43e9abc215aa1efc86307fe0c84a9f8bce85ef218c1ff8bcf137a271417b89c0877744d4344873282cb03bc02e8d5102ca03bc186827f956a09fc444913515022d9a13fc61910920b949974263a65e2f3c1ff842682cb03bc02e8619174e0594135933b030e10d422e418784d60f5c1368265055a350415286252bce1a746f284351562061cb384165974e1864156805d01de0594307845d085e1a742c94165ad6203bc02e8ba704fe059413183bb07be426431243df8c322e3496c89dc84c7107c0f5848b2a6e179c13143bb81de01740b28157174e09fc30c82ad0776189405b9083044a201c09d85c10d8e0f7c1b486b3087e))) (q (ReplayFast.packedGroup 6 0x206440b875b0fee20343b280791eba045408d81191bf23c046b784f727aa1ef472982fb83221dcc3224079868a0d1c1a08f651eb601e46fc8f671e8e477c2d685b1040a0bec777466f8fce1ee203cc3690a7204440898d6f1e0219bc7b889c9102201e40c886450e0e394a337c5390cde3d9c02184f5027211143e6846705c62d1a411c53901f614d4403c4f51ecd1fee7b7850f000237e4088811502263d743d38d6f00c23c04287853901f62054001c003131e064432287c9aba23bba001c061103220543ad806b000601ea3d3c5390a765c947b98f710c963332000cf6f0a1e14e407d809300023a9c0318239108a1e52000c0931ede143c07d80e501c603740008f01022e445c6b780610f4e263c06b8eef1eca04bc6b7803d1eba14e407d87b30f7a1d643b284c58d8a13123d9c1912ba100366b7803d00c23d74049850f0a7203ec07184f70f9614d49b5831f064a20546c08f5b131e035c9728eef07d63d92000c0931ede143c29c80e30f4e1fbc0358061000200346b781191eba1ecc7b584f70f96134418f8329064a1a9479d926d1eb51ece0308d6f20a612ec7b885a312f11e9e29c80fb0f2b205438bc5350d8b13ec7b345398a72194e7b684a51ecd14e629c8f71094e3d9a29cc683091e18fc7b98f670a2203ec2548d6f0232044408b8f5d1bf23c0437a84fb0a72194a341cf6909223d9a332ceef26ba3a9a32fc1bb1d4d194e9e593d51e76394c0e2906c8c9b1bcc7ad463d83621dca2aac1910c8a067c6008e528a3735bc78085058f7a12d60c88645033e12d2269c22904ad131605580a9064a081497a8f5a896b1dcc729448789523d9a213cf011ade19140cf91c31ca50f061e0951c811309ac04443ef81760cf20a1c28b0286121c4ec899e87bf518c60443b985ba34f21b3d5d3144d0276937830b115a240c43d83f30a4640fc04e435f861622b44818523199a40fc5134013a4de0c2c3888012856f19bc5658efb0c610a966268b9902922922151ca7f08022f6214ed2e31fae1f2c70c428f888a13e41f09551015109ee011965084bb025c90341f78de214da0f7cc19009e30420dec7a10f2a04940f180bd8b5a179a059c005061902c61048e18800b02cc2d186d906260e3405883ef2d1606f430c860903de1c2c38b8733100e223c3dd825d2d1a0d9c06580270556016c02a94c70076483c350848f017a0a5c00240bd817a171a002d48703ee5a3436c8311071a519420d925727ea139407c80fb04f62c040c8826f087e0da41478e691cd6001427d8ca4851f0a3c14e8fbf1e3a365c70d823b041e228214ec28f0a360a8c14e8f011e2a18f4789429d845e083c14e42a39bf23844695959d1c1d0a7612b88a10f46363c6b782f12e0d0a3e70b8fc71b263c64107921884f7106c1ea843908760ee40ef85a51a9e12d4269425d837a1824317825d0db2453c283425d8db20c4c05880b3037a18241c683ef2d16521c0138efb04ba07f43628d6084bb106c1c681e9087609ac58041ef871a0fbc0e6c41b07be07320dec0b30b461b64189838d01620fbcb45948708360f641cf869d055a009c0de8f511ea610e421d84271dfe042c92587eb0f4e07bc1e9825d20f2512a12ecf531dfe08b4102825c83df168c38587090e2e0d9c39985e711123d644248d5312ea4fcc66c41bdad160b92059c6d906260e3405883ef2d16106c05980b707be1c2421c843b0f865a342f383a3037a18bc0f4cbf9055506f657d869d055a3ee47bf8f5905ae2a6a05bc41b071a2c02059c6d906220e34a32968b08360f543d980b3016e1b4421f82a304de139407c40b7a90e0e34a32841b07aa5a2c36c831101664fd4058961d06260fbc076937f07921ecc3e48d412a1e5dc405b968d044a0e8c0d88d2f1fb2130434140b7ad161f0a059c41b0db20c4c1c680b107de0f54076937f2d1602f433185c72a1e1b4415140b18db20c441c694652d16521c20d872d0c1e02cc05883d506be073450383cd03de1b4413587c92a1e5dc438a94bf044a15540d8914708a6489428284c1004e0e2a058d68b016206f405b82ad09fe009a05bc72d08364a14907864d124d02c605981bd0c1e1cb436c8313071a5194b4594870836492438a80b1076602dc10c850504da4b3414681e910d22a92136c15d13f102de09b872d289607f40b183d321ee429c2b18505098a0e2a058d68b0f86521c1c6860f0e5a1c5409b81bd24921b64189946503d62d5c1368225237202dc058803913f248942d284c1071506f626480b30c1e1cb4a4381dd071a5a2c38a853f037a1f0c2d1827b111220cc2dd8a0884f744d45628736837b521c1c6860f0e5a1c5409b86d9062651949aa803927ea0c44b4581bd07021edc05981eb054a155413d815d0ea210ec1128bf92bda009c1d18b6517d227bc4b886f5051d07a63328af703d20a741ff8b6b16a62d344118b5a853b2eac5da8bc710462f620f4c7fb053a539459041bd8db202cc307872d06260e34a43841b01c2039438a93552b76408400885068167183c396838d290e524c0de83d5071a183ca3286d906262104a4381f72d1a48dcb4592490ca62d5c90782ad016620e20dec72d290e07e40fb884111d60e34b4692370c1e2e14b45841b07b20e7c0b18751037a10e421d92490b4a077c363865f03d2050c0a0828b136e0adc4f941e99d06) (q (ReplayFast.packedGroup 6 0x24c18a8697063e3dcc053835321d1011e09381892ba2039c7778209051e3dac226961d20a61dbc02e8f3b0d2e011c7ad40dd80e2094c0cf8e530c8a0644b0740ad9ece3d9401e809300c200048fd880122061d9488480a7068a0c7c1c08f5c800701c41298079033e394c322810500c2064400180ad2c1d03567b48f5b219a5db400b910310ee11d2056c2451dde02541258f6501e6015c04d8f6f045e049c1cf838d071e2ae40af8441040a360c0408f5b069e0f8c0558c290b623dac2268f690a5221dc98740ab87c602542e983e3012a079420c8799271502061298315065e10fa001c7110e1a19140c887508003037407080030e1a02ac78080011bf204446b783c3040a02040c8819f084e394c02b8612810300046fc81111ade04547ae83cb1ede02ac780822f0a7203ec06a8f5b015a0cc46c0917d01010356117850f277e204a056c0011bf204446b78061022a3d741e58f6f01563c04117850f00061c44386871301f6038c148831508f60f9c7778f65012a5902000c3cb1ede02ac780850f0a7203ec362853510361e941a580d51ca602ac780800101c2081410480ac81ab0f2c7b780ab1e02143c29c80fb041e1312055c3cb1ede000c07280e101c6281408d8df91eba02ac72980d50f2e044c18f832502723d6c777823505220c5410681232399044e06a876701c2038c0728a051bf248c47b340d58156394c07080e301ca28146fc81171ade000c29c875b0f7a06540d18ea702623db2055c0e101c603945028df9022e35bc01e80030e1a1c4c29c80dd0256035405582870ede110415882ab0c320c7c7b384fb2462589c23340ab81c2038c0728a051bf2045c6b7803d02363d7429c80fb1b023cec3dc83290eb21d9436280aa81ab046c7ae80e101c603945028df9022e35bc29c805b1b023cec7b387b90652451491840018796000c38985ad0b920f0c10283cb1ede143c00180e1026a26240fd8f6507da0e3411d8f5b000237e40888115022635bc7ae8f0110261e942168191084d000600183c3040a26247b2813501c207ec1f68f5b07963dbc11d850f01f600047ae811b02323c046b7806101aa5db2000c0030786081409a80e103f60fb47ad89891eca0d3c1e58f6f047603ec19285051ade045c7808001041e097c729819100a620fa282c3cb1ede143c07d8061007a1b148b04131826201d21e1c3c31bf20f2c7b7850f0a7203ec262cf6707c313ecaaa91de80030f2c7b7822f0126143c29c80fb0f3e1ea441d881f0bc614d439c84f71ee64aec7b586b9069e000442280671ed10f0e001811502260f0c437843e8787044c78081111ade03ec75386450abe1e8c3ad96831ecd0dae02188a08683078c0928ea685f713bc777413980061c44386871301c60c7c192813883ef0ecc2d685c31e8e3daa09cc47b1eb504b60d2917d0fd9033e21a8f64815b0edc77740799e0215546b7400d8a2207da001c3cb1ede143c29c80791ed2000c6fc80ad1e02045c08d8d6f1eba00f40678f6b09ee00343e5836b26d5033e08b8d6f007a046c7ae80cf0a1e14e407d86c50a6a4dac40b8d810eca21c418f83250c9902b604980670a1e14e407d80ad00d61e52056c0cf0a1e14e40968d6f02323d741a283411eca3d6c09c8819102e440c4068765015a3dac22384f71c620f84267857b1dde16b475383eb040502b607d80e30d721b149e58f3b050a49b434b831f07d61c1c05641398a7203ec29a972509e613dc7b881391ed504b6287853901f6035440c871681ab01c4129853901c20bea067cf73019e3d7408c8d6f02363c04033853901c2035409690fb10320bee3ad8504825b143c29c80fb0d9e19447b340d59e02024c29c80e100d61d5c28d40cf8126019c287853901f60d1c37a853b10f2205c40a8f010eca211406b898f022e08e47b28eef1ade3a9c01e812f0989000e03c8f6900ce3dbc29c811502263d7478080031ed602640678f73068e1bd443c40cf9ed6111c0898f01022a3d740888d6f00ce3dbc29c86c71ece143c021862509ea4dac40c8817019e1cec17187f7101a0d042338b470f99000e0898f01045e04547ae80670a1e14e407d80030eae1d843ad87ff103e239c06a85350a763d6c22084f311a63dca001c1131e0208bc08a8f5d00ce143c29c80fb000614d4b92853b09e63dc47b981391eb6239c096910301a904e646992570c924d52096c4431ecd035629c81151eba14ec7b981111ade21cc3198ccc8007044c78081111ade019c287853901f6206440a9103000604547ae81111ade03941a383411ee63d6c35c80d509d600dc220869710e618cc1e140d5822a3d741a08f5b068e3dcc088812d1add01e67b7850f0ff601e47b5844d01aa37e408881151ade3d741a383410f4e3dcc7ad881911a61d6c096c0b90de63d9c6c0813881ab3dbc287853901aa1d9c3b6875b103e1e9c7ae811b02323c046b787bd05f6067c72940d59ede1fec03c8f6b089a037406a8d6f0232045c7ae8f01068e0d047b98f5b11a61ae4279906b27964f5479d8e53025a0a1461e40d580f23dac06a850f0a7203ec4088f5d02363c043f38e53033e083c8a487bc9023113429c834706821e9c7b98f5b1032234c3ad84f30f720dac43847e78a1e14e407d82fb0ec2207c38b470784123bba17dc0710a72038417d87bc80f3143c29c80e11046) (ReplayFast.packedGroup 6 0x7642f740ad81fe095a038c0d31ade01c40568f691ece039e00196830ec2207c31280e681a701c400082ec815b02b47b6849900e231642b78f6f252e179a038c0ad1eda01c47b3929702263da426081110ae6034c0d68ea68227000c25d8d6f2d061d8440f86251ed6587481e864b09e63dcc2889120822302b47b38071091e3db42ab800302263da425d8d6f2d0604443ae41139ece123c0568f6d0aae000c231853282231fd42cb4071815a12fc038815302b63dc44658b7300e205647b888cb015a131c94b8afb0902216c08885650e1613fc835865d0a0e179c9bc89c31ede34e47ae41119fd240f459985a3194503569fb8d8881a715bc2b98f6f18023a9a038c071015b155c00085631ece03542cf80ad09e6034c06ed1811add034e06980030212010cb4187590ec21fc440f874d08ca11ac7b48441088a12dc7b58f7101425874006861d1ee63cec914865b0edd035606e84f301a903767b380d30aae000c06e81c51ade010cb4187590fe21d342328f69088a039e8298f6a81bb3d9c0698003139d034e000849109523da40698d6e815b3d9c2ab800301aa123c06e8f690886039c0888d6f008602b4b4141118b3e00048c040e79ece167c247800109f637e41d88057075a3c0410282191dde039c8688d6e81cf08a4001836a81bb167c2478f670ac6155c0018001097212dc6b78f7100865a0c46587570eb21e4c3f880dd09f613d46fc8f6b0762015c1d6903d089a51dcb0e8f01040a08640aa85ad14063bbc7ea921504520d0206ec00313aa11ac34089d281ab3d9c2ab8003000203547b480d320a635bc7b584a900865a0c27a8445015903567b385570002124422185a902b206c40e081c5075a3a9c7808d6f1bf2010c0cc84fb015b4e543ac4071a52e00a600185e70051017625091990f7900a6b3a8f6e800701c40c891b900ba3da40018f01000206440568271047e3a9c1218f6f0af608f4777809504823d94113905f17ea143403380711ade21dc08481951ca60ec421e84f31eba248c1a28f7322121bb48818028815b01c40018f010322086c72980ad1ade06540d18ea71eda08fc0c683bb06a902b6871807080bb01c40c891b900e2000c780805d1ca6035482980ac81ab01c40018f0100ba394c10d81910002322c03880031e02017472990e5063e086c6b78f6700860424030819100023a9c31c85eb096e3dbc7b8850f047209c411e82411dde3d9404a80d51eba27241a294ba81ab270c1978d63069e35b2056c4ff076101766b78f67095204240018f01032206540d18ea71eda08fc03a95d1006a3bbc02e84b71ee202b4910961d2e3e3dbc7b58f730b6213d47a3956f001902b60c880031e0235bc0ca8ea7047e068c7b6818d1ece01d402e8071013600042418185084246a202ed5d11dde414c8fb8f6b0a4a01747b7407180e23d9a053c103215202a2038c191000201c424784a9011e35ba038c071000601e621e8f0080e301c46b78df91eba029c3fb80711ade3d746fc8079014f13ec3b3880f103221c49e58803063e0c9479d8f731eb60a143798361062e3dac352904c80f33d746b7806109f6012404980031e02440c3ad87b90cde12bc6c082e300f2394c02d80a7015a3da49a980611d4e18e425b80d5124618fc7b940d582de3162056ce5300063c040c884430a1a11dc3a6853308ce1c9c2ab85f502c24d4c94d82151d4e2154777823112463672053ce5300c200d408f812702523a9c31c8eef0462248c7b986b51ed2110c28684770a66119c3938659199e367203cc0031e02068c0ca8f6d1d4e01e47b484b7026201d401a813320ae122203cc44308ce18649ec807480e337e427d804900f2007c010805500a63cec72980a71ee2187403880ad1eba37949e587ad0ece00644a040ad89f6012405680d51ed21fdc25c846b0ab63db2038c19100e103560018f0103221d9c8ef8205041a0dd477740ad89f601240018f0108da110c2c4817708ce3db431a87f315be1ffc7b785330af602ae03a8ea6814f0644000808f097a12ec7b685891ed101e60c88078808f14442878f7315be3dba001c1910002000c6b780471d4e064c8c08e5280f300048684047832257440018d6f032200040238e53034201e47b6407d800201e69088f671dde394c103915500e2123c25c8529021a0f848dc8df880e300040474047800635bc00080868007094c0c88071033e1914729812700f23dbc00180470316574418d8eef2c3a3d9c7b5805d8b621d0a023c00300e2094c0d28f6d00f2067c7298645024e04140c88f69008e3bbc02e807d02c6155c7b388770886057c02b8df90412020627d85ce80fb092c1f8812700e23d9c43b818b073e4dfcacf85a51dde14a47b782530442155c102824b1eca03cc7b4822f020a018405580a70102010c125810500e20a14056875900fa360419788e8815b094c3f8874d09e64be421f40ab8aae3da422180431eca08bc082806100e247ec06a8801101202041da87f10ec20a14234807d05423cea02ec07104a612d2023c07104a61ecc322400380e2094c0d28f6d00f23dbc0cf8e530c8a04140c887130e1a1c440018df9007a03741cf83bd071a0e3c7b28f67090e011c7b4852901561f2401e8f6f045e0414104828f00ba3daa055c0f30ea101767b2803d1ede0184056805d014f3d6c1a780aa80bb))))) (q (q (q (ReplayFast.packedGroup 6 0xd635282051dde01c4000821f04020c147ad9205019d00667b680711ca600d400c855b1ecd00d60388e53009a3d9a00cc3d900e2394c0078eef000601e478080350f2e1d6c3bf8f670002080400c80711ca6003c7778123029a37e47b6800323a6081406e96831add0376050805116e23fa418184db149a0fd201ac001040200642d683d900e2394c0078eef0246079c119841d1ec900661ec8521001e3bbc7b680711ca6000c0008f67009a156c03c8f010402090c00c905120d613b401a8f6909e634b43f987fd0ffe1d847a596831d4e35bc0d9818880f3048c10393c92361006635280711ca63db40a68df91ece156c02683d9001e3bbc09180a10006000419f83111eb600640a7877b224a481406e82ff1eca09cc13b831f272e3cec4b5908e803305346fc8001040a00640628025287500660388e53001e05346fc83111eb63db47b3855b014215b426e80190e222934ae98051017e01647ae8f3b1b020c84549401986220fd2007c14d1bf20284000800f1ede14842e1824901f20064102846f03fe00cc0108035026a030c37e926f06064e5c1ac890b138d00667b6814d1bf2003c7b785210b863d9c25280711ca6156c02682490002028407c800300f23a9c09091d30ef61e0c89287ff0ffa3d2c7b4903d2df213cc232801901ba232410b85b91e010376352833f07b20c441808f5a80f3003c7b782490b8614840a68df9014200046c2812f040601e49fc95ad084a569203cc14d1bf2003c7b78d85042e3c042e18203025e14847b382490002028407c8f6d00a201e427980dd0dfa0c4445293970d81037625280711ca6156c0268441089a11947b480a38fee206462d4079829a37e4028800f1ede170c101812f0a42092405095ed09da44ac4d0400f829a37e47b680711ca6000c03c80ef042e3c04117810d04b21e8c87981971d4e09147b3810d000608bc12c87a9103e1e8c416877f0f3e028426480711ca60004252851721f6002c00780a301ba01aa077c0791eda01c47298f670ada156c52e4079829a37e4264808100a23db428780a100e2394c0018001040a3fa42798f67009a156c25280790a6a206488190f30fee20b43da819708ca11ac2ce8f691d4e1104077851f2472123455c83ce80f304340878078810335bc084808080f301e47ae417d8ab6124c239417b832e41743da414d80e2394c109801681cf01c472980a7841e005a040cf6d1ed602840388e531ade00fc0308003000212cc287807b26421d5c3ae87610ffe1e1440587f5103e065c29a8ea709e6028c7b3855b0f6a165c7b49477207a039cb0e86a50b5a4a4426386330c9602047b980f9067e584c2ee894f1089028e41d87ff0a1e3dac001851f0a463da47b9856f0de21b7431d86cd0d22166c36787330bbe11244c78830810301c4729823f048a0bec780401780e2394c022800300023d9c90c91df1ade1d9c3bf8017094a129c7b68f71010248b40a6839b1e75005e7b391df0ece1dfc00192191ade13ec0388e53008a028c0b78f6d002e1564040814d014e3da425c90530a023102053d1df0ece1fdc881876309f6024c03380a7088614cc23884670e821c9c14d8671071242e2040c0711ca604840918664802f477c3b3877f020601140408017029d05be8ef87670efe040c2ad91d3002e0202053c50d09f61244053410b8216095a0b3c57b0272574475341618242151a09cc56f0af6197c7b641338972072c047413186ae168c4e489b2825b52140134125ad06459431241158a4a17b2021c0430fd904466428bd281bb0cfc07c407f9ade000c03f87bd1392358c4e18df880e301c47b340d58ffe1e1423a801702f5021e117800310361e94216407181ba3db4088848f000600040388f6f0a1e035478081151d4e021c6b79683086e1d84102881f0266448208ac22f021a143c0018571022a17942f085ad025a3bbc092874b0dde1e3c102881f026614d2096c003025204b409981fd0a6a091c40c8c5d1eca43cc207817c825b081410c83e11bf104560868003105e210c40d87a90a6a04c42af40d580e23dbc28780dd1eda000c00080d51d4e15c408a82391dde08541d9823d0b5a09c42f081bf107a35bc08dc75b2d0504560388f6f01ba3db406a8ea70ae2000c3a5905b0eba5a0c6b781bf13c5035600081ab047e021c13881151add01c60388f01231a000408880dd00e23c049a98ea70486000c6b784c1022a5a0c29282710eae1e143f781f71dde435c1cf80d480e30374088800100e23a9c12680872dde1302038c07101ba3db408693b080e304b40998111023635bc06e8f6d021a123c03887a30f421ea48818765103e3d2c29a853d1ed2144428584bb1ee63dac7b886f71eba15d4474831f246237e49148166825b08ac001820521661e843b291df1bf208640de8eee823708ac06e8f6d021a044424780430259037606e81c1038a06c47808d6f1d4e046c7b34131840a04ca095c52527ea0924ba88f6a8237000cb41875d0f4a08ac35940dd8002046c06e812b026104ce00084f309f60eb46fc413180e2058a095c0031ece5a0c3ae87a51e02043410292191bf208642698eee82373d9c08d918d1add046e0388163022b000c102821b243237e2089c1c52c01044608880710b41044603883231ed9034e2f385ad000635bcb4187570fde3d1c7b5852127ee) (ReplayFast.packedGroup 6 0xd60738df9001a3db40868f6f001e3dac0388e530ca600d47b48f6709ea028c27a8d2c806b000404d93971ee6093c0078f6b0a4a03e450a83591eb63d7437a885f1ecd00367b78035001a011c0738877269237e2023cf6f001e3dac01a8f690a26111c7b38047102e1d6403c847700ce02640019683021a2af46b7807d0ee208a4115866480fb18cc19f86cf252a3dca03cc801008f003c7b5880d008d00367b3800f1ed600d4001800d097a35bcb4187570fde011e05e8f46801b3d9c0078f6b09ea04342478f691ee200347778249008e186c40c8817220620342388f470c6a16b489540479196000437b86f11eba293c7b9400d9196003c7b584f5021a01c4729804d088e144c0338099000600040918207002e37e403c885d001a011c7ae8f731e760d6c9cb970d0c3a3d943f99365219a1d043528f5b04e60cbc18b4079840e08a440d87a52165011e0078f6b09ea000442e800d1eba3dcc1ad8333070100d60078f6b013201c472980031ece0134222810d0a1613d401a848f097212dc6b78f712d064e743ab87610c3a1e4c3f7881f1e7613440958abd10ba1a9477786851eba0cb409182292362319442b82f91eb500d62928485089e01c42b585a0801f01c472980351e02003c0538df8801f00d4780800f1ede08bc01a8f01001e01e4086800304bd003e0238f69006a3c0400780711ca6414c03e848f09723bbc6b780bd09dd01f61248114808f00d4780810d00e2394c7b3804d0006019c286807f1dde02540918229040e011c42280db0ef61e641e840478102011c03e80a100020cfc07c824f1eca0d4c1a783451ee63d7435c832f191e0c5a040c071006a087c03fd3f5008f011c7b384910a1a00d4780810d09e601c472980031ede01e411782590a6a081c40c80871dde440c6b781670a6501f60238f670922143401a8f01021a13cc0388e530006148426b8f6f00f208bc12c8535040a081c40a8eef0c46512c753404780fa00d4780800f00e2394c023807f1ed240f482993510b5a12e477784ef1add01fe03f8d6f1fd201f401a807127ea087a03fc50d1ece110c033804700fa174401a8f01021a01c4729804d0992000cb4192410eae1ffc3c985330e4e4fd47778095024608a4103888503c646c43a090170a8a0e1c300908680fb00d4780810d00e2394c0018f6f045e084403ccf67001e000c3d1875b2d0635bc03c82551ed101e63cf804700063d9c3d1875b2d0635bc8818f6f006a3c0400780710a66059c09c862300eb01f475340479ece123c24890531ed100d67b3800f0142000c00080791ade018408496830eae1e4c03f80351ed2147c226961d20a612dc7b880751d4e011c07c82010302089c1208f6f1dde4c2c7b2850f131e0d4c1a784071ee61ae40f385ad09e1011e00080030142003c03c80351ed2147cb0e9053096e3dc403a8ea71ece35bcb41875f0f9e1d6c0848061067e011c7ae89c9031d011e0798001008e0d645168f65256a3d6a03ac1b7047e063409891a8806b000c7b380791ade5a0c3b0881f0eae1ffc3ad810900c200d46fc800f08e202047538075003208fc0108eef012a02ac11a8f6f0a424fda055c50d1ece02840009109067e03e42918f7304ba1b3c1a38f5b0c363d7427992f681031434007807f00063d9c03c8d6f2d061d5c3c2875b0212018400085471ede4fd41008eef067e0254118910880ff01c4729811f024202aa03cc0351bf2003c0e591b8806b01c472980351dde083400b4035801e006475383c71ede08e40388e530242018c0498f67009a000c00080170206081401a850f1ed2147c8298181091e12e425b833f21ba01fa01ac4910a1a151c2bd878f101247ea00cc12f00e9003e7b38079040a00d40078eef00323dbc11a80711ca6048c0a68df91eda000c8e9877b0f0a065c7538417018901e60a68df9006a00647b7800f1dde3db40388e53000615b47b384a50ab601e42cb85711d4e1aec82582071e0101e60388e530246000c415882921761e148e98197040e031a01ac0191ede1324040401980e2394c0078eef024605346fc8f6d000200d47b38019018201e46b781090efa081c780824301a609c203cc035029a37e47b384f31eda01c472980791ed234b43f987f70ffe20647a58c5b018f3a9c062d1b71e0101e601a814d1bf2006405f80c100e2394c7b68f670ab60134252856d09e6003c77781230006113403c8f3b018a474c523878309761ff47b8861d08d503167b38f6d094a13cc04a80711ca600041038f01048609c40d98ea700c608c406284bb27e23bf47ae89231ee503160388e531e763db47b3855b0ada3dc4318861d0b46330a03cc035029a37e400c80c100e23db42b68001138645fc7ae8f710dee26a200cc0710ada3d9c7298f6d0ab600640bc40358a4201c4729800f1dde048c0a68df91eda000c0008f67006a032406395ed040a00946b791d307ca13a43bd80cd0b5a478201ac0711ca63d9c290800f1dde05346fc8f6d0006000418f8035004a014402c84e9260e35bc79d85ad0d4a12b42778f0104020cfc1828f5b04ee0bf408d87c0806b3d9c2df852100e2394c0078eef024605346fc8f6d00060004062820523a61dec3c980791e0200d4276879128ea16b40f180cd046208cc3be8ea71eca35bc8f6915680f301c47298f6d001e3bbc0918229082d)) (q (ReplayFast.packedGroup 6 0x30e433f8bed057a18cc38f892f126653741ff8dad051a22244478887166e0a5c3e987bb0fb20d74a3182eb1c825014083836d1aa2308c058852f01ae20da001cbed057a18cc0c88c3907ae36b46d2800281770a8455d40b1987630cc61c9455186d02be366867929e902ae08183e0815315942b687130a9a1ec442d4085810a167c4f740a789e6009a042c59f13da167c4f8859f015227ac2d1858313c622f444390251112218c38e88b3115e123cabc95010d9655c494c89e50a1e17441a2810f24ea035c2648815276a55cc356853513d2279c2f984f30d3251dc05380852bc502a62cf80a913ce26fc1fc809b139902a62c1859f13c622f4447874f116a168c1468609014626b44f489f128aa1b342e893e92a4e3f541f4928b09ce26e409486bc814f167c2c189e3116a272c4f388bd00e6222414b87d3137e518c1ff813b195a26e2051c699241d026e002804e811307e463b4087805e007cb5d40819df202c478d407fa08e1baa03ed09f229a4eea03dd09f09d101e619e8337017e0c1c01c4075ac1e54a42b540718c5254342be40638c1205fc15382a92d42139c01c4061860610741f9405d979e168ca6140519a32141a025c057025208640af40478e3634743204043946a1b34519403f81760ce201acd6b03523ffc24b90030e724012014c029196e32fc00b804e805332fc56e80290d1e32f2014d54d169e32fc0148add1912005c5fd8bad19821c7c39983f9111e309c200885914ba00ac65d8c87197232f4297890d189d00a6aa68b4f175a3544a084017997e55345a780172d16566200bccbb0b460e7c4a5894f197a330437486cb08c2137c11d83450a1e043c06d87e90576104a007d46d20e50036a32884a80172a4449e4001801e3dac7b380011ade000c092400180023db4006800f1ed601c472980031ece013422284a509ea156c23287f90fea002c25d8f710b461672005c0711ca63d9c0078f6b09ea00047b6855b094a002c2188c3e80170004038856c800300340058f01000204ca006c683006a002c7808205002e37e40068029021200fa014c00f1ed600a47b48e3110121d8401a800b1e02081400b8df9001a01c47298003271200fe8db8d6e806b00a40058f01001a08fc0078f6b1ed2111c0388e530006000482582711ade06dc01f8f6d00ba12846fc8e3101a220143f88f670fea34b42ad84f3025a1662014cf69006a3db4006800b1e0200a48258d6f094215bc7b780471ecd00d6014800b1e02003411f8001036e09c2014c00b1e02003411f826b031a57441dd8d5d005100367b4800b1e0200047538035001a15ec2b98f6f1eda072c2f582052372005c6fc400d806a00340388e531d4e04840078f6b1ed2111c289806700163c0404c80511c62010c3c3880d0eca1f4426885ad0d4a012c7b785b11dde018410282171bf201140548101015e1d147ae831f04e60bd4a858f5a80c3002c780823d091e01c472981fd00424b047b6817b1ecd012e7b4800f1ed6111c2898ea7001a014423e80430f0e203426886a5009618cc372404b9ed2003c7b584470a263a9c006805108fa010c3c3880d09a217f435287d10f1a1fac718848f006a01c4729812100ce02640008f73118a1b5c31d86c90daa1dd479d804b0e8a09cc13c80611dde08c42d9887f0fb6018c20289970752306a031cf6507ba1052030c067001e3dac04c80711ca60484223804b0e8a09cc0058f010486144c40684d10d4a1f442d6848f000201847b28237082a0f64aef81ff00420222030c3eb2b81010e75380711ca6002c7808003008501460388e5300163c04001880520b6010eb4280ce806b3a9c7b4800f1ed601c472980031ade00fc0218877006a38c2021cd6f001a3a9c7b4857b1ede21dc0058f01048601c4729803f001e3dac7b484470a26000c084807b0eae1d843ff87ef103e58e43e884d1008614da023c00b1e02090c0078f6b0a26000cb4181090eae1d8492087ef103e1f347a38abd00871b242d6912b1ee500d6402880920b61d8433495c2801b003c4038f6a80173d9c00580e71bf2003c7b58003024a3232005c00b021a003c7b5851500e2394c001848f001a3da47b3804d088a13d409285351ade206425c87f713023db2006c48f1ece003c7b584470016043428a800309ea049429a8d6f103200348818690802b13e4455400d801601c42b781670af604e403a8f6c8017003c7b5850b1ece00547b9800d1eda002c247849309563da431f8f70801701c47298f6f002a3dcc00080351eca04340058043069e26541248eef040e048c116800d1eda105c7b3400b801a3db40078f6b00e2394c031800b1d4e3d9c2ad8060808700d47b2822d001e3dac04c8003218d00567b380351eca0d4c116800d1eda003c7b5809900e2394c001855b008635bc00a806300163a9c0288df9008e018627a800f1ed611140388e53009a000c23287f30ff21fbc3c084cf029e16b4102820728963bba028c4f923cd00560078f6b013200347b680351eca08b41a980431ade01c47298015008e37e407f84f92d121dc2023c48f269100560068f6d006a3d94086800f1ed602641168353008635bc22280711ca6156c026800322121dc492e877f0fee442c3cf846509e613e46fc80511fd257b4102831f0216474c7ae801525ee13347ad404380c212b408290dd0085) (q (ReplayFast.packedGroup 6 0x1c742c185a311aa0a5c1fc8733017622243e9839d02764a44097830d21164c5409640518722346c0ad929700a104c6035804f0256160c0318cd312b20ffc2008b5514d204b4845412fa6ce15a4389854f28ca1af428e85a7050a28ba08dc11b202904b62a7854d0d7a2352035c12b0b060f54096812f280601ac845412f8db2106c097830d297e0cbc368412fa5220f54161412d82560f540ac94030db204b408282f314261cb450889d910a104b609581590b060e44a01838d252e320a095c1df025652b45ee858311aa0ffc1fc8db118060a9c1548ae92d721592095cd1512f626742fb812b0b462b1438c91350d965574a6188890b1e59d44318d5112ca324a095cafd03bd04a6a688c62824b04940cd840329fe2d62092cb670806066a091c26115ce0b8c16e8e4a823f0ffc031411ba9fa2eca08ac6090d7e0b146668366821b2f3c2d1932e80b7346c46a805b030d042e204945a82130c1c36c410789aa0f02082c00529210406a868cb081e754345e440078dc2001a078c58703a503be00282e081cf0f547ed40dd8056318a06bc5a32269034e066806281a3256c60640cd87f202ea063c40100c502762fe932a80c72f44020c06300822f32031cbd300c6223c38d93e480c72f4c0238b7b00822f3403180bb15461d4c5ea406397a601045e68679008e013c5e58b7b0e3e216406e8bcf0192237401586c715460af44548729110e1c0c3ec83a9080a02741af404181ba2f3c5e98047009e2f2c3048b7b0192241c551868f29ba221c8128041051a05fc4eb867300c613a448680d680832f5405d804f179603245bd933110da1b1c2e889a72806354402080730f3a0aa4036404797a603745e780c92d1602ec0668bcd01a62f2c02383fd018e2892066c5a3019218cc38d80cd01a22f2a06ecbd301ba2f2c06485a317de2f5206ec0dd073e24044828aa317a6168c07383d90db20bcc5ea86cb2a4a1f7c230913506e20db411d88890826218c3f48a670d61039e07380d30191039e5e98bcd154619ec06e80c90e362764a5180d081bb2a8c5e980e717962dec4298bcd01de1a645cd80dd17a62dec38f80c901ce2f2c6a8940310a62f343038e7301de1a64a6e8887204a2f5406b86cb2a021cf42028b1d076903be0738bcb17a62dec42993c31799039e0278bd2819f109407840c997a603245e6871b16322f545e886cd0cf2033a064c0e715462c645e58bd50e3252bc5e780c91795039e07385a317aa1c6458c8bd1051a24345cd8aa31b421b1c297896b174a4534a6f8c5681cf2a4462b40d797a22e6c06b80dd8a5e2e9206bcbd50e322e6c55186930e66221c8128b7b120e035c5e795012b4e0ed206bd5eb0c2219cc6bf8d210176192c324853081a702eca00860717a235445d2852f26862e6a068c0bb0e66221c8128bd1063e24044828bcd17aa5104a0a86cd0ba208ec20586a7109a0f6c5e7828d054e0aa41fe8a2500da0ed2067cda1154503365e680bb280244bc0238d510c320b92063cd51163202cc0f6404797a6168c5ea9135111220cc5e98bb90e3a2e940638047179d031e5e885a3018e1b2c5ea404797a6168c5dc871d0e66221c8128bd1174a3344014809b019202ec5ea804717820ed42a285b70e7d011e18f809b0176168c480890517aa011c5e6860f13220332023c5a30bea44bc1bd80af0d9a0b5c02340cd8a9618643c48027298e0ac2064cbd301362e9a063c5f70d4a1ccc48e805c818b18240b9914f123d000e61b805f00062e2205ec0a3187102ee61c8c3700be2e2405180031861028e027805f9872500c61b805f157602c405e89cd0aae168c5c4848f125e24cc49a8c2b2bfa222442480a30276051409e80bb18620ffca1e932905422cdc61a85f30bf617e4aff942120f64a2c2b584f3056609fc0138285003902ee49a95d50afa15ac317854f0d7a2e9a051cc3b00be02c45c48c37018a2aeca118c31017a27342d18c2b2bfa221c812871d126a028c05d84610fbe53dc6d085d10bb630b459b92751a3e3544039843b054e007410c85a3186e017c0628abb0e3a368459b839f125e24cc6a884390672308c35387b70f362b52062c5a318761c64062813b014602ec3ef8215080a1b7c21f40bb8b4644d444390251856028c23094f71585028e5c480b10d9a1b2c6198c35014602ea062c5a3187644d44438825204a1c6405880bd040a0e7c6158c03018e09940628373185a179ca7b85d50da6226c737854922a63bda063c21f018b107c2b540bd87aa159c0ac806b84d6107c10f405f986e168c5c480b1125e24cc01480c5018e02f40a3814b027e05244e68a3d04d630ec38c9135110e366c615805f00d6032436386cd0d9630cc61a872d0c1e033423f91ab03a10336307872d0d8e09ac61585410b4630ec89a8887104a05ac11285810d5211b42ea8c2d0e721984336802721ce58c2064c5a30e321f7c20286df0da101ae2a08825091e075478b816b04b6160435487a30f421e7c28c844322061d1403584770c0209f43678046817b168c05e40c78052168c5c483d5139a18840a38737174e501444482e70e0a0a5c6a88026818b168c09d80bd805230ac6cd81d2817730c405d87d48007000c55d40b1a542500c6a88c23183e14bc61b4003800630cc1ff8b37121a307c2008a3d1aa214bc61140039872013c6188c370006) (ReplayFast.packedGroup 6 0x2b63968005290e106c36c968d1d5215e201ac0b10c0e1cb41c68715015a00d490180fb8206116a01ac0b10e5a00d2056c72d0162008401ac0ad0209008639686071ce602c4901838d02062c2c07d890d00c600d40104103854e127201ac5a11aa227841c680a7020600d42008a68806b179c6a889e1006a04547ec8e8307aa050201ac5e71aa200d408ac401033500d638e838d0e2a14fc0538887104a40942bf88270e7e4e8c0b5846d080a1b1c1e9862f00de00d2081c5e70b4231645db943f1d0609d415240218e5a181c058838d240639cc07d87150a7e243430c863300e60a9c5858103229e00842d08c59176e179c7fd8e2902ee209a010c72d0c0e39cc0589203071a01cc1538b0b121a1c540109487011a04dc251810b8b421baa081c6d9016103ee03580050163243403183f90161036e3898383218215aa056c38d07aa001420d80ac81ab10a462140adaa06249a055c38d24062c7401b8b0a814f168c39b9135188e195c2d191350e3a1cdc5df80a7158a1004a7e8a6e814f168c89a858b0e6d029632b871b226a3412048c0912195023e048884c8107024406d408181224422034c0910eed006e048801a80cf071c6974065a78a04aa029c45b0ac9012626e868680470fe4617401f857a007a010c3d5000a1b6420d82930585007e1b7913d29b9005622684550cd900269a48e19002a038407d8119022e3e7401180530322020c01081c5035a007c78d8ec31fb63864024820501020edc82985ad1fae142c27b80090f424ec2004c80d0eca133c0048896809308ac45880491f91008600a80530106008c08b8f1b02324d2401080651d860754115810a80cb06ec7ed90531f92129414e40539a92008e00a8117269238647e8850d004626347388fc9153e0d340554023802a143408b8f1b023203ec9a481910106008c7ed849900a606b47618573045603548a840539e3638647388021069a49343b487a504b5008e00a8083022e3c6c08c934903763b0c115810b00433e7470c801f863e0ca49a3914d1ea100569a48e19011e022c0c880531f9239c400f8fdf002a3f4408187a300423f6c0dd81cb12ae3c6c1a680ac8043110c0c8817c802b007c7ef808b00a600ec0108775011e4d2401180671f9239c47ed855b0322386400a81b31d86065c3c3880d21764f4c77c823d03fa414c2d68fd709f2111428a84ce802b3f247388fdb0ab6386478d834d045e22ac458801509e6029c18f8fd7207a4a2c0524023803e3f7c04580531ce23f240128023011e4d2470c81cb069a121482980651fae432477c4067811600940b08484803f022c02980250042007c047934900ce39c47e48e19040a0d3410681cb0366090c77c8fdb1d8607ec0fe846f0b5a4a2c7eb84f900d23f44249857311bd01a612181b30a4a3e0407c8069292e1074b388c1280cf022c012811500ce12147e841158a4a04520b0c08b00a6023c9a48161043a072c7ed856d06450586102808b00464d24032811580ce3f42081c191220643cc3da8fdb03760584761406781223f2422180670116014c73887751ea200ec04781912692386427d91df09221d9c563816f0fee3f6c23381bb112a0a64090801a80cb024428480f71f92386428f85270a4a3f5c7f18fdf1a96111408191df0ec61f8c3f784d10d4a49fc18e83eb07b23ef411d916d00ca0e7cb118000822305c40f7410b83224d240e28e1925c634fc73840d789821a82051c62f0d39026684f8efb022102561858a52812719dca3e409192fa024432b897d0e3224444be87190e3e24ac1fc897d0e3a02442d1873712fa24b4002806a812325dc051897d009e259c04988890132221c8128091012a1b1c08a8bcf11ea244408588f90056035c33988ff0a5e243447e4115812a024c444809907f2045405d802b12e5045604888b701ae22fc45b80910ce6243420088bb0a5e22e206bc6e5012f0c2c3398114812b024c44480990fc2035c04a8097179e23d448888dd24c623e206bc3f912e6237405d409990c6026404b86b11305024e444809310c6025c04c86b111e60ffc488409381265514478409391de0ffc4be804f1112242446186090f8e024c14b862e8147222443180d724d605e406b806307f2028c4be40d79112059c06b8063019a05e6002897281af20cc4be8091012a026404b89d901ae25b448883f907fe24ec479838d0db2106c18392bd08b6254c200926111824dd44b0416792120fe449b8005130e035c4c540938126025c19540d792fa026404b940b01ad057e4eb814f86160e52064c3ff01910536210861e81d3027c05080e901d63ce20a4c2b1006e185c1848138828b00e45269664801f003c01c413da00212a46d941398d7e2274361413584d20c32099c0550981003e1438285001d04c62b68053030d04b656483f08257588c9ed833682370d44380856080cb0194b1d411189d658ca035c06b02362a3c2d181111b4e04b40988073052e0d8c191812b188e44d444487d310c604cc09d9463073a2ffc381890d203e0f5417786e50d963f2a099c06b0222168c89a8887204a046c5478da7025a18b41fc8d9b025609ac191938d121a407c1ed8d66826335441ff83be825b01ac088840117e1046e0358da70bee04446238719235a18b2035c06b009e046c818806b009e257c08dc13100c604ac035811b070a)))) (q (q (ReplayFast.packedGroup 6 0x2dc42c9817b098d021e03b94ed02a6056c27f84d90a0e167c2b2870f2d621c2c389826329fa02e40438c7f03861f140a683cc810f02e438796b1061e0b240c140778b3e53f42b287130e1e1c2ca76889300ee021c164869f09fd021e1c8815310b60c9c2c6407780ee167ca7e84230a0d01de2cf8391112653b42b287131906034a038c71311322ae2037c773066a0622033c04500e2231c038804500de0004823805301ba019c0dd81ad1fb63e6478b8fc51cda1dd41a1810f09224d2435080e11f9a3854327864b269a13ec5768d1727aa0c7c875876a80cf00bc39b8889008a014c14b806703ae04ec018802880e3019ca1380dc80cf00bc2d0405380ce00bc06e83d700a616ac9754067808a00bc1eb8053011a16ac6c8405381ba00bc0b34033a8c62c9a018c2e70e0900be0228031011a00bc0228031208e015400482ab266e01544fc8053038a15aa017c045006201540388009005e00cc01b8285050e0a9c9a4808b01c60384072806700ee141c27583cb24e901de0fe8f3d07ee24f2033c045050a00243068037006225ac03382c70271019e018804500aa002404580e5269203740648287006e152c2428067020e05840e780c680cf4c8c350403d850a04e2018c03100e201da018c03100e2002401e85a900b500f690786a1241e26bc01e403180e2011400480312a1a03cc313806702da094405a86a11a42021c075856d0ad6160c38580b1056903aea86825102e621aa058c0d90755021e022807100125434128893c80a32c8c0284067801200c40388d1b01ba13fc829806680ef0374031840114ca29e2018c0090b46011414b80770c16542439988890fa6021c31486a10c1618a42a68031006e03742b58053038e34bc82b80db00c5021e03b909f008901de004812100e2011406e80b100ee0a9c04380ff090a03ac65840ff8bce036422e408782a6216c82a8087090a243c48b40b181ba152c94b928b01620a240e382870e5e34bc82b8d3a80ef00242d195090e66221c81280dd0bce0ad406c807701fe04f2090c071008a002406e82a9298e168ca8485e7056a1ccc443902500ee036490780ff816a117206cc137033501de092849527a2284a038c045001201c403b860901b20564aea928b0272453ca5f40d9801201dc06e920f16620f5c4c680b51a5d01de06e806b00ee31c41eb85a9284d01de004807704d6056498c8cb080ef018c42880dd00e20fe41ff830d0a5e2cba038c0092a1a01c46a8804501ba01dcb4b8177017a031484f82c7135e03641eb842f055e09ac1cb8159114a179c46d821f08ba1b1c0ee81f481b3002403b807101ba26bc69740b5935e34d203bcd51152101169d5800880832bd45e88401146228d201ec0dd07ae16a431b400980120104027893e80130024027895e8013013c67e80dd009e00f4013800907ae51a40468aef0b5201dc4f34009809e002406e8159297e4a2c2f3897526920364351813c8013037406c86a300121684258403d81ba081418f80c1008a064413596a5254a059c09480d90d4600f421c842f016a06bc470962305a900f66ca8e191e3600f433388b0808b013ca3480d9093d0106027804117ad002600481cf0241002609480ff03224d24351800903720724022412983860364090c6a3001103fe0278128808b38ac7718e851e62011410780ff045622c412b831f0f42277c3b28170820f483c03540c98d261a3457a40c787ae06e40e181c90322031c57a8bd10d263a147988ee31c560114107822b07fe22c2063c68d1d0a3cc47718e2b008a083c07f822b024222c41ff90be817b041c6a3406988261fac0344023817a0324676818d018e026c01140c7817a33b406480a7111221242d180c7004e0a5c9978cf2818f52cc05e8ced0192029c44488631092168c063867519e506365e280bd831a018c06483f90179063667680c9009e029c444886319de001436c82f308f233a20c0d69703010326672818d16b23394064818d95d6031c6a88c9719da33bc0c68ceb19d20f6c297817d19cd0636063802b01a5062e89a8887204a1c6494c86e92a461044207808e80fb18248f4813909c6009403e828c830b0994a2e418195922292063c0c714e105f648680dc82e7185c0198313072605ac0b9946c82f7149c8ee4179951e33ea0b8c4f327a9025e074809681bb2184031817b02e231ac1fc80bb013603720b8c17102fa1654635817102fa28e40bc804f0db20bcc053888910c611e4634417198d605e405388891092168c5d18c8102e24cba0becc6b02f2029c44488631092168c0be85f7265e0a5c0c5818106760c320c0c18118d605e4053888910c605f42d187190309062e0c0817918d6029c44488490b4605f438c8863128a19d40c2cb95275e31a20c0c17918d605f42fb8719235a2b1a0becc6b02f2013c0538bcf07f23084b46838d18be09d462c417998ce05e40bdc0c7149505e60698c6d18d605e46318c691aa201cc15485a30d9611842e887e5176d05e627e894482ef1a84038417185422b1a0b7c6090d4218a20b5c3930bd1059e2c8802882c3002469940998a96427c77d80991b3e31da082c105000104de20083b4825733bc6858d05013a329208ccb81057a2ab208bc7bf17050456357806280d3043c2878068820b284415e8b24820717f432140b19a9a1e2a033c0670dd5) (q (ReplayFast.packedGroup 6 0x5a3494083d727ee06d402b843e810f3534624816905be0222034c05d00e6002c1538d4d005e00d435095eb0f15002e034805d00e6013c005406980ba01cca638069005e2b0404c406980ba01cca63854b1126594c2b5405d80ba017e007895e80bb168c00b800f00ba1c6489a8887204a021c1cf805f07b25a34011808b12c633e4a8086e9253217641b680688117003c67b405f810e018c1fc805e810f003c174800f19ee168c02e9135110e409404380230e32003c67c93d125321744202891b2ced021e2d1805d226a221c812888910c61c640078cf90dd21b2c94c8369080a59dc6a8813519361bfc4e3405d801e33f200ec01d004d013e0f98018808f24349fd4025814618aa00ec0152755005e00b8c5280330f148e8401791a2029c443902515f21c6400c8af3002e0c7c57a950125321ba411d8345011d005e01280168033021c00bc063001e0fe457780bb08020ffc54a8af513ee00ac4688ab115f2168c0c58af2801f003c00c8017008e152c2a6870f011600743459402803b168c05388891092003c00c8027052e4cbc00b80470a96008c389853f021a276c20080d928862a2a00cc019009e1b6406940198116005c023804f003a027c2a7854b0a9a0a14198803904da088c3ee8bf90ada0fac00c843b05b5011e05388891092168c00b800f004e0a5c056856b021a04ec1bb4017809e005c0538889104221242d180ad008e046c22f835114ea1bec1cd805c808f003c013800f0b46029c4448849015a0a5c490401d804e003e007809301ba013c2d1808b0c32059c00e8d51015100762d086a301cd003e04580c7009e026c0458d510116031c0279203008e029c44485a3003a0a5c1bb813b2baa4a2c2b585070a9e02fc007401d8116031c027838d2406024c2d18619067a0cdc05f80b9060e27e400e856502261adc06e82df257e071c66f869b1a61026e283832f0db10076a86801c8127026c0458507017e02c402783d5011602d402380a71112212406180c9287a4ca4049840113b617cc541841b05861cb405540c9816a011c05388891092168c045861913fa4cbc5f782cc8137026c063c0b5280a011a061c0b5008e029c44488490b462bd4150932f10f902d66a8808a8163022c6a880150153011c2d1808b01520a2c0a083f917de267c04d80ba8153011c05388890b460ddc1508a1e808f013c0238bd08117013c0538887204a222443188490b460e7c08f80a9016217dc99794a10e321b2caae8479253255cc2e8823b050213243a3853f0b5e022a058c11f015a2f3c1fc8a13061a2cea056c087009d02a608f804f014e222442485a3053e4cbc5ba80052c69022e2e38022807b00546258ae9006e185c01e407797fa283a03acd77025501c60f992812aee01bc03085f1040231ca037c1f306160fccac086db1591016e0608023030a07cc03085f1176203e421a84d71119015e0f983a107e501462d184608097480c1c680fb257900b637584c101b900560698015005a4264a8695d529be141c0608181061900b600a950d02aa057401680390a0e03040b2830c805b141c060821902d60c3200ac01500a2016c01683a300de27bc15183fb00ea179c1eb8ec1022221d43428fdf00e212f428388ed271e015c0258435148101c64f783a30bce04c46ac819d1b2501bea86802d29da227c63e87c280a300b402d950d0c322434037859f01520142037c02d002a01bc1eb85bc80b70054a84804f00e201ac2d18731110e40944af802d00b601462cf805080b724343728d1b2a1a179c00a807500b609ec1fd80850a0e015c0258a4d1482536c202842f086a02e486888ed1af619aa038c015009e05cc4af890d051a025c15580590a0d01bea868015054624346d283d71a0619cc0008a17023100b6283928b1126012c7ea928b09fe135c02b84db036a290406940258166034a00ac077002a141c8dc802519be130c34e808b020100960128023121a005428380b9017e13fc264950d1aa201dc1fd8071005a136450180cf0a7e03642da88351116029c1d3402d830e46e483584f1098603dc07a852300de02b40259487005902b62b594d9003900b62b1827b063a00b421c89c6805b52543238b08804b1cb448680150a0e02e405f950d09fe354483c928b0a96569c26b881d0f1200e4093802d27b205341e683d30872502419b4015802a3534945854b004a286c3c480ad122a24f2056c38d01590096012801520f2152c9458d4d00ee02c4ae5850709fe18bc02584d70afa351485385ee8163005434e8077011a2d24261408d8a9658742819274804b0054a63928b252e160c83c854b00ee0ab484f82ab121a141c27f82b704f6012c26b830d1a8a17441d280d51eea0bdc1fc83ff0f5e2cea00ac015010e009428384ff011a13c407280591522030a046d50d0c5e25542be884e804b0054058808709fe028483584f1098603dc34e82ad01de24f418c85c1052a244a00ac44b2baa141c872854d004a02c4046808709fe41ac22a84c30d3a1cb400a82cb016a0ebc38a40b58e5a01dcb31964d087e42641c040b180ee2d22046c087011a15ac38587132a6a13fa046c0770a0e022e025948701a5021e00280d280ef167ca7e94ed02a615940ad870b0e1e1c4c03b96b104c6021c18983091279021e03b850729da056c2cf83910aca054ca7e86c1010e) (ReplayFast.packedGroup 6 0x40fc156800b0006005c0138a0b002a35fc21c8433087a00446b188a502ae1aaa00ec0070016003400d869d0026000c00b82ad13be03a46f2842f02e9006eb1182d105a64212009c0030616002c1028007002e2bec34e80e900de029444787bb06f2004c470803f0291004e14b830b063e1a941b4837d06660bac1788013085603f47c5400d800a000a004c003001a0014004400d800e05bc001400b80be018c0018dbb000e025c0664007800e003caa38007001e002c004800311b2034c498830b0d8e003400a87d7257205e44ba80950eaa266a006c00301a624c4371800b004e4f84003801711b2183c395868b00de0c2c49889d7001a26944e38fe900b20a1c2c2801d085e19244e4400d86fe0b3c572400b8016001c00680030c1e1cb438a853f014e001c00d80d3003b05fc18596588037221c81288891066003c01189750b6a132492486c7274633f2006c00f2a8d001e01a800680170e340694007a786002c0018007001a192c46e9402801b2434022800b000e037401780030b42042c03f9349134a500a005c0070006011415482a7121a00bc029802b04d6002c8a7800d01ea37fc03691fc801b000c0038045121a00bc0058305229e014c00680071aa2000c5708045121a00bc005914f00a609ac00b80dd0d2600bc0b380630216019c0e18224801b0aa4153969f0c1e05444d78456801725acac0864b0019001e0018045121a00bc029800b018a001c1cb914d055625ac3248614800f000c0058007121a014cb4f860f0036099c137830f01f20c44a01401b8006011448680dd005e002c0628023198a195477d80170d26059c39b88891066006c8a7914d00aa00743259285099200840ee8d130952349a010d2611331007606e8b0303fa0384006401b921a00bc00180450016031477d801701ba1a4c4b586c70c96003407081fd127a0fcc20287df056900363ba85a10059002e0018045213e3bec486802f00a602f4b4f860f001600344b591e909361b8c32586490036008449e801d15920afc206402181ba07a414485c502164d24110401da3d20374b4f80cb127a596438987ab1a5e10e408e401b84ce09bc206400d800601148a68055121a26bc06e802f0215002e0018045121a00bc06e909f0c1e2b8409c914d00aa042a001c05d001600d4001400b81a6002c001830d2d1a3544011808b014e222443180748017000c00d805d0016034c36c948703f200746a694c7050a00e462486a12bd5002e00582c10016000c053888910c6006c02e86d9003a453c28380748017008c001808b01a5000e00d805d0b46005c017801500e60a5c010802500c61cbc05283f911121f4c00684010082002c018800280832a2c5438069151900c60cd80230b460294443882511121f4c035802f002a01cc14b80510086518c09d812f010a1c8c5358ce114d9003606d800d2d3615f422d8714804b017400d802f002a01cc01093c5002e009418694fd07ae0412012c021004a005a010c05d00362434017401b80ba168c010801b0062011414b806307f2100405d8029008255ec53c8c0b0e6635444448ca10fa62084a31813b028e01dc4f640418052018c1fc80bb0802005c02e8021003600c40208045052e168c03c8d5100d6542439b8705111204ec1cc814b027e2084038855d10fe1814301890d01ba53bc29684590dd2546ca0d894706e20db411d809080f302ec02285a314fa1b2c26f8461080a243406e8a650336569c373407784d64e340448022808b0d24022404180d62f3c1fc8003179e10042d18c170e662224410890d01ba011414b80290e0a04ec03b852f008101de5448d5100e245e46534041993e354453b403196c2005c018830d01aa2144b5480768063310c428805d0006168c36580172d5200841fc9331161d006e00d805d00c60fe4001401b806201740208d5100e60aa414b85a3014a22243e980290042005c03c8bcf07be0084014805d006201046a88073052e005c15480791a0e0084014805d0062168c05280411aa201cc14b8017055201e45e78cff171a0e64444813b00e221fc30085ff027e052c64f8c091a1625bc16c80af00361044207810f0a56020203cc5a3014a223c42c8079010501c629f854300465abc9c6826b00e1020e68089a3114e302a03cc0a5110e4094447874f111220cc3e980630bae1be41b8836d00f20f6c4298c0e80f308141ec8b8d12d2341464e8c072a024a6429594630ba208ec09f87e50106008c3cc81e129f101062d180a5111e2164010801718a2010408a806987b6214c08b40318042005c1868b8d1422284c24a808707b636e2012c0d51422284c1ed84948043017401a8029011a1b64179838d28ca008402e8017261a023c0b18143016e00c401380250e12182c1b2843900f2048c5b8850680630bcc0a180a711120a5c2d180f102c61b9403585a500623a1c5df80691441023e36c930d0836017400b83d501da0f240358025065a10fc0db904b2b650236a01802180ba034c053888910c60c34b468d510042008c03a808b871a029c44390251112218c13a8cd51636335a044c69502f9021e364877880d3100417b40218096008202bc015005d002e005805d002a00bc2a58565006a16a435080f280170174039800b054e531c6a6854b00d2224c4868cb10aca023404387910afa15dc35e84e101a6))) (q (ReplayFast.packedGroup 5 0xfba005c04d007a01842f8919501f204b456481850e220fcc198862e800300ac0048d5100021744016801d09960034a5a803280033544000890d00590006005800f00223544032802d29fa0f5c018800080231b64025930d0399003e005802b00123544385870d0e12519400880270dca1cbc1cf86d9290e0424179930d03ba07ac2b28c91005a18a431784bd042a18f419680171e6e0084007401780925162008c70b008d002e005802b1aa200b44868027005e00243978025290e0774081801c8017354401680330c66002c36c948706ca4c340f588ea801700ac31980270012354400e80290022005c47b800a805300d4014404d807a0114002802301421c3c229804c808b00f4022404d8d7a18ba024c0210019008e2e48022808b172c01140438b9a008a020c4e5004500fe2708022807b07cc011403b8aa2008a01cc553004500d62fe8721013a132c2a188652a66219c85a4033921a00ba00dc4010035000e0018cfa8063000c068402f8006340a016c0030715009e001867c804b000c65740218006538a00fc00319b500760018ca28037000c53d401980062bda00bc003161900560018b648027000c68640118006348a007c003195500360018d108017000c60e400980063422003c003182a30643658c1c800b07c4011400381a6000c0048011051a002c015969f001a008c0028583007a001c024969721322b2445283970571001e0068023000a160c001800900220a34005802b0c12001c03e914d241e015422892850cc6149c06b400d80060044146800b0056013a002c0070016000c008802b2d3e029c4448821000a42242d687d30026002414682970c120a0c00b800d0032003c02b803d29fa122c03e81db0e5e12f41eb83ed0e2a164c00083b91cb5003e0038017123219fc01989b516f2007c58a40058006003c0028014801f001c0018011014e222441080090c12123c352800f0036450c264804d0cc6142427a9364802b04ec003800b000600440158009051a182424786a5001e008426491e9250a198c8a7914d0a4e142401d80550266007400a92af08762ccc0149365010a3aec0ca8d8c803b000c00480110276008426486870039008600a80210016000c008802b2d3e0a3400381dd213e10d405988a5171a1cd44448833005249e429f85ba8043002c001801100565a7c146909f003a0894a1a96972132453c567401d801616b40018011051a00ac03e831303d1006e00385a3014a2224419926103ba00560088003051a002c01580188027000c008828d001600aca8786092ba61d24283804f000e01ec33140118012001c00680130d3a006c00e93112a1e) (q (ReplayFast.packedGroup 3 0x11402185d10a7e1c4c98983f505e650640318385000d00160098405001e00f403085f1290e0044004800d09920284a3b9447216a2b24017803f0a42002c002870b0e1e05149c0866c80270044004800f007a0034a8b83f10e26010c011800b09921744a5a802e8023003c01e830b0d120fcc0508041029d003e0098d51001a003c004801d17c6007a007c00f06164a1c07483f30e22057a007c0191aa2000400681dd0026000c00e8049003e069c06f90610012288c017400b80c217c404a94870086008ca3b9447260e148401b8611297a082a000c001007a01348ca800b0a42010c389803b00720fc435e81450866) (ReplayFast.packedGroup 1 0x31801b000600040664003974e0ffc00a8001801e00f400080c11aae4cdc02d40018002000c00880090bee003c01e800d290e1c940098405000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39325 : (runProg 6 (evenMask 217) (s39325,get4 s39325 0) p39325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h84 h90 h96 h98 h104 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s39325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7815 u98 98),(R u1 Z3 1)⟩,⟨Z650,(R (R Z4920 u84 84) u127 127),Z650,Z650⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5479 u107 107) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2522 57),Z6981,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z166,Z3837,Z166,Z166⟩,⟨(R u1 Z828 1),(R Z5046 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,(R Z5704 u127 127),Z1794,Z1794⟩,⟨Z2677,Z7159,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,(R (R Z5184 u84 84) u120 120),Z1049,Z1049⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z5844 u48 48) u112 112) u120 120),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7413 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,(R (R (R Z4670 u48 48) u112 112) u127 127),Z522,Z522⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5325 u90 90) u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2213,(R Z6829 u28 28),Z2213,Z2213⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4943 u90 90) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1584 96),Z5528,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7012 u98 98),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z879,(R (R Z5077 u84 84) u90 90),Z879,Z879⟩,⟨Z1827,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1827,Z1827⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7205 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4352,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1077,(R (R Z5206 u90 90) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5871 u124 124) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7454,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z559,(R Z4748 u120 120),Z559,Z559⟩,⟨Z1353,(R (R Z5360 u90 90) u120 120),Z1353,Z1353⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6859 u98 98),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3470,Z7698,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z739 71),(R Z4976 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R (R Z5656 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2635,(R Z7072 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z293,(R Z4119 u127 127),Z293,Z293⟩,⟨Z938,(R (R Z5112 u84 84) u120 120),Z938,Z938⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5773 u48 48) u112 112) u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7254 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R (R Z4486 u48 48) u112 112),Z452,Z452⟩,⟨(R u7 Z1132 7),(R Z5234 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z7499,Z3317,Z3317⟩⟩,⟨⟨Z585,(R Z4794 u90 90),Z585,Z585⟩,⟨Z1384,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1384,Z1384⟩,⟨Z2334,Z6889,Z2334,Z2334⟩,⟨Z3521,(R (R Z7741 u28 28) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z784 u32 32) u48 48),Z5017,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1730,(R Z5686 u127 127),Z1730,Z1730⟩,⟨Z2659,Z7121,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4184 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z980,(R Z5153 u84 84),Z980,Z980⟩,⟨Z1908,(R (R Z5810 u107 107) u127 127),Z1908,Z1908⟩,⟨Z2863,Z7287,Z2863,Z2863⟩⟩,⟨⟨Z488,(R Z4647 u127 127),Z488,Z488⟩,⟨(R u71 Z1171 71),(R (R Z5294 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,Z7584,Z3359,Z3359⟩⟩,⟨⟨Z620,(R Z4867 u127 127),Z620,Z620⟩,⟨Z1458,(R (R Z5411 u90 90) u127 127),Z1458,Z1458⟩,⟨(R Z2423 u48 48),Z6915,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3591,(R Z7767 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7838,(R u1 Z7 1)⟩,⟨Z654,Z4927,Z654,Z654⟩,⟨Z1566,(R (R Z5490 u48 48) u112 112),Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z6985,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z189,Z3859,Z189,Z189⟩,⟨(R u65 Z847 65),(R Z5051 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R (R Z5710 u48 48) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2681,Z7170,Z2681,Z2681⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4291 u90 90),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1056,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1056,Z1056⟩,⟨Z1977,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7436 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4684 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1244 57),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2246,Z6837,Z2246,Z2246⟩,⟨Z3425,(R Z7649 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z707 7),(R Z4948 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u127 127),(R Z5551 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7031,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z269,(R Z3903 u84 84),Z269,Z269⟩,⟨Z909,(R (R Z5084 u84 84) u90 90),Z909,Z909⟩,⟨(R u40 Z1831 40),(R Z5749 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2735,Z7220,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,(R (R Z5215 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7467 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4756 u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z5370 u90 90) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6866,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3475,Z7712,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R Z5660 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,Z7081,Z2644,Z2644⟩⟩,⟨⟨Z297,(R Z4143 u84 84),Z297,Z297⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨Z1871,(R Z5782 u127 127),Z1871,Z1871⟩,⟨Z2826,Z7258,Z2826,Z2826⟩⟩,⟨⟨Z459,(R (R Z4526 u48 48) u112 112),Z459,Z459⟩,⟨(R u7 Z1141 7),(R Z5257 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z6756 u98 98),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3322,Z7518,Z3322,Z3322⟩⟩,⟨⟨Z589,(R (R Z4798 u90 90) u127 127),Z589,Z589⟩,⟨Z1388,(R (R Z5396 u90 90) u127 127),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6893 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3545,(R (R Z7746 u28 28) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z795,(R (R (R Z5022 u48 48) u107 107) u112 112),Z795,Z795⟩,⟨Z1736,(R (R (R Z5690 u48 48) u112 112) u120 120),Z1736,Z1736⟩,⟨Z2663,(R Z7128 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),Z4212,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z989,(R (R (R Z5164 u84 84) u107 107) u127 127),Z989,Z989⟩,⟨Z1919,(R (R Z5819 u48 48) u112 112),Z1919,Z1919⟩,⟨(R Z2874 u120 120),Z7291,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4653 u48 48) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1182,(R Z5300 u120 120),Z1182,Z1182⟩,⟨(R (R Z2186 u98 98) u122 122),Z6802,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3376,(R Z7590 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z626,(R (R Z4884 u48 48) u112 112),Z626,Z626⟩,⟨Z1485,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1485,Z1485⟩,⟨(R (R Z2449 u107 107) u112 112),Z6935,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3610,Z7776,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z664 30),Z4932,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1572,(R Z5496 u120 120),Z1572,Z1572⟩,⟨(R u121 Z2547 121),(R Z6994 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u65 Z854 65),(R Z5059 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1819 40),(R Z5717 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2685,Z7186,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4311 u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1064,(R Z5194 u90 90),Z1064,Z1064⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2962 121),(R Z7444 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R Z4704 u124 124),Z546,Z546⟩,⟨(R u121 Z1277 121),(R (R Z5338 u90 90) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6844 u28 28),Z2256,Z2256⟩,⟨Z3437,Z7684,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z716 7),(R (R Z4959 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1640 96),(R (R Z5566 u48 48) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7042,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z284,(R (R Z4022 u48 48) u112 112),Z284,Z284⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5095 u48 48) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1835 40),(R (R Z5761 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7239,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4394 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1108,Z5225,Z1108,Z1108⟩,⟨(R u40 Z2046 40),Z6728,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7484,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z576,(R (R Z4765 u84 84) u120 120),Z576,Z576⟩,⟨Z1372,(R Z5378 u90 90),Z1372,Z1372⟩,⟨Z2310,Z6880,Z2310,Z2310⟩,⟨Z3500,Z7719,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z754,(R Z4999 u120 120),Z754,Z754⟩,⟨(R u65 Z1701 65),Z5667,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2648,Z7096,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z967 u84 84),(R Z5138 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1894,Z1894⟩,⟨Z2833,(R Z7266 u98 98),Z2833,Z2833⟩⟩,⟨⟨Z467,(R (R Z4564 u48 48) u112 112),Z467,Z467⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,(R Z7529 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z593,(R (R Z4852 u48 48) u112 112),Z593,Z593⟩,⟨Z1392,(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),Z1392,Z1392⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨Z3551,(R Z7752 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z806 u112 112),(R (R Z5029 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1773,(R Z5695 u120 120),Z1773,Z1773⟩,⟨Z2667,(R Z7135 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),Z4239,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z996 u28 28),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1923,(R Z5829 u120 120),Z1923,Z1923⟩,⟨(R u40 Z2884 40),(R Z7343 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z503,(R (R Z4658 u48 48) u112 112),Z503,Z503⟩,⟨Z1201,(R Z5304 u120 120),Z1201,Z1201⟩,⟨Z2196,(R Z6810 u98 98),Z2196,Z2196⟩,⟨Z3384,(R Z7595 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z632,(R (R (R Z4888 u48 48) u112 112) u127 127),Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),Z5449,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6943,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3627,Z7795,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z683,(R Z4936 u127 127),Z683,Z683⟩,⟨Z1579,(R (R Z5506 u120 120) u124 124),Z1579,Z1579⟩,⟨Z2560,(R Z6999 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z868,(R (R Z5070 u84 84) u120 120),Z868,Z868⟩,⟨(R u40 Z1823 40),Z5728,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2695,Z7195,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z366 71),Z4337,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1073,Z1073⟩,⟨(R u7 Z1995 7),(R Z5864 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z7450 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4735 u90 90),Z551,Z551⟩,⟨(R u30 Z1294 30),(R Z5355 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2266,(R Z6848 u98 98),Z2266,Z2266⟩,⟨Z3446,(R Z7693 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z723 7),Z4967,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2623,Z7051,Z2623,Z2623⟩⟩,⟨⟨Z289,Z4075,Z289,Z289⟩,⟨Z921,(R (R Z5106 u84 84) u107 107),Z921,Z921⟩,⟨Z1853,(R (R Z5769 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2761,Z7247,Z2761,Z2761⟩⟩,⟨⟨Z436,(R Z4416 u124 124),Z436,Z436⟩,⟨(R (R Z1126 u94 94) u118 118),Z5230,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6735,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3231,Z7490,Z3231,Z3231⟩⟩,⟨⟨Z580,(R (R Z4777 u48 48) u112 112),Z580,Z580⟩,⟨Z1377,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u61 61),Z6885,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,Z7730,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z780 u48 48),Z5008,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1723,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1723,Z1723⟩,⟨Z2655,Z7117,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4176 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z973,(R (R Z5145 u84 84) u120 120),Z973,Z973⟩,⟨Z1900,(R (R (R (R Z5799 u48 48) u107 107) u112 112) u120 120),Z1900,Z1900⟩,⟨Z2839,Z7272,Z2839,Z2839⟩⟩,⟨⟨Z479,(R (R (R Z4596 u48 48) u107 107) u112 112),Z479,Z479⟩,⟨(R u71 Z1163 71),(R (R Z5285 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,(R Z6785 u98 98),Z2145,Z2145⟩,⟨Z3352,Z7564,Z3352,Z3352⟩⟩,⟨⟨Z597,Z4863,Z597,Z597⟩,⟨Z1447,(R (R Z5406 u90 90) u124 124),Z1447,Z1447⟩,⟨Z2417,Z6906,Z2417,Z2417⟩,⟨Z3572,(R Z7763 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,⟨(R u1 Z819 1),(R (R (R Z5039 u48 48) u112 112) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1789,(R Z5699 u120 120),Z1789,Z1789⟩,⟨Z2671,(R Z7148 u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z333 71),(R Z4259 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1034,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z1034,Z1034⟩,⟨Z1931,(R (R (R Z5840 u48 48) u112 112) u120 120),Z1931,Z1931⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7360 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z514,(R (R (R Z4665 u48 48) u112 112) u124 124),Z514,Z514⟩,⟨(R Z1207 u32 32),(R Z5317 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2206,Z6816,Z2206,Z2206⟩,⟨Z3390,Z7627,Z3390,Z3390⟩⟩,⟨⟨Z644,(R Z4915 u84 84),Z644,Z644⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5457 u48 48) u112 112),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2515 57),(R Z6961 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3637,(R Z7802 u98 98),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7827,(R u1 Z4 1)⟩,⟨Z651,(R Z4921 u90 90),Z651,Z651⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5481 u48 48) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2524 57),(R Z6982 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z178,Z3839,Z178,Z178⟩,⟨(R u65 Z840 65),Z5047,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5705 u120 120) u124 124),Z1797,Z1797⟩,⟨Z2678,Z7167,Z2678,Z2678⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1051,(R (R Z5185 u84 84) u124 124),Z1051,Z1051⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z5845 u48 48) u112 112) u124 124),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z7423,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z525,(R (R (R Z4671 u48 48) u112 112) u127 127),Z525,Z525⟩,⟨Z1235,(R (R Z5326 u90 90) u127 127),Z1235,Z1235⟩,⟨Z2242,(R Z6831 u98 98),Z2242,Z2242⟩,⟨Z3420,Z7634,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4944 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1585 96),(R (R Z5535 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7015 u98 98),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z882,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z882,Z882⟩,⟨Z1828,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1828,Z1828⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7213,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4356,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1078 30),(R (R Z5207 u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2019 71),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z7461 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z561,(R Z4749 u124 124),Z561,Z561⟩,⟨Z1355,(R (R Z5362 u90 90) u127 127),Z1355,Z1355⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6860 u98 98),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3471,Z7701,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z740 71),(R Z4977 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R Z7074 u98 98),Z2640,Z2640⟩⟩,⟨⟨Z294,(R (R Z4127 u84 84) u90 90),Z294,Z294⟩,⟨Z940,(R Z5127 u84 84),Z940,Z940⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5777 u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7255 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R Z4501 u120 120),Z453,Z453⟩,⟨(R u7 Z1135 7),(R Z5249 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7508,Z3318,Z3318⟩⟩,⟨⟨Z586,(R Z4795 u90 90),Z586,Z586⟩,⟨Z1385,(R Z5392 u90 90),Z1385,Z1385⟩,⟨Z2336,Z6890,Z2336,Z2336⟩,⟨Z3522,(R (R Z7742 u28 28) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z785,(R Z5018 u120 120),Z785,Z785⟩,⟨Z1732,(R (R Z5687 u48 48) u112 112),Z1732,Z1732⟩,⟨Z2660,Z7124,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),(R Z4189 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z982,(R (R Z5157 u84 84) u107 107),Z982,Z982⟩,⟨Z1909,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1909,Z1909⟩,⟨Z2864,Z7288,Z2864,Z2864⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4649 u48 48) u112 112),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u71 Z1172 71),(R (R (R Z5295 u48 48) u112 112) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z6795,Z2166,Z2166⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R (R Z4869 u48 48) u107 107) u112 112),Z621,Z621⟩,⟨Z1461,(R (R Z5412 u90 90) u120 120),Z1461,Z1461⟩,⟨(R Z2425 u48 48),Z6916,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3606,(R Z7768 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7849,(R u1 Z9 1)⟩,⟨(R u30 Z655 30),(R Z4928 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1568,(R (R (R Z5491 u48 48) u112 112) u120 120),Z1568,Z1568⟩,⟨(R u121 Z2541 121),Z6988,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z849 65),(R Z5053 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z5712,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2682,Z7171,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z342 7),(R Z4296 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1058,Z1058⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5849 u48 48) u112 112) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2956 121),Z7437,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4691 u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1248 57),(R Z5335 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z6839 u28 28),Z2250,Z2250⟩,⟨Z3427,(R Z7650 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z710 7),(R (R Z4949 u90 90) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1637 96),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7032,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3915,Z270,Z270⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5085 u84 84) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1832,(R (R Z5752 u124 124) u127 127),Z1832,Z1832⟩,⟨Z2738,Z7227,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z421 65),(R Z4367 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1099 u54 54),(R Z5221 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 Z2033 40),(R Z6721 u28 28),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u57 Z3034 57),Z7471,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z573,(R (R Z4759 u84 84) u107 107),Z573,Z573⟩,⟨(R Z1364 u28 28),(R (R Z5371 u90 90) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6867,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3489,Z7714,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z748 71),(R (R Z4995 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1680,(R Z5662 u127 127),Z1680,Z1680⟩,⟨Z2645,Z7082,Z2645,Z2645⟩⟩,⟨⟨Z298,(R Z4144 u84 84),Z298,Z298⟩,⟨Z961,(R (R Z5135 u84 84) u120 120),Z961,Z961⟩,⟨Z1879,(R Z5783 u120 120),Z1879,Z1879⟩,⟨Z2827,Z7262,Z2827,Z2827⟩⟩,⟨⟨Z460,(R (R Z4561 u48 48) u112 112),Z460,Z460⟩,⟨(R u7 Z1143 7),(R (R Z5261 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7519,Z3326,Z3326⟩⟩,⟨⟨Z590,(R (R Z4806 u48 48) u112 112),Z590,Z590⟩,⟨Z1389,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),Z6894,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3546,(R (R Z7747 u28 28) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z796 96),(R Z5025 u107 107),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1738,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1738,Z1738⟩,⟨Z2664,(R (R Z7129 u28 28) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4225 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z992 u28 28),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1920,(R (R (R Z5820 u48 48) u112 112) u120 120),Z1920,Z1920⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7299 u98 98),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4654 u48 48) u112 112),Z493,Z493⟩,⟨Z1183,(R Z5301 u124 124),Z1183,Z1183⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6804,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3378,(R Z7591 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z628,(R (R Z4885 u48 48) u112 112),Z628,Z628⟩,⟨Z1487,(R (R (R Z5416 u90 90) u120 120) u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6936 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3611,Z7778,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z669 30),Z4933,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1574 u32 32),(R Z5502 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2548 121),(R Z6995 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z5063 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1820,Z1820⟩,⟨Z2686,Z7191,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z362 71),Z4321,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,(R Z5196 u90 90),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5854 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R Z7445 u28 28) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R Z4712 u120 120),Z547,Z547⟩,⟨(R u121 Z1279 121),(R (R Z5339 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z6845 u28 28),Z2258,Z2258⟩,⟨Z3441,Z7686,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5567 u48 48) u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z286,(R (R Z4023 u48 48) u112 112),Z286,Z286⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5100 u84 84) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),Z5763,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7240 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4395 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1114,(R Z5226 u107 107),Z1114,Z1114⟩,⟨(R (R u40 Z2051 40) u48 48),Z6732,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7485,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R (R Z4766 u84 84) u124 124),Z577,Z577⟩,⟨Z1373,(R (R Z5379 u90 90) u120 120),Z1373,Z1373⟩,⟨Z2313,Z6881,Z2313,Z2313⟩,⟨Z3501,Z7727,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,(R Z5001 u127 127),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5668,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7097 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z968 u84 84),(R Z5140 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1895,Z1895⟩,⟨Z2834,(R Z7269 u98 98),Z2834,Z2834⟩⟩,⟨⟨Z470,(R Z4587 u127 127),Z470,Z470⟩,⟨(R u7 Z1149 7),(R Z5275 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,Z7537,Z3339,Z3339⟩⟩,⟨⟨Z594,(R Z4856 u120 120),Z594,Z594⟩,⟨Z1393,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1393,Z1393⟩,⟨Z2412,Z6899,Z2412,Z2412⟩,⟨Z3564,(R Z7753 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z155,Z3824,Z155,Z155⟩,⟨Z811,(R (R Z5036 u48 48) u112 112),Z811,Z811⟩,⟨Z1779,(R Z5696 u124 124),Z1779,Z1779⟩,⟨Z2668,(R Z7136 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),(R Z4251 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1924,(R Z5832 u120 120),Z1924,Z1924⟩,⟨Z2885,Z7346,Z2885,Z2885⟩⟩,⟨⟨Z506,(R (R Z4659 u48 48) u112 112),Z506,Z506⟩,⟨(R Z1203 u32 32),(R Z5306 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z635,(R Z4904 u84 84),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),Z5450,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2507,Z6945,Z2507,Z2507⟩,⟨Z3632,(R Z7799 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z689,(R Z4938 u90 90),Z689,Z689⟩,⟨(R u96 Z1580 96),(R (R Z5507 u120 120) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2570,(R Z7000 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z873,(R (R Z5071 u84 84) u124 124),Z873,Z873⟩,⟨(R u40 Z1824 40),(R (R Z5732 u48 48) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7198,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4342 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1074,(R Z5203 u90 90),Z1074,Z1074⟩,⟨(R u7 Z1996 7),(R (R Z5866 u120 120) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7451 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,(R (R Z4744 u48 48) u112 112),Z553,Z553⟩,⟨(R u30 Z1305 30),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2267 u48 48),Z6849,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3447,(R Z7694 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨(R u7 Z725 7),Z4969,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2630,(R Z7060 u98 98),Z2630,Z2630⟩⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,⟨Z924,(R (R (R Z5108 u48 48) u84 84) u112 112),Z924,Z924⟩,⟨Z1854,(R (R Z5770 u48 48) u112 112),Z1854,Z1854⟩,⟨Z2764,(R (R Z7249 u28 28) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z440,(R Z4419 u127 127),Z440,Z440⟩,⟨(R (R Z1127 u94 94) u118 118),Z5231,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R u40 Z2055 40) u48 48),Z6737,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7491 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z581,(R Z4783 u127 127),Z581,Z581⟩,⟨Z1378,(R (R Z5385 u90 90) u107 107),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6886,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3512,Z7731,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z5009 u120 120),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1724,(R (R Z5679 u107 107) u127 127),Z1724,Z1724⟩,⟨Z2656,(R Z7118 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4177 u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z974,(R (R Z5147 u84 84) u127 127),Z974,Z974⟩,⟨Z1902,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1902,Z1902⟩,⟨Z2848,Z7277,Z2848,Z2848⟩⟩,⟨⟨Z481,(R (R Z4621 u48 48) u112 112),Z481,Z481⟩,⟨(R u71 Z1165 71),(R Z5290 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6786,Z2151,Z2151⟩,⟨Z3353,(R Z7568 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z598,Z4864,Z598,Z598⟩,⟨(R u30 Z1449 30),(R (R Z5407 u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2418,(R Z6909 u98 98),Z2418,Z2418⟩,⟨Z3574,(R Z7764 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨(R u1 Z823 1),(R (R (R Z5040 u48 48) u112 112) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5700 u124 124),Z1790,Z1790⟩,⟨Z2673,(R Z7151 u98 98),Z2673,Z2673⟩⟩,⟨⟨Z334,(R Z4260 u90 90),Z334,Z334⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨(R u40 Z1937 40),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2939 57),Z7367,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,(R (R (R Z4666 u48 48) u112 112) u124 124),Z515,Z515⟩,⟨(R Z1208 u32 32),(R (R (R Z5320 u48 48) u90 90) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,Z6817,Z2207,Z2207⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩,⟨⟨Z646,(R Z4916 u84 84),Z646,Z646⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5466 u48 48) u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2516 57),Z6971,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3639,(R Z7812 u98 98),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7829,(R u1 Z5 1)⟩,⟨Z652,Z4923,Z652,Z652⟩,⟨Z1553,(R (R Z5488 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6983,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u65 Z843 65),(R Z5048 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R (R Z5706 u120 120) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2679,Z7168,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,(R (R Z5186 u84 84) u127 127),Z1053,Z1053⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z5846 u48 48) u112 112) u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z7433,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨(R u57 Z1239 57),(R Z5328 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z6832,Z2244,Z2244⟩,⟨Z3422,Z7636,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4945 u48 48) u90 90) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1590,Z5538,Z1590,Z1590⟩,⟨(R (R Z2586 u54 54) u58 58),Z7018,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z887,(R (R Z5082 u84 84) u90 90),Z887,Z887⟩,⟨(R u40 Z1829 40),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2719,Z7216,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),(R Z4359 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,Z5208,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7464 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z564,(R Z4750 u127 127),Z564,Z564⟩,⟨Z1358,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6861 u98 98),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3472,(R Z7705 u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z742 71),(R Z4978 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5658,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z7075,Z2642,Z2642⟩⟩,⟨⟨Z295,(R (R Z4128 u84 84) u90 90),Z295,Z295⟩,⟨Z942,(R Z5128 u84 84),Z942,Z942⟩,⟨(R Z1868 u98 98),Z5779,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2771 u125 125),(R Z7256 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z454,(R Z4504 u120 120),Z454,Z454⟩,⟨(R u7 Z1137 7),Z5250,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7512 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z587,(R (R Z4796 u90 90) u120 120),Z587,Z587⟩,⟨Z1386,(R (R Z5394 u90 90) u120 120),Z1386,Z1386⟩,⟨Z2339,(R Z6891 u28 28),Z2339,Z2339⟩,⟨Z3524,(R (R Z7744 u28 28) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z787 96),(R Z5019 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1734,(R (R Z5688 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2661,Z7125,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),(R Z4192 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z983,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z983,Z983⟩,⟨Z1911,(R (R Z5817 u48 48) u112 112),Z1911,Z1911⟩,⟨(R (R Z2872 u120 120) u127 127),Z7289,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4650 u48 48) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u71 Z1174 71),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6796 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z4876 u48 48) u112 112),Z623,Z623⟩,⟨(R Z1473 u61 61),(R (R Z5413 u90 90) u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2426 u48 48),(R Z6924 u98 98),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3608,(R Z7769 u98 98),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7850,(R u1 Z11 1)⟩,⟨Z657,Z4929,Z657,Z657⟩,⟨Z1569,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6991,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u65 Z851 65),(R (R Z5055 u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z5714 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2683,Z7179,Z2683,Z2683⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4304 u90 90) u120 120),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1060,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1060,Z1060⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2957 121),Z7440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4696,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1274 121),(R Z5336 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2251,(R (R Z6840 u28 28) u98 98),Z2251,Z2251⟩,⟨Z3428,Z7667,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z713 7),(R (R Z4950 u90 90) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1638 96),(R (R Z5559 u48 48) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2610 u98 98) u122 122),Z7034,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨Z271,(R (R Z3947 u48 48) u112 112),Z271,Z271⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z7237,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u40 Z2036 40),(R Z6723 u98 98),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z3059 121),Z7473,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,(R (R (R Z4761 u48 48) u84 84) u112 112),Z574,Z574⟩,⟨(R Z1365 u28 28),(R (R (R Z5375 u48 48) u90 90) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6878,Z2295,Z2295⟩,⟨Z3491,Z7715,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7084,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),(R Z4145 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z964 u84 84),(R (R Z5136 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1883,(R Z5785 u127 127),Z1883,Z1883⟩,⟨Z2830,Z7264,Z2830,Z2830⟩⟩,⟨⟨Z461,(R (R Z4562 u48 48) u112 112),Z461,Z461⟩,⟨(R u7 Z1145 7),(R Z5266 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6760,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7520,Z3328,Z3328⟩⟩,⟨⟨Z591,(R (R Z4819 u48 48) u112 112),Z591,Z591⟩,⟨Z1390,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z6895,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3547,(R Z7750 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z798 96),(R (R Z5026 u107 107) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1765,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1765,Z1765⟩,⟨Z2665,(R Z7133 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4226 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z993,(R Z5168 u84 84),Z993,Z993⟩,⟨Z1921,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1921,Z1921⟩,⟨(R (R Z2876 u120 120) u127 127),Z7300,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z499,(R (R Z4655 u48 48) u112 112),Z499,Z499⟩,⟨Z1189,(R Z5302 u127 127),Z1189,Z1189⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6807,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R (R Z4886 u48 48) u112 112) u120 120),Z629,Z629⟩,⟨Z1490,(R (R Z5424 u48 48) u112 112),Z1490,Z1490⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6938 u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3613,Z7792,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z679,(R Z4934 u120 120),Z679,Z679⟩,⟨(R Z1577 u32 32),(R Z5504 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2550 121),(R Z6997 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,(R (R (R Z5066 u48 48) u84 84) u112 112),Z859,Z859⟩,⟨Z1821,(R Z5721 u107 107),Z1821,Z1821⟩,⟨Z2689,(R Z7192 u28 28),Z2689,Z2689⟩⟩,⟨⟨(R u71 Z363 71),Z4323,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,(R Z5198 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5855 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7446 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z548,(R Z4716 u124 124),Z548,Z548⟩,⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,(R Z6846 u28 28),Z2262,Z2262⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z720 7),(R Z4963 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5568 u48 48) u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2619,Z7046,Z2619,Z2619⟩⟩,⟨⟨Z287,(R (R Z4024 u48 48) u112 112),Z287,Z287⟩,⟨Z917,(R Z5103 u84 84),Z917,Z917⟩,⟨(R u40 Z1837 40),(R Z5765 u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2757,Z7241,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4396 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1123 u94 94),Z5227,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6733,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7486,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4768 u90 90),Z578,Z578⟩,⟨Z1375,(R (R Z5380 u90 90) u124 124),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z6882,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z7728,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z769,(R (R Z5005 u48 48) u112 112),Z769,Z769⟩,⟨(R u65 Z1704 65),(R Z5669 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7103,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),(R Z4168 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R Z5142 u84 84),Z969,Z969⟩,⟨Z1897,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1897,Z1897⟩,⟨Z2836,(R Z7270 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z473,(R (R (R Z4594 u48 48) u107 107) u112 112),Z473,Z473⟩,⟨(R u71 Z1158 71),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),Z6782,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩,⟨⟨Z595,(R Z4857 u124 124),Z595,Z595⟩,⟨(R u96 Z1426 96),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩,⟨Z3568,(R Z7756 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,⟨(R u1 Z814 1),(R (R Z5037 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5697 u127 127),Z1787,Z1787⟩,⟨Z2669,Z7141,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),(R Z4255 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1030,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z1030,Z1030⟩,⟨(R u40 Z1925 40),(R (R Z5836 u120 120) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2888 40),Z7349,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z509,(R (R (R Z4662 u48 48) u112 112) u120 120),Z509,Z509⟩,⟨Z1205,(R Z5307 u120 120),Z1205,Z1205⟩,⟨Z2200,Z6814,Z2200,Z2200⟩,⟨Z3386,(R Z7605 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z637,(R (R Z4905 u84 84) u90 90),Z637,Z637⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5451 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6955,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7800 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z699 u94 94),(R Z4940 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1581 96),(R (R Z5508 u124 124) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z7002,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z875,(R (R Z5072 u84 84) u127 127),Z875,Z875⟩,⟨(R u40 Z1825 40),(R (R Z5733 u48 48) u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7200,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4344 u48 48) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1075,(R Z5204 u90 90),Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R (R Z5868 u124 124) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7452 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,Z4746,Z555,Z555⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5357 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2268 u48 48),Z6852,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3449,(R Z7695 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z733 71),(R (R Z4972 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5576 u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2632,Z7061,Z2632,Z2632⟩⟩,⟨⟨Z291,(R (R Z4094 u48 48) u112 112),Z291,Z291⟩,⟨Z926,(R Z5110 u84 84),Z926,Z926⟩,⟨Z1864,(R (R (R Z5771 u48 48) u112 112) u120 120),Z1864,Z1864⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7250 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z443,Z4469,Z443,Z443⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5232 u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6738 u28 28),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7494,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R Z4785 u90 90),Z582,Z582⟩,⟨Z1379,(R (R (R Z5387 u90 90) u107 107) u120 120),Z1379,Z1379⟩,⟨(R Z2321 u61 61),Z6887,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,(R Z7739 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3799,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z5014 u48 48) u112 112),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1726,(R (R Z5680 u48 48) u112 112),Z1726,Z1726⟩,⟨Z2657,Z7119,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4179 u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z976,(R (R (R Z5150 u48 48) u84 84) u112 112),Z976,Z976⟩,⟨Z1903,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z1903,Z1903⟩,⟨Z2850,Z7281,Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4622 u48 48) u112 112),Z484,Z484⟩,⟨(R u71 Z1167 71),(R (R Z5292 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6789,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4865 u120 120),Z599,Z599⟩,⟨(R u30 Z1450 30),(R Z5408 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2420,Z6910,Z2420,Z2420⟩,⟨Z3575,(R Z7765 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,⟨(R u1 Z825 1),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R Z5701 u127 127),Z1791,Z1791⟩,⟨Z2674,Z7154,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z335 7),(R Z4267 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R (R Z5180 u84 84) u120 120),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5842 u48 48) u112 112) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7370 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,(R (R (R Z4667 u48 48) u112 112) u124 124),Z518,Z518⟩,⟨(R u96 Z1210 96),(R Z5322 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2210,(R Z6821 u98 98),Z2210,Z2210⟩,⟨Z3413,Z7629,Z3413,Z3413⟩⟩,⟨⟨Z647,(R Z4917 u84 84),Z647,Z647⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5469,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7813 u98 98),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7831,(R u1 Z6 1)⟩,⟨Z653,Z4925,Z653,Z653⟩,⟨Z1564,(R (R Z5489 u48 48) u112 112),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R Z6984 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3858,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z845 65),(R Z5050 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R (R Z5707 u124 124) u127 127),Z1814,Z1814⟩,⟨Z2680,Z7169,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,(R (R Z5187 u84 84) u120 120),Z1054,Z1054⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7435,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z540,Z4679,Z540,Z540⟩,⟨(R u57 Z1242 57),(R Z5330 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6835,Z2245,Z2245⟩,⟨Z3424,Z7639,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z705,(R Z4947 u90 90),Z705,Z705⟩,⟨Z1591,(R (R Z5544 u48 48) u112 112),Z1591,Z1591⟩,⟨Z2590,Z7021,Z2590,Z2590⟩⟩,⟨⟨Z268,Z3895,Z268,Z268⟩,⟨Z897,(R (R Z5083 u84 84) u90 90),Z897,Z897⟩,⟨(R u40 Z1830 40),(R Z5747 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2732,(R Z7217 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z415 65),(R Z4360 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7465 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4754 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,(R Z5368 u90 90),Z1361,Z1361⟩,⟨(R (R Z2292 u107 107) u124 124),Z6865,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3473,(R Z7708 u98 98),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z745 71),Z4992,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5659,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7078,Z2643,Z2643⟩⟩,⟨⟨Z296,(R Z4131 u84 84),Z296,Z296⟩,⟨Z943,(R (R (R Z5131 u48 48) u84 84) u112 112),Z943,Z943⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5780 u120 120),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2825,(R Z7257 u98 98),Z2825,Z2825⟩⟩,⟨⟨Z456,(R (R Z4525 u48 48) u112 112),Z456,Z456⟩,⟨(R u7 Z1139 7),(R (R Z5251 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z6754 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨Z588,(R (R Z4797 u90 90) u124 124),Z588,Z588⟩,⟨Z1387,(R (R Z5395 u90 90) u124 124),Z1387,Z1387⟩,⟨(R (R Z2342 u110 110) u125 125),Z6892,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,(R (R Z7745 u28 28) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z790 96),(R Z5020 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1735,(R (R Z5689 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2662,Z7127,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),Z4200,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z986,(R (R (R Z5163 u84 84) u107 107) u124 124),Z986,Z986⟩,⟨Z1914,(R (R Z5818 u48 48) u112 112),Z1914,Z1914⟩,⟨(R (R Z2873 u120 120) u127 127),Z7290,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4651 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z1175 71),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6799,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3375,(R (R Z7589 u28 28) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R Z4883 u48 48) u112 112),Z625,Z625⟩,⟨Z1484,(R (R Z5414 u90 90) u127 127),Z1484,Z1484⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6925,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3609,(R Z7772 u98 98),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7851,(R u1 Z12 1)⟩,⟨Z663,(R (R Z4930 u48 48) u112 112),Z663,Z663⟩,⟨Z1571,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2544 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z192 u84 84),Z3862,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u65 Z853 65),(R (R Z5057 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5715 u124 124),Z1818,Z1818⟩,⟨Z2684,Z7185,Z2684,Z2684⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4308 u90 90) u124 124),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1062,(R Z5193 u90 90),Z1062,Z1062⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2961 121),Z7443,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4700 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5337 u90 90) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R Z6841 u28 28),Z2252,Z2252⟩,⟨Z3430,Z7672,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z714 7),(R (R Z4951 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5563 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7038,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z272,(R (R Z4021 u48 48) u112 112),Z272,Z272⟩,⟨(R Z913 u84 84),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,(R (R Z5759 u107 107) u124 124),Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7238 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4393 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨(R u40 Z2042 40),Z6724,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7483,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4762 u84 84),Z575,Z575⟩,⟨Z1369,(R Z5377 u90 90),Z1369,Z1369⟩,⟨Z2306,Z6879,Z2306,Z2306⟩,⟨Z3498,Z7717,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z751 71),Z4998,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R (R Z5665 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z7093,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),(R Z4147 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z966 u84 84),(R (R Z5137 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R (R Z5787 u120 120) u127 127),Z1893,Z1893⟩,⟨Z2832,(R Z7265 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z462,(R (R Z4563 u48 48) u112 112),Z462,Z462⟩,⟨(R u7 Z1146 7),(R (R Z5270 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,(R Z7522 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z592,(R (R Z4842 u48 48) u112 112),Z592,Z592⟩,⟨Z1391,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1391,Z1391⟩,⟨(R Z2347 u125 125),Z6897,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7751 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z801 96),(R (R Z5028 u107 107) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1770,Z5693,Z1770,Z1770⟩,⟨Z2666,(R Z7134 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4227 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z994 u28 28),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1922,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1922,Z1922⟩,⟨(R Z2877 u127 127),(R Z7322 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z500,(R (R Z4657 u48 48) u112 112),Z500,Z500⟩,⟨Z1195,Z5303,Z1195,Z1195⟩,⟨Z2194,(R Z6808 u28 28),Z2194,Z2194⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z631,(R (R (R Z4887 u48 48) u112 112) u124 124),Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5447 u48 48) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6939,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3620,Z7793,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z680,(R Z4935 u124 124),Z680,Z680⟩,⟨(R Z1578 u32 32),(R Z5505 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2551 121),(R Z6998 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,(R Z5067 u84 84),Z864,Z864⟩,⟨Z1822,(R (R Z5725 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2690,(R Z7194 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z365 71),Z4325,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,(R Z5200 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R (R Z5860 u120 120) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7449 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z550,Z4734,Z550,Z550⟩,⟨(R Z1282 u90 90),(R Z5353 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2264 u48 48),(R Z6847 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3445,(R Z7691 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z722 7),(R Z4965 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1649 96),(R (R (R Z5569 u48 48) u112 112) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2620,Z7049,Z2620,Z2620⟩⟩,⟨⟨Z288,Z4067,Z288,Z288⟩,⟨Z919,(R Z5104 u84 84),Z919,Z919⟩,⟨Z1852,(R (R Z5768 u48 48) u112 112),Z1852,Z1852⟩,⟨Z2758,Z7244,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),Z4399,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5228 u48 48) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u40 Z2053 40),Z6734,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7487,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z579,Z4774,Z579,Z579⟩,⟨Z1376,(R (R Z5381 u90 90) u127 127),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),Z6884,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,Z7729,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z779 u32 32),Z5007,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1706 u98 98),(R Z5671 u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2652,Z7107,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z971,(R Z5144 u84 84),Z971,Z971⟩,⟨Z1899,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1899,Z1899⟩,⟨Z2838,(R Z7271 u98 98),Z2838,Z2838⟩⟩,⟨⟨Z477,(R (R (R Z4595 u48 48) u107 107) u112 112),Z477,Z477⟩,⟨(R u71 Z1161 71),(R (R Z5284 u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6783 u28 28),Z2136,Z2136⟩,⟨Z3351,Z7562,Z3351,Z3351⟩⟩,⟨⟨Z596,(R (R Z4861 u48 48) u112 112),Z596,Z596⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5405 u90 90) u120 120),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2415,Z6902,Z2415,Z2415⟩,⟨Z3570,(R Z7757 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨(R u1 Z817 1),(R (R Z5038 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5698,Z1788,Z1788⟩,⟨Z2670,(R Z7145 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),(R Z4256 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z1032,Z1032⟩,⟨(R u40 Z1928 40),(R (R Z5839 u48 48) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2897 40),(R Z7359 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z512,(R (R (R Z4663 u48 48) u112 112) u120 120),Z512,Z512⟩,⟨(R Z1206 u32 32),(R Z5313 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2202,Z6815,Z2202,Z2202⟩,⟨Z3388,(R Z7609 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R (R Z4914 u48 48) u84 84) u112 112),Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z5453 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),Z6957,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7801 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4942 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u96 Z1582 96),(R (R Z5525 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7009 u98 98),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z877,(R (R Z5074 u84 84) u90 90),Z877,Z877⟩,⟨Z1826,(R (R Z5734 u48 48) u112 112),Z1826,Z1826⟩,⟨(R (R Z2715 u84 84) u120 120),Z7201,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z387,Z4348,Z387,Z387⟩,⟨Z1076,(R (R Z5205 u90 90) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R Z5869 u120 120) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z7453 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,Z4747,Z557,Z557⟩,⟨Z1341,(R Z5358 u90 90),Z1341,Z1341⟩,⟨Z2283,(R Z6856 u98 98),Z2283,Z2283⟩,⟨Z3469,(R Z7696 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z736 71),Z4975,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5653,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2634,Z7071,Z2634,Z2634⟩⟩,⟨⟨Z292,Z4107,Z292,Z292⟩,⟨Z935,(R Z5111 u84 84),Z935,Z935⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5772 u48 48) u112 112) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7253 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4472,Z450,Z450⟩,⟨Z1129,(R Z5233 u124 124),Z1129,Z1129⟩,⟨Z2083,(R Z6740 u98 98),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z7497,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R (R (R Z4792 u48 48) u90 90) u112 112),Z583,Z583⟩,⟨Z1381,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1381,Z1381⟩,⟨Z2332,Z6888,Z2332,Z2332⟩,⟨Z3519,(R Z7740 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R (R Z783 u32 32) u48 48),Z5016,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1729,Z5683,Z1729,Z1729⟩,⟨Z2658,(R Z7120 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4180 u84 84) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z977,(R Z5151 u84 84),Z977,Z977⟩,⟨Z1905,(R (R Z5806 u107 107) u127 127),Z1905,Z1905⟩,⟨Z2851,Z7282,Z2851,Z2851⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4623 u48 48) u112 112),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1169 71),(R (R Z5293 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6790,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z7581,Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4866 u124 124),Z615,Z615⟩,⟨(R u30 Z1455 30),(R (R Z5409 u90 90) u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2422 u48 48),Z6911,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3579,(R Z7766 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3835,Z165,Z165⟩,⟨(R u1 Z827 1),(R Z5045 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1792,(R Z5702 u120 120),Z1792,Z1792⟩,⟨Z2675,Z7157,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),(R Z4271 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1047,(R (R Z5181 u84 84) u124 124),Z1047,Z1047⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R Z5843 u48 48) u112 112),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7409,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,(R (R (R Z4668 u48 48) u112 112) u124 124),Z519,Z519⟩,⟨(R u96 Z1222 96),(R (R Z5324 u90 90) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2212,Z6822,Z2212,Z2212⟩,⟨Z3415,Z7630,Z3415,Z3415⟩⟩,⟨⟨Z649,(R (R Z4918 u84 84) u120 120),Z649,Z649⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2521 57),Z6978,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,(R Z7814 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39325 ok39325)
