import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s43463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 6494019616045590200356) (lf 57349)) (node (lf 10477894764999764770828) (lf 837769595577647158) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136902151184567) (lf 1008916274136809512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745107) (lf 1103472078591655956) (lf 1745107) (lf 1745107))) (node (node (lf 79791760605869320014209030) (lf 3391797) (lf 114361558040656) (lf 79791760605869320014209030)) (node (lf 7084274890716363292816) (lf 1008922874092453972) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356162593) (lf 1008908577555300404) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312652513886286) (lf 6051252706886319079432) (lf 1576312652513886286) (lf 1576312652513886286))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 10920688686960707141640) (lf 1008889885857579032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 6493992581253686394892) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671562903) (lf 1053928084040663068) (lf 10671562903) (lf 10671562903)) (node (lf 11879702699) (lf 9150449837458353291292) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456714) (lf 8412697194487219961932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 7305703369191469744150) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335429) (lf 3178773) (lf 882806693175001126) (lf 1335429)) (node (lf 1302559) (lf 918836587893719098) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 1008926169741606952) (lf 105016045559979) (lf 105016045559979)) (node (lf 134154714382484) (lf 134702523777060) (lf 134154714382484) (lf 134154714382484))) (node (node (lf 1400971) (lf 3277119) (lf 1400971) (lf 1400971)) (node (lf 15235080355) (lf 1117012562409111563) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 1117009263874179124) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827035) (lf 7010555456314998652936) (lf 1827035) (lf 1827035))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 9150485864056349065240) (lf 129205167022243) (lf 129205167022243)) (node (lf 8486430125394151096454) (lf 8043681241621995257920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016361) (lf 101164465717260) (lf 8121016361) (lf 8121016361))) (node (node (lf 48929945329673) (lf 123151745089543) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477615) (lf 9150539909450900865052) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 8486511196778003169364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 6272631660065350516762) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630585349) (lf 3326235) (lf 7674638261661448142890) (lf 4630585349)) (node (lf 12819095707) (lf 981890277923356683) (lf 12819095707) (lf 12819095707)) (node (lf 12953559197) (lf 7822239236948668891180) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769417) (lf 134702926594110) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125355869642914) (lf 1053968763756265483) (lf 125355869642914) (lf 125355869642914)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 5682263784414951669772) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7748434236364146507923) (lf 981868287690473483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 774704900767809564) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 8634085138372831739968) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 828750302298767380) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 828750302635262088) (lf 918828887084204043) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959857203) (lf 1026915279751708712) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 87046201075363972919787536) (lf 954875276826345483) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691405471) (lf 8265096202707324796972) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060489244874) (lf 5682227753418909384712) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1302673) (lf 3227993) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 837753097467265048) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342723) (lf 8634031089679745056822) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 6272568601973985820684) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 702645114753925252) (lf 837755296490422283) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8486484168583169130568) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 7453367392674450538516) (lf 15906726093) (lf 15906726093))) (node (node (lf 120409073868947) (lf 112159514787892) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091763) (lf 1035927976698888232) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510223433) (lf 1103490769484300296) (lf 6510223433) (lf 6510223433)) (node (lf 2105569) (lf 8781442900588476366880) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 7010555471708161441828) (lf 548869)) (node (lf 86322065875085) (lf 954863185889493046) (lf 86322065875085) (lf 86322065875085)) (node (lf 136352328261814) (lf 1117002666804314152) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794259) (lf 1103489670777962516) (lf 1794259) (lf 1794259))) (node (node (lf 684626317392527492) (lf 3359031) (lf 891817185730150462) (lf 684626317392527492)) (node (lf 8265006124671624741008) (lf 1053958870366240852) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421881) (lf 918844280247222324) (lf 106115691421881) (lf 106115691421881)) (node (lf 1576312652513787934) (lf 6493992579054663139336) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 5435957257) (lf 3539307) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 8264961083723387158552) (lf 58827831861283) (lf 58827831861283)) (node (lf 12027628456416746422278) (lf 8043735281518988918842) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 828753600296828940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12282159251) (lf 9328558120) (lf 12282159251) (lf 12282159251)) (node (lf 11745452199) (lf 8265042150715703230492) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 8634085144969901506636) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 936849887629803542) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1335431) (lf 3326229) (lf 101166210547750) (lf 1335431)) (node (lf 6375612447) (lf 981886982677020730) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 1117012562409111592) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966907031) (lf 1103492970386636836) (lf 14966907031) (lf 14966907031))) (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 1117012562409111604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826975) (lf 909828288926007304) (lf 1826975) (lf 1826975))) (node (node (lf 1543675923) (lf 9060024331) (lf 1543675923) (lf 1543675923)) (node (lf 8633913990596238000266) (lf 8265096191712208519192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4899528773) (lf 8043699256020504772672) (lf 4899528773) (lf 4899528773)) (node (lf 8121000009) (lf 5903633724897170210836) (lf 8121000009) (lf 8121000009))) (node (node (lf 101715094462613) (lf 125353654517800) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362477609) (lf 8412724189696705167388) (lf 4362477609) (lf 4362477609)) (node (lf 936861435992506508) (lf 8634103163766457532500) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 828753601236353050) (lf 2007269) (lf 2007269)))) (node (node (node (lf 2483200005) (lf 3244321) (lf 8781532978078582079530) (lf 2483200005)) (node (lf 14966841503) (lf 1008911878976176192) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691792317210304249880) (lf 1103490773108179006) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (node (lf 125355869642884) (lf 1117021358502264843) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161633475) (lf 7822320307239519846454) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683))) (node (node (lf 46732801155093) (lf 1053925884748972056) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460059301) (lf 900805692213231644) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416009) (lf 7822338331533634011208) (lf 5436416009) (lf 5436416009)) (node (lf 130307900334251) (lf 828752501322055700) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 50031738740763) (lf 981879286095626284) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 116553870114856) (lf 12282388627) (lf 12282388627)) (node (lf 14027448519) (lf 8634112177562782056544) (lf 14027448519) (lf 14027448519)) (node (lf 1941693) (lf 855768597501820954) (lf 1941693) (lf 1941693)))) (node (node (node (lf 581639) (lf 3260715) (lf 7674755358550294872112) (lf 581639)) (node (lf 123705863954585) (lf 1008918473160097803) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575607) (lf 8265123224305089069100) (lf 12953575607) (lf 12953575607)) (node (lf 999919527894007962) (lf 7010393326728413020168) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1433739) (lf 3490139) (lf 1433739) (lf 1433739)) (node (lf 1035927981531652230) (lf 954846689523728408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840311491) (lf 8486484158687564480566) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681093) (lf 6493947545257412608012) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 954848892909928580) (lf 900805692213133323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8707709976289488437388) (lf 1026906483658752028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291233317385855918090) (lf 9150593976835685220424) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 7674755343157132083220) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043618171440365453450) (lf 119856096297012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015777091735) (lf 1008908577555300392) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 1103512759717183496) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248821441) (lf 936849888300892192) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 1071957877390688292) (lf 286731)) (node (lf 103914654638229) (lf 1026920777309929483) (lf 103914654638229) (lf 103914654638229)) (node (lf 136352328261784) (lf 1026932871938015272) (lf 136352328261784) (lf 136352328261784)) (node (lf 14698569875) (lf 1103472079396962336) (lf 14698569875) (lf 14698569875))) (node (node (lf 900803498022609030) (lf 3359035) (lf 7674755369545411149892) (lf 900803498022609030)) (node (lf 2885984291) (lf 1008926172358901850) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 1008918473160097844) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 6494001586253917896712) (lf 15101321435) (lf 15101321435))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 9150422813661565763608) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736546106338197510) (lf 8265123232001670463546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008761233574) (lf 7010528436916257636364) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 18143619768341) (lf 102263909990440) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 9150621000632472748108) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1071939182068957206) (lf 974899) (lf 974899)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7674737338654227218470) (lf 1335443)) (node (lf 4228112407) (lf 1116994970222805003) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221082) (lf 1117015860944044072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14899789974) (lf 134702523793446) (lf 14899789974) (lf 14899789974))) (node (node (lf 81000834017453136398098442) (lf 3547567) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528357437477) (lf 1117015860944044043) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602263833815416992) (lf 1117015860944044084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 7305766411889671651336) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403094675) (lf 136348770959367) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131661) (lf 9150566928849641881624) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 991273) (lf 8781325800401094754324) (lf 991273) (lf 991273))) (node (node (lf 88520954912905) (lf 136348502523944) (lf 88520954912905) (lf 88520954912905)) (node (lf 864788446912544912) (lf 8486529180390187106332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 891813893100847152) (lf 10000343173)) (node (lf 18143888220177) (lf 1116998268757737483) (lf 18143888220177) (lf 18143888220177)) (node (lf 34638576148527) (lf 7527172396562072010796) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 134703462678598) (lf 1794139) (lf 1794139))) (node (node (lf 385035) (lf 3342667) (lf 385035) (lf 385035)) (node (lf 56628540153895) (lf 7084252369413516525592) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505183301) (lf 7822338321638029361206) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7231790286609372577804) (lf 15772459235) (lf 15772459235))) (node (node (lf 83418980840614172431630340) (lf 85764591550475) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130303739125901) (lf 1008892084880736284) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 8043735289215570313288) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 7674638249566820237332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85232590957989897410068490) (lf 1035922479140667403) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 169328347856932) (lf 126450682724392) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 17248805055) (lf 6272631663363885400096) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1630343) (lf 3440941) (lf 104465953390654) (lf 1630343)) (node (lf 123705863938201) (lf 1035940073810214988) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309471) (lf 8486511174787770613804) (lf 105015911309471) (lf 105015911309471)) (node (lf 745501) (lf 828744803935240200) (lf 745501) (lf 745501))) (node (node (lf 1695879) (lf 3277151) (lf 1695879) (lf 1695879)) (node (lf 2751782949) (lf 1053925882802274328) (lf 2751782949) (lf 2751782949)) (node (lf 125908377215173) (lf 8486511180285328752694) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 7453178237092054122508) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 84022336846697872777953286) (lf 954848892238331932) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 7822257242551085383708) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 9150639012831959007304) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833839) (lf 5903651740395191353366) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143888236557) (lf 125353654517812) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617327796375) (lf 1008911876090232872) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085524113) (lf 1103478675124649996) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 8781532972581023940640) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 8781415882289246978086) (lf 548899)) (node (lf 846764701413228692) (lf 1116992772475125814) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629402) (lf 1026937269984591912) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 117112149942421) (lf 1103492970118201376) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 352267) (lf 3506491) (lf 936857580050448454) (lf 352267)) (node (lf 12013838499) (lf 1026940568519524363) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171377) (lf 1008922871206674484) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 6494019600652427411464) (lf 15101321375) (lf 15101321375))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 8265042148516679974936) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 8486529196882861523002) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016421) (lf 855785093665898508) (lf 8121016421) (lf 8121016421))) (node (node (lf 48930482233367) (lf 116553870016523) (lf 48930482233367) (lf 48930482233367)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724082829) (lf 8486484175180238897236) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 7010483408616565243930) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 3195163) (lf 7010555475006696325162) (lf 1089541)) (node (lf 10805829783) (lf 900825487919087680) (lf 10805829783) (lf 10805829783)) (node (lf 12953559227) (lf 1117021358502264872) (lf 12953559227) (lf 12953559227)) (node (lf 53332287332377) (lf 1103492971191943216) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95118293049477) (lf 3260741) (lf 95118293049477) (lf 95118293049477)) (node (lf 88255274378863047984037892) (lf 1053967664244621323) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 1117019159478976564) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8781541966586139164680) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12013723795) (lf 83572212269080) (lf 12013723795) (lf 12013723795)) (node (lf 1351106279510458404) (lf 9150593950447406153752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852101) (lf 8265123235300205346880) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 7010456383720266088468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 720660063086346376) (lf 94567328546860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105564995960976) (lf 837764092583575592) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 140754200461496) (lf 8191120065332397817882) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 1071957878195994672) (lf 11074117765)) (node (lf 53330676293657) (lf 1008916274136809483) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732417495893667069982) (lf 7822338316140471222316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066955) (lf 1103512764146368586) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647215) (lf 3260753) (lf 647215) (lf 647215)) (node (lf 88859811120685952419553286) (lf 8486204919017992585240) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 8043735279319965663286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 666609716570521612) (lf 15504007363) (lf 15504007363))) (node (node (lf 86321931657349) (lf 85765396856843) (lf 86321931657349) (lf 86321931657349)) (node (lf 130304007577741) (lf 774704901304713244) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 8634031099575349706824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458493610) (lf 101165002588180) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 120407060603027) (lf 100059182432267) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 918834384642424872) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 17181687998) (lf 828759099197227040) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 936857586492899398) (lf 79790579942186610048679940)) (node (lf 106113677861009) (lf 981901276059746388) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819292335) (lf 9150620983040286703660) (lf 12819292335) (lf 12819292335)) (node (lf 696397) (lf 6493947543058389352456) (lf 696397) (lf 696397))) (node (node (lf 7600842271574581133446) (lf 3391845) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26940786647049) (lf 9150359763266782461976) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 9150620988537844842550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 6272613637970259607564) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10256632915856606773254) (lf 1008892087766876188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 8486457149184428113996) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 8781370837496880168982) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 128652189450292) (lf 18143888187405) (lf 18143888187405)) (node (lf 828762948696850582) (lf 1116998268757737512) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1008921229322190992) (lf 1103496267310956556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 7010528450110397169700) (lf 90117)) (node (lf 88521223397525) (lf 864791188308672523) (lf 88521223397525) (lf 88521223397525)) (node (lf 136901614297241) (lf 1026930672914726952) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698586323) (lf 1103475377126588436) (lf 14698586323) (lf 14698586323))) (node (node (lf 110510650499205) (lf 3424565) (lf 1071971072872398928) (lf 110510650499205)) (node (lf 8264866511433774596240) (lf 1026937269984591883) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 175926223028272) (lf 1116994970222805044) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 6125039683181291503624) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 1026904284635496472) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9150485882748046737466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 7010501415318493364236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12282175639) (lf 1116978477548142603) (lf 12282175639) (lf 12282175639)) (node (lf 11879702695) (lf 7527172387765978988572) (lf 11879702695) (lf 11879702695)) (node (lf 8634058123378647646346) (lf 9150566957436944203852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 7674638250666331865110) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1597573) (lf 3195157) (lf 891813892429758502) (lf 1597573)) (node (lf 2214846491) (lf 954865381221548043) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 1026940568519524392) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967005383) (lf 1103486373316771876) (lf 14967005383) (lf 14967005383))) (node (node (lf 1663115) (lf 3309887) (lf 1663115) (lf 1663115)) (node (lf 12013887651) (lf 1117012563684425818) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695649) (lf 1008926169741606964) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 7674638242969750470664) (lf 14967070879) (lf 14967070879))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 8486421091800106762264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 991333) (lf 1071957875780075532) (lf 991333) (lf 991333))) (node (node (lf 48930482233353) (lf 123154362794024) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737416605737) (lf 8265123215508996046876) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 8634085149367948017748) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 6493992588950267789338) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 855785095679164458) (lf 1409392645)) (node (lf 14966579355) (lf 981890281211904064) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 8264961094718503436332) (lf 12684992669) (lf 12684992669)) (node (lf 53332287234073) (lf 134703329247300) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1026915284114751620) (lf 1117019159478976523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 7822284278442500816950) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668512) (lf 5903624713299868942348) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1220629) (lf 981868290979348504) (lf 1220629) (lf 1220629)) (node (lf 103915728511147) (lf 85765396955164) (lf 103915728511147) (lf 103915728511147)) (node (lf 4899512329) (lf 9150593972437638709312) (lf 4899512329) (lf 4899512329)) (node (lf 131407546245323) (lf 7010483405318030360596) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1269787) (lf 954857684640038923) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 1035922479140667432) (lf 3959873587) (lf 3959873587)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 936849887898239002) (lf 2105533) (lf 2105533)))) (node (node (node (lf 73735) (lf 3162411) (lf 8781532981377116962864) (lf 73735)) (node (lf 88521357631641) (lf 954875280517398604) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 8412670155297269645356) (lf 12953575611) (lf 12953575611)) (node (lf 122060489244826) (lf 5903588682303826657288) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1433745) (lf 3277145) (lf 1433745) (lf 1433745)) (node (lf 819750800901554310) (lf 864774695634141208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853827) (lf 9150539923744552026166) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 6051225687487578062860) (lf 1876069) (lf 1876069))) (node (node (lf 7822122132367603810436) (lf 837755301926486044) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707655931444491223180) (lf 954848888547082268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979623499) (lf 9150566955237920948296) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 7674728321559367811092) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 116553870114827) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107957927) (lf 900822184887795752) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553310987325458780586000) (lf 1103492968507588616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105537) (lf 855785095008075808) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 8781442902787499622436) (lf 155655)) (node (lf 103914386186389) (lf 981884780365135883) (lf 103914386186389) (lf 103914386186389)) (node (lf 1116998273120780440) (lf 954875276826345512) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728707) (lf 1103490770289606676) (lf 1728707) (lf 1728707))) (node (node (lf 7379382255801213173892) (lf 3408183) (lf 936853182003937342) (lf 7379382255801213173892)) (node (lf 8265006124671490523280) (lf 1117009264881107028) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421873) (lf 1008916274136809524) (lf 106115691421873) (lf 106115691421873)) (node (lf 1576312102422429726) (lf 828752500516749320) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 9150404799263056248856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217785703672605851654) (lf 8265096210403906191418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7305658327697637818380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12282224791) (lf 100059182333963) (lf 12282224791) (lf 12282224791)) (node (lf 12819226795) (lf 9150485866255372320796) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 663601) (lf 101165136805910) (lf 663601) (lf 663601)))) (node (node (node (lf 1204363) (lf 3162391) (lf 999900283486847014) (lf 1204363)) (node (lf 2080595991) (lf 1008908580441292858) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 1026943867054456872) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888326) (lf 1103496268921569316) (lf 14899888326) (lf 14899888326))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29139809902627) (lf 1035951068926492768) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602264933595545760) (lf 1026943867054456884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297))) (node (node (lf 1812111379) (lf 102263909990407) (lf 1812111379) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 8412670144302153367576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 8120999977) (lf 6493929535256949604372) (lf 8120999977) (lf 8120999977))) (node (node (lf 88520954929289) (lf 126450682626059) (lf 88520954929289) (lf 88520954929289)) (node (lf 91880723694654925561987088) (lf 8486511165991677591580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1062963875027697804) (lf 9150611997831264501844) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 7305658335394219212826) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 8781541985277836836906) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 1026926274868150283) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244527) (lf 8265006130714777223212) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900403601361141784) (lf 134702925807678) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (node (lf 1368103) (lf 1117021359777448042) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939))) (node (node (lf 46732801187861) (lf 1053925885017407512) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 918820090991149084) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286921) (lf 8043699260418551283784) (lf 5973286921) (lf 5973286921)) (node (lf 130307900137643) (lf 828753600833699860) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 85231410240267290920763402) (lf 1008900880973791243) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824099) (lf 119852807651368) (lf 12550824099) (lf 12550824099)) (node (lf 14966989007) (lf 9150621011627589025888) (lf 14966989007) (lf 14966989007)) (node (lf 140753864851644) (lf 909811793030365210) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1122439) (lf 3309867) (lf 936845485422542896) (lf 1122439)) (node (lf 123708011454623) (lf 1008918476045942860) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 8634058105779951190060) (lf 12953575599) (lf 12953575599)) (node (lf 794715) (lf 5682263782215928414216) (lf 794715) (lf 794715))) (node (node (lf 1695883) (lf 3162463) (lf 1695883) (lf 1695883)) (node (lf 8486322024707295297670) (lf 981868287690604568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182403) (lf 8634058111277509328950) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 828747003226963980) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 954848893111279748) (lf 918820090991050763) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1433647) (lf 1035913683047710748) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 8486529204579442917448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 8781559987581718446100) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539877081226) (lf 123154362794036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107859607) (lf 900825483422728232) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 1103463281961631756) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 101165807894560) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 6494019617145101828134) (lf 548875)) (node (lf 103914654638221) (lf 1053942375476805643) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 1117004865827602472) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 1103478676466827296) (lf 1744981) (lf 1744981))) (node (node (lf 1138699) (lf 3391803) (lf 8781587035567761784900) (lf 1138699)) (node (lf 2886000675) (lf 1008926169741606923) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1053954470104891444) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 828753600028393480) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 8412580072309605793816) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512067) (lf 9150566947541339553850) (lf 13490512067) (lf 13490512067)) (node (lf 130857387475110) (lf 7453250294686092181516) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 13745439023113) (lf 105557411561483) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 5436448781) (lf 9150639015030982262860) (lf 5436448781) (lf 5436448781)) (node (lf 811091) (lf 6125039693076896153626) (lf 811091) (lf 811091)))) (node (node (node (lf 1597587) (lf 3293463) (lf 8781541983078813581350) (lf 1597587)) (node (lf 6375596055) (lf 1116994971498381370) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 1035953265466703912) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122059885166742) (lf 134701315194918) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (node (lf 55528894308389) (lf 1117015862219309152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 1035953265466703924) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 7453340364479616499720) (lf 6510223393) (lf 6510223393))) (node (node (lf 12013707411) (lf 702645106632753163) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 8486457142587358347328) (lf 5973286983) (lf 5973286983)) (node (lf 598057) (lf 6125012668180596998164) (lf 598057) (lf 598057))) (node (node (lf 101715631349909) (lf 136347495235595) (lf 101715631349909) (lf 101715631349909)) (node (lf 105564995961004) (lf 9150611967044938924060) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7010528444612839030810) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 909828291610361904) (lf 11074084997)) (node (lf 35736342732825) (lf 1116998270033264704) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148511) (lf 7822320301741961707564) (lf 34638576148511) (lf 34638576148511)) (node (lf 6107521051) (lf 1103503967784779846) (lf 6107521051) (lf 6107521051))) (node (node (lf 385031) (lf 3178833) (lf 385031) (lf 385031)) (node (lf 56628540203047) (lf 7822122132363240767512) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 8043699250522946633782) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635))) (node (node (lf 86321931657363) (lf 85771235426332) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390243469) (lf 1026906483658653724) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8265096218100487585864) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 8781442893991406600212) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 102815008792731) (lf 1053936877918584843) (lf 102815008792731) (lf 102815008792731)) (node (lf 169328347856916) (lf 128649974415400) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040714443) (lf 1103458883646619656) (lf 16040714443) (lf 16040714443)) (node (lf 16040845503) (lf 828752502127362080) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1122313) (lf 3457325) (lf 909834889216999492) (lf 1122313)) (node (lf 106113677893777) (lf 1053954472319729740) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325111) (lf 8634085127377715462188) (lf 12819325111) (lf 12819325111)) (node (lf 794709) (lf 7010438362724686807048) (lf 794709) (lf 794709))) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (node (lf 26940786663433) (lf 1116976278524985368) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 8634085132875273601078) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260004) (lf 693631314334793740) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10256524826167014998022) (lf 981870486713761803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449485359) (lf 8043618171436002656284) (lf 7449485359) (lf 7449485359)) (node (lf 129206375243971) (lf 8043735291414593568844) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 6051225692985136201750) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214830107) (lf 126450682724363) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 1026926274868150312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322191048) (lf 134702523580428) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 891800693055733792) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 846764701413228684) (lf 864793387331960843) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814563866) (lf 1035944469373550632) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 134154714497220) (lf 134700912541728) (lf 134154714497220) (lf 134154714497220))) (node (node (lf 614411) (lf 3522875) (lf 1071965570348023878) (lf 614411)) (node (lf 15235063971) (lf 1026940571136852058) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 1026937269984591924) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321423) (lf 7010528434717234380808) (lf 15101321423) (lf 15101321423))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 8412616101106624823320) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 9150620990736868098106) (lf 15503794375) (lf 15503794375)) (node (lf 991335) (lf 882806691430170636) (lf 991335) (lf 991335))) (node (node (lf 48929945346057) (lf 116557561364520) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737416622125) (lf 8412670146501176623132) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 8634058127770183745620) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 7453205266386399789082) (lf 2007251) (lf 2007251)))) (node (node (node (lf 872488965) (lf 3244315) (lf 7231916403891613597738) (lf 872488965)) (node (lf 12819112095) (lf 918839882200645643) (lf 12819112095) (lf 12819112095)) (node (lf 12685107373) (lf 954857684640104492) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865737) (lf 1103496269726875696) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565667) (lf 1117018060974129252) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 1117021358502264884) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 936823495189987336) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14161207443) (lf 864774695634010119) (lf 14161207443) (lf 14161207443)) (node (lf 1351106279510458380) (lf 9150611964845915668504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436416069) (lf 8634058116775067467840) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545429098570) (lf 693635712381304852) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 828750302635278484) (lf 819749693805658123) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105564995944592) (lf 954857684640038952) (lf 105564995944592) (lf 105564995944592)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 16712106168) (lf 7453277323980437848090) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 855780692129726512) (lf 13221601413)) (node (lf 87045020344130017658339344) (lf 1026930675532202056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11732412989545260630046) (lf 8265060173910305767468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 134704133767248) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81605370723245044590002182) (lf 3342673) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 9150287705672744402968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108525703317) (lf 85771235524636) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915460010125) (lf 7822194192156302082076) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514207752328) (lf 9150539933640156676168) (lf 110514207752328) (lf 110514207752328)) (node (lf 1062978719843958954) (lf 7674701299961603538964) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073885339) (lf 102263909990452) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 954863182198259752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712209) (lf 1103478674856214536) (lf 1712209) (lf 1712209)) (node (lf 140753462083774) (lf 7305703374689027883040) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 79791760533807327459983364) (lf 3260721) (lf 108863999901766) (lf 79791760533807327459983364)) (node (lf 123705863905425) (lf 981901273039798283) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292319) (lf 954863182198259764) (lf 12819292319) (lf 12819292319)) (node (lf 696349) (lf 828747002958528520) (lf 696349) (lf 696349))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 3288670245) (lf 918817891967991832) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311429) (lf 7527172404258653405242) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 828750301761896460) (lf 1892455) (lf 1892455))) (node (node (lf 100615582834835) (lf 1026906483658555403) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 8634031101774372962380) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 6272631657866327261206) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214830101) (lf 136347495333899) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 918844280247222312) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008921229322158224) (lf 134699570364428) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7674611236765148987428) (lf 155653)) (node (lf 88521223397517) (lf 900819990360948790) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184537) (lf 1035937872303685672) (lf 136902151184537) (lf 136902151184537)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739))) (node (node (lf 110511187370117) (lf 3473717) (lf 7674728344649111994430) (lf 110511187370117)) (node (lf 8265006124671624773784) (lf 1026937272601968724) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 175926223028256) (lf 954868679756480564) (lf 175926223028256) (lf 175926223028256)) (node (lf 1576312652513886238) (lf 828750301493461000) (lf 1576312652513886238) (lf 1576312652513886238))) (node (node (lf 2214731785) (lf 3441003) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 1035911484024455192) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172895966150788) (lf 7822338323837052616762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 6272640659568023879692) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 100615985488019) (lf 1116978478823964700) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243183) (lf 7822320292945868685340) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 8412724216084984234060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909393) (lf 792716003695263766) (lf 909393) (lf 909393)))) (node (node (node (lf 1138823) (lf 3227925) (lf 909828290939273254) (lf 1138823)) (node (lf 2214846487) (lf 954865384912748602) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 1035947767908483112) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967005335) (lf 1103489671851704356) (lf 14967005335) (lf 14967005335))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 15235113123) (lf 1026943869403299936) (lf 15235113123) (lf 15235113123)) (node (lf 141300197630113) (lf 1026940568519524404) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967070927) (lf 8781442887394336833544) (lf 14967070927) (lf 14967070927))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 9150503878454858579992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 827465) (lf 855760900920426508) (lf 827465) (lf 827465))) (node (node (lf 88520954929301) (lf 123151745089547) (lf 88520954929301) (lf 88520954929301)) (node (lf 3288703017) (lf 8412697168098940895260) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 134155586912434) (lf 7453223280784909303834) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 909828291207708714) (lf 2483134469)) (node (lf 12819095703) (lf 1008911876090232839) (lf 12819095703) (lf 12819095703)) (node (lf 864795044787617948) (lf 7822257251347178405932) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66526963769369) (lf 134703463465030) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125355399856260) (lf 1117019160754192486) (lf 125355399856260) (lf 125355399856260)) (node (lf 14161600707) (lf 8265006136212335362102) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 29139004497941) (lf 1008889885857349639) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 837755296490520604) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 9150620994035402981440) (lf 5973352521) (lf 5973352521)) (node (lf 131407546245291) (lf 6272631656766815633428) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 50029859676187) (lf 954857688331354156) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 1116987273641295912) (lf 12550856883) (lf 12550856883)) (node (lf 7449862223) (lf 8634103170363527299168) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 101165405241370) (lf 2007277) (lf 2007277)))) (node (node (node (lf 188423) (lf 3195179) (lf 7453376415266868084784) (lf 188423)) (node (lf 106113677910173) (lf 981896874993221643) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372719) (lf 8486457131592242069548) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489179290) (lf 6124949611188743929864) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1695889) (lf 3342681) (lf 1695889) (lf 1695889)) (node (lf 1035923583015338118) (lf 900803493189976088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571876035) (lf 8265123229802647207990) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778560549) (lf 6125012663782550487052) (lf 6778560549) (lf 6778560549))) (node (node (lf 954848893111279762) (lf 864776894657298443) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486540) (lf 981870486713958428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 8781532965983954173972) (lf 15906676941) (lf 15906676941))) (node (node (lf 8043492070650799079562) (lf 116557561364532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107957911) (lf 954865381221548072) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858317001) (lf 1103496267042521096) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018081) (lf 891813892027105312) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 855785095276511268) (lf 548871)) (node (lf 103914386186381) (lf 981884783653765174) (lf 103914386186381) (lf 103914386186381)) (node (lf 136351858475160) (lf 981896874993221672) (lf 136351858475160) (lf 136351858475160)) (node (lf 1728659) (lf 134702523662358) (lf 1728659) (lf 1728659))) (node (node (lf 900799099506311300) (lf 3424567) (lf 8781587032269226901566) (lf 900799099506311300)) (node (lf 1335331) (lf 1117009263874179083) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 1053952271081603124) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321435) (lf 7010501413119470108680) (lf 15101321435) (lf 15101321435))) (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 8412553050711841521688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736542807803314182) (lf 8412670162993851039802) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857387704518) (lf 6494019602851450667020) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 6715326495144419672198) (lf 100064886702120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452267) (lf 7822338307344378200092) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522141232) (lf 8781505945485701529622) (lf 202317522141232) (lf 202317522141232)))) (node (node (node (lf 1335435) (lf 3211543) (lf 1071957877524906022) (lf 1335435)) (node (lf 4228112411) (lf 1026922976333217803) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 1035951066443415592) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899888278) (lf 134701180977188) (lf 14899888278) (lf 14899888278))) (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275619) (lf 1053965467436007520) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 1035951066443415604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018385) (lf 101164197281800) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812127763) (lf 116557561364487) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 8486457120597125791768) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 8043735284817523802176) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778593321) (lf 828744804740546580) (lf 6778593321) (lf 6778593321))) (node (node (lf 101715631349911) (lf 126453166161960) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 8634085118581622439964) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 8634112170965712289876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 7453232287984164061210) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630814725) (lf 3326241) (lf 909820589123387434) (lf 4630814725)) (node (lf 1318945) (lf 1035933474257109003) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 8412580083304722071596) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449987383320) (lf 1103492972668338246) (lf 12691900407449987383320) (lf 12691900407449987383320))) (node (node (lf 647185) (lf 3244363) (lf 647185) (lf 647185)) (node (lf 30239724216359) (lf 702645107438092312) (lf 30239724216359) (lf 30239724216359)) (node (lf 8338874188302428700867) (lf 8265042165009354391606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 828743704692031500) (lf 7181492323) (lf 7181492323))) (node (node (lf 83417800140907063963435012) (lf 1116976278524854279) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130303739125925) (lf 954848888546983964) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 8265060189303468556360) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 6494019607249497178132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85232590831888008332066826) (lf 1008900883859898412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824083) (lf 123151745187880) (lf 12550824083) (lf 12550824083)) (node (lf 16040730831) (lf 9150639026026098540640) (lf 16040730831) (lf 16040730831)) (node (lf 17248936159) (lf 8191264180520473935898) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1237127) (lf 3375405) (lf 1071953475720118320) (lf 1237127)) (node (lf 88521223381137) (lf 1026932871938015243) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575583) (lf 9150566939844758159404) (lf 12953575583) (lf 12953575583)) (node (lf 745557) (lf 5903624711100845686792) (lf 745557) (lf 745557))) (node (node (lf 1302663) (lf 3211615) (lf 1302663) (lf 1302663)) (node (lf 26940786663461) (lf 1008889885857480728) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 9150566945342316298294) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 7010456379322219577356) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1237015) (lf 918820095219302428) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 1116978477548339228) (lf 3288719403) (lf 3288719403)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960551) (lf 8781587009179482718228) (lf 7449960551) (lf 7449960551))) (node (node (lf 1286173) (lf 123154631229492) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 954868679756480552) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 1103466580496564236) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 999900283084193824) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 828755801064947750) (lf 286739)) (node (lf 103914386137229) (lf 1053942377691824182) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 981901273039798312) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385237) (lf 134702523744288) (lf 5973385237) (lf 5973385237))) (node (node (lf 106507) (lf 3440955) (lf 1071964470836396100) (lf 106507)) (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 1117004865827602484) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 7010510420318724866056) (lf 15101321423) (lf 15101321423))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 9150449835259330035736) (lf 129204361732267) (lf 129204361732267)) (node (lf 127007083520195) (lf 8412724206189379584058) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 765688908372852748) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 48929945346069) (lf 109960491499560) (lf 48929945346069) (lf 48929945346069)) (node (lf 8781505959783715651750) (lf 9150503880653881835548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 8265123246295321624660) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059)))) (node (node (node (lf 1597603) (lf 3326231) (lf 8781559997477323096102) (lf 1597603)) (node (lf 6375858207) (lf 900825483422728199) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 1117018059967332392) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332425) (lf 134702523875376) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 112710479126669) (lf 3195205) (lf 112710479126669) (lf 112710479126669)) (node (lf 55528894341157) (lf 1035953265466703883) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1053967664244621364) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7674737322161552801800) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14161191059) (lf 702645114081869848) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 8634031095177303195712) (lf 48933166964745) (lf 48933166964745)) (node (lf 8120770601) (lf 6272586620770541846548) (lf 8120770601) (lf 8120770601))) (node (node (lf 101715094446217) (lf 136348770959400) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318457409680) (lf 9150620974244193681436) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 7453250302382673575962) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 936849889374634032) (lf 13221568645)) (node (lf 53328528777241) (lf 954873077803057159) (lf 53328528777241) (lf 53328528777241)) (node (lf 96111964126363120197550110) (lf 8043681230626878980140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 1103496271471706186) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (node (lf 88858040197222780681601030) (lf 8043483061248158040088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603))) (node (node (lf 117108257235091) (lf 774704900767711243) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304007577765) (lf 1035913683047612444) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362699792580) (lf 8412670170690432434248) (lf 114362699792580) (lf 114362699792580)) (node (lf 1071986469458690250) (lf 855785094202769428) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 120407194837147) (lf 1116987273641295883) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 136347495333928) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966972615) (lf 1103463281693196296) (lf 14966972615) (lf 14966972615)) (node (lf 17181819102) (lf 828753601639006240) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 22541129293829) (lf 3522861) (lf 936856486981271620) (lf 22541129293829)) (node (lf 123705863938193) (lf 1117004865827602443) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325103) (lf 9150593961442522431532) (lf 12819325103) (lf 12819325103)) (node (lf 794701) (lf 5903651732698609958920) (lf 794701) (lf 794701))) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (node (lf 3288670247) (lf 774702702281457688) (lf 3288670247) (lf 3288670247)) (node (lf 125907571875973) (lf 9150593966940080570422) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 8781343810401557757964) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10256632912558071889926) (lf 981870490002604060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 129207314784459) (lf 8265096220299510841420) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 6272586621870053474326) (lf 16040943847) (lf 16040943847))) (node (node (lf 15944730714125) (lf 128651921014836) (lf 15944730714125) (lf 15944730714125)) (node (lf 855785096552530086) (lf 1035933474257109032) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8265082710607389065360) (lf 1103490769752735756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 8781587015776552484896) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 7305703377987562766374) (lf 1138821)) (node (lf 846763051944411276) (lf 864793392365174842) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 1053958868151468072) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 134154714497172) (lf 1103475378200330276) (lf 134154714497172) (lf 134154714497172))) (node (node (lf 1155211) (lf 3162431) (lf 1071971067906162768) (lf 1155211)) (node (lf 11476983971) (lf 1035947767908483083) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 1035944469373550644) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321375) (lf 7305676339897124077576) (lf 15101321375) (lf 15101321375))) (node (node (lf 14026940553) (lf 3539321) (lf 14026940553) (lf 14026940553)) (node (lf 102816082649251) (lf 8486403077401597247512) (lf 102816082649251) (lf 102816082649251)) (node (lf 15503777987) (lf 7527172407557188288576) (lf 15503777987) (lf 15503777987)) (node (lf 843849) (lf 909828289194442764) (lf 843849) (lf 843849))) (node (node (lf 18143619751945) (lf 119852807553035) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 8486457122796149047324) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871693) (lf 9150566961834990714964) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 720660608680460314) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 7305703380186586021930) (lf 1409359877)) (node (lf 14966595743) (lf 918839886428602432) (lf 14966595743) (lf 14966595743)) (node (lf 12685107357) (lf 1008900880973856812) (lf 12685107357) (lf 12685107357)) (node (lf 48933972287513) (lf 134701986283568) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 112711552835717) (lf 3162439) (lf 112711552835717) (lf 112711552835717)) (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 7822257256844736544822) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 999873890375893000) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 12013756563) (lf 900803497686532120) (lf 12013756563) (lf 12013756563)) (node (lf 1351104630041640972) (lf 9150620972045170425880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 6125039689778361270292) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 828746454143238280) (lf 837764092583575563) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466419) (lf 981879282806915112) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 140754200461496) (lf 855785094605422618) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 8781505959779352690736) (lf 11074183301)) (node (lf 87046200935750735069642768) (lf 1117002666804314123) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405495) (lf 9150503889449974857772) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 1103512764549021776) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1187979) (lf 3178841) (lf 1187979) (lf 1187979)) (node (lf 100617059360931) (lf 774702701744554008) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115943859833552900) (lf 8412670160794827784246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442819) (lf 8781316788803793485836) (lf 15772442819) (lf 15772442819))) (node (node (lf 117108257235077) (lf 819740897712504843) (lf 117108257235077) (lf 117108257235077)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 114362699792520) (lf 8265123239698251857992) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071985919098699946) (lf 855765298966937620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 120407194820755) (lf 105557411659787) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512784544503578662) (lf 1008906378532012072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5436448841) (lf 134702523547656) (lf 5436448841) (lf 5436448841)) (node (lf 15973728446) (lf 7674638256163890004000) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 1071965575314260038) (lf 79791760605864921497911300)) (node (lf 123708011454617) (lf 981901276328181844) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084410014100092207262) (lf 1008906378532012084) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 630813) (lf 7010456377123196321800) (lf 630813) (lf 630813))) (node (node (lf 1140957193) (lf 3457381) (lf 1140957193) (lf 1140957193)) (node (lf 2751766537) (lf 954846689523826712) (lf 2751766537) (lf 2751766537)) (node (lf 125908377182341) (lf 7822320309438543102010) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 7010483400919983849484) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268893331) (lf 1026906486276390940) (lf 10268893331) (lf 10268893331)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 828753600967917590) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214830093) (lf 136348770959412) (lf 2214830093) (lf 2214830093)) (node (lf 855784546461073558) (lf 954873077803057192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008921229187940496) (lf 1103512759985618956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178761) (lf 7010510435711887654948) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 828759099465662500) (lf 286725)) (node (lf 103914654638235) (lf 918834388870463542) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565532897432) (lf 1053952271081603112) (lf 105565532897432) (lf 105565532897432)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691))) (node (node (lf 110511187435657) (lf 3522869) (lf 8781532989073698357310) (lf 110511187435657)) (node (lf 8265006124671624773776) (lf 1035944469373550603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926222913568) (lf 1008911876090232884) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393756454942) (lf 6125057697579801018376) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 3288473609) (lf 3457387) (lf 3288473609) (lf 3288473609)) (node (lf 58827831894059) (lf 1116976278525083672) (lf 58827831894059) (lf 58827831894059)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 6494001588452941152268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10671546515) (lf 3489988619) (lf 10671546515) (lf 10671546515)) (node (lf 16040468655) (lf 8043681221830785957916) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 8486511192379956658252) (lf 1679437) (lf 1679437)) (node (lf 909361) (lf 8781442895090918227990) (lf 909361) (lf 909361)))) (node (node (node (lf 1204359) (lf 3277077) (lf 936849888703545382) (lf 1204359)) (node (lf 4228128799) (lf 981886979388424203) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 1053962166686400552) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161600663) (lf 1103490771363348516) (lf 14161600663) (lf 14161600663))) (node (node (lf 42333143932933) (lf 3375425) (lf 42333143932933) (lf 42333143932933)) (node (lf 8338730055520019054755) (lf 1026943869671735392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7121298999747529801888) (lf 1053962166686400564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1827023) (lf 891813890416492552) (lf 1827023) (lf 1827023))) (node (node (lf 1204243) (lf 85771235328007) (lf 1204243) (lf 1204243)) (node (lf 8633913991695816810634) (lf 8043735262827291246616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964805) (lf 7822338327135587500096) (lf 48933166964805) (lf 48933166964805)) (node (lf 827433) (lf 5682272796012252938260) (lf 827433) (lf 827433))) (node (node (lf 84122774184073) (lf 125351036780555) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362477613) (lf 9150566931048665137180) (lf 4362477613) (lf 4362477613)) (node (lf 1062963875027697860) (lf 8486529211176512684116) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 6272640667264605274138) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 101166478983210) (lf 4630618117)) (node (lf 14966579351) (lf 1008911876090232843) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 134704134553680) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026915284114751620) (lf 1117021359509012586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 7527172402059630149686) (lf 15235342531) (lf 15235342531)) (node (lf 140752589553824) (lf 6124985642184786214924) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 46731190542357) (lf 1026904287253135384) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577771) (lf 864776894657396764) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 9150639008433912496192) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900334283) (lf 6493992585651732906004) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 50031738724379) (lf 981879282806915083) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 109955995041832) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 9150612004428334268512) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 7453340374375221149722) (lf 2007229) (lf 2007229)))) (node (node (node (lf 319495) (lf 3244331) (lf 891809489148756016) (lf 319495)) (node (lf 123705863954589) (lf 981896878281670732) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 9150539918246993887276) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 6493884492663606050824) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302667) (lf 3391835) (lf 1302667) (lf 1302667)) (node (lf 1035927981061849222) (lf 918817891967893528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289283) (lf 8412697182392592056374) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 6272586616372495335436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 954846693886673028) (lf 864776899690758172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8707709974640019669132) (lf 1008892084880834588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 8634085142770878251080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 8781541973183208931348) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043618172539944263818) (lf 119852807651339) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015777091751) (lf 981886979388424232) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573325) (lf 134699301928968) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018049) (lf 909828290536620064) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 101166076330020) (lf 155659)) (node (lf 88521223348365) (lf 1008906381418037302) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780440) (lf 1008918473160097832) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14698569923) (lf 1103469879971020826) (lf 14698569923) (lf 14698569923))) (node (node (lf 900803497552822404) (lf 3522871) (lf 1071961172301512766) (lf 900803497552822404)) (node (lf 2617548835) (lf 1117009265149542484) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 954875276826345524) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 8781388844198808289288) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5436219409) (lf 3457393) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267570048622602) (lf 8486340027006813945880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736546106405347334) (lf 9150539925943575281722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857387704486) (lf 828755799320117260) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1253401) (lf 102258474024971) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 5167996941) (lf 9150611993433217990732) (lf 5167996941) (lf 5167996941)) (node (lf 974947) (lf 8781532967083465801750) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3227927) (lf 7453376409769309945894) (lf 1597579)) (node (lf 6375596059) (lf 1035930175722176523) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 1053965465221333032) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14094483606) (lf 1103503965503078436) (lf 14094483606) (lf 14094483606))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078370853) (lf 1117015861950873696) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 1053965465221333044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10134659219) (lf 126452897726475) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 9150539907251877609496) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 8265096213702441074752) (lf 5436416071) (lf 5436416071)) (node (lf 991305) (lf 7010438369321756573716) (lf 991305) (lf 991305))) (node (node (lf 101715094462601) (lf 128652189450280) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766673) (lf 9150593952646429409308) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027648652) (lf 9150621005030519259220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147447) (lf 6494019610548032061466) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 1071950177185234986) (lf 9463472261)) (node (lf 35736342749213) (lf 1035933476740448320) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211759) (lf 9150449846254446313516) (lf 35738356211759) (lf 35738356211759)) (node (lf 103972048137830297449857048) (lf 1103496271203270726) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 253963) (lf 3293515) (lf 253963) (lf 253963)) (node (lf 56628003282983) (lf 6715317487938654404632) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980732527781374738436) (lf 1116976279800709144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915460059277) (lf 981870486713860124) (lf 103915460059277) (lf 103915460059277)) (node (lf 110514274869385) (lf 9150503904843137646664) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 765693306419363860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85232590957988797898440714) (lf 1026915279751708683) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 837769598262853778) (lf 125351036878888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 17248936127) (lf 6125057710773940551712) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1368199) (lf 3391789) (lf 891817192172601406) (lf 1368199)) (node (lf 106113677893785) (lf 1035940071326973963) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911309487) (lf 8412724198492798189612) (lf 105015911309487) (lf 105015911309487)) (node (lf 745549) (lf 828743704423596040) (lf 745549) (lf 745549))) (node (node (lf 1433735) (lf 3244383) (lf 1433735) (lf 1433735)) (node (lf 22542605918217) (lf 1026904284635398168) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 8412724203990356328502) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 7305604284502109274124) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 30238650343447) (lf 954848888546885643) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 9150404801462079504412) (lf 3288719399) (lf 3288719399)) (node (lf 129206509478091) (lf 9150620998433449492552) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927727) (lf 1071938082557329428) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236565) (lf 125351036878859) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 981890277923356712) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 1103472078054785036) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7231979448788838760480) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 7305676356389798494246) (lf 548883)) (node (lf 720662262378037388) (lf 1116992771199516683) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 1008922871206674472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972254741) (lf 1103490771094913056) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 221195) (lf 3473723) (lf 8781560015069509140550) (lf 221195)) (node (lf 11476967587) (lf 1026940570868416602) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744801) (lf 981901273039798324) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 7822320290746845429784) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893181639) (lf 9150593969139103825978) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 828759097855049740) (lf 843877) (lf 843877))) (node (node (lf 18143619768329) (lf 112159514787880) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 8412697198885266473044) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 828750302701420570) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 828759099868315690) (lf 7158066364012550996100)) (node (lf 10805829787) (lf 900825487650652224) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 1117019159478976552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 1103490772168654896) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 88253503491431971867082756) (lf 1035953267949748324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 891787498916200456) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10403111059) (lf 83572212170776) (lf 10403111059) (lf 10403111059)) (node (lf 11068262641749675245580) (lf 8634085116382599184408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 4899528713) (lf 9150539929242110165056) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 828747003763834900) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349897) (lf 94561490010123) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912544912) (lf 9150638988642703196188) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 8634085152666482901082) (lf 6376005711) (lf 6376005711)) (node (lf 17181909236) (lf 7674611231267590848538) (lf 17181909236) (lf 17181909236)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 101166881636400) (lf 10000375941)) (node (lf 53330676293661) (lf 1008916274136809479) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 8265042159511796252716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765570287405265141786) (lf 134703731114058) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 647199) (lf 3244369) (lf 647199) (lf 647199)) (node (lf 88859811084653856798556166) (lf 8412417942723020161048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 9150503894947532996662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 7674512144379207122956) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525670547) (lf 774704907143184412) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915728511117) (lf 1116978477548240924) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 8486457146985404858440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690218) (lf 936849887495585812) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102814874558611) (lf 1116987274916986924) (lf 102814874558611) (lf 102814874558611)) (node (lf 169328347742228) (lf 900819985864507432) (lf 169328347742228) (lf 169328347742228)) (node (lf 16040714439) (lf 1103469878763061256) (lf 16040714439) (lf 16040714439)) (node (lf 17181819070) (lf 7674593220167616217120) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 1071964475802632260) (lf 22541666230281)) (node (lf 123708011454621) (lf 1117004867103031372) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 9150611975841031946284) (lf 12819325087) (lf 12819325087)) (node (lf 794653) (lf 6272586614173472079880) (lf 794653) (lf 794653))) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 2751782921) (lf 8412490000317058220056) (lf 2751782921) (lf 2751782921)) (node (lf 125908377247941) (lf 9150611981338590085174) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 6125039685380314759180) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10256632915856673923078) (lf 1008892084880637963) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 120410416439491) (lf 8412670172889455689804) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 828750302432985110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1946378253) (lf 128649974415371) (lf 1946378253) (lf 1946378253)) (node (lf 855785096552530070) (lf 1053947873035026472) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 941365585509941392) (lf 1103492968776024076) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 855785095410728998) (lf 1204357)) (node (lf 846764701413179532) (lf 918836583665713163) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11584834533905444192282) (lf 1117009263874179112) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1098995421161226388) (lf 1103478676735262756) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1269899) (lf 3244351) (lf 1269899) (lf 1269899)) (node (lf 12013854883) (lf 1053962168901124186) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 1053958868151468084) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 828759097586614280) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 8633977029991542095896) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 843817) (lf 936849886958714892) (lf 843817) (lf 843817))) (node (node (lf 48930482233365) (lf 119856096297000) (lf 48930482233365) (lf 48930482233365)) (node (lf 3288719401) (lf 8634031075386093895708) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 8412724220483030745172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 6125057707475405668378) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483101701) (lf 3293467) (lf 7453277332776530870314) (lf 2483101701)) (node (lf 10671579287) (lf 954868683447631936) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 1116987273641361452) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865689) (lf 1103512762401538096) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 112711552966797) (lf 3211591) (lf 112711552966797) (lf 112711552966797)) (node (lf 94569074278532) (lf 1117018061242564708) (lf 94569074278532) (lf 94569074278532)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668560) (lf 5534689831825006821388) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 14161240211) (lf 954846693215076376) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510409228) (lf 9150638986443679940632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973286981) (lf 8412724209487914467392) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545428901930) (lf 6272613642368306118676) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 828750302635278472) (lf 864785690750451723) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691421747) (lf 1008900880973791272) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 9150621008329054142554) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 891813891624452122) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 87046201075363972919820304) (lf 1117002668079775816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405487) (lf 8043735273822407524396) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1187975) (lf 3211609) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 83566373699608) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 8486457137089800208438) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 5682272791614206427148) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108525670533) (lf 819740903416971292) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936768500368374268044) (lf 8412490002516081475612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362699776136) (lf 8412697192288196706376) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726117) (lf 8781505944386189901844) (lf 15906726117) (lf 15906726117))) (node (node (lf 120409073901723) (lf 112155286732811) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437512784544503578646) (lf 1026920777309929512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223437) (lf 1103486371437723656) (lf 6510223437) (lf 6510223437)) (node (lf 2105593) (lf 792721501253402656) (lf 2105593) (lf 2105593)))) (node (node (node (lf 79791760605869319544422404) (lf 3375413) (lf 936859785516154954) (lf 79791760605869319544422404)) (node (lf 123708011454609) (lf 1008922873824018516) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 954865381221548084) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911))) (node (node (lf 2214731789) (lf 3539301) (lf 2214731789) (lf 2214731789)) (node (lf 3288670217) (lf 981868287690702872) (lf 3288670217) (lf 3288670217)) (node (lf 7822338331541218279556) (lf 8043681238323460374586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 6272631652368769122316) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985504407) (lf 1035913683047514123) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 8486367050803601473564) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 8265123241897275113548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 7231916392896497319958) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329101) (lf 837769590141796363) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719513) (lf 981894675969933352) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728595) (lf 1103466581033435156) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 8781397866791225835556) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p43463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15aa909c3d905c5484640088d6a41f0bfc29b87f180c61fc28efc19723bd483640a80da864f0c9c16b520b80c60bbc01f8078a413200443c5207832e0414179836f10b9481603180410a8601ea901c22101c203cc22c915f88fe0ee242ec063232a23cc42e82d5002a001c8af519580c620144199194a403018c0cb81769143242c450516781b6459c13051ff81c203cc1dc51fda31a20ea8b6c01b01b645b43f6486b91e621aa8f9c22d012e47ca45bc915116d47ee14b8364a3f304bc8e048c7914a231a8fbc48f077147d6107910aa3e711540e588a311e620fa8c2d18501b547c602c834b23df0a5c15f4817902e036a8b7c41501b645bc0e551ed822a0ec28f5d1b504b545f614a917ca3d306cc20851e780c603f4055807b23cb200440651e3825a05c2185c4150615243e037890ea3c30264185488192462202449c9231125477e0318105044a096c0b891dda31a21228e9c11523a5476e08f83b8a3b3236c4528812902321ac4798810a3af0e0c1dc51a9813a04541a991a8a3ab09f436351d386a60ed28e8c38305c52186442891110c1464e07080ed2325243e1c1890ea35b0f0415791ac91cf248c47351cf8f5e0f7417a8482a26b0ea42414891a26a224248cc91b1231207640e80daa39b222c49188930831472e1e083d2a3930f0420c47fb89061fec44851c787820f428a7c113229d208e41189210ffd471608c81ab0111470e2e680f890ab044442a51c180da09141f4818ca37f06dc2488119050146f61e091ac90cb036c8b6886490c7247c43151bb822202228dcc2930e060b6a8dbc91510b146d64248801922a20028d9c06502e546c60cb825aa30f01948c351af821e036a8d6c3d1225a10628d5c925112143fe02890fe910322041e8480b9242202a8d4c0590181469e4908864a333019c8cc51a5844607c48d1c0db015a461640a891f1011215604e804f01811fd6027805104391fae42a885d0fd61fd43fe88c52309468640c80da8fe3036c40a88190fd61fc43fe88c1230b461403e519f81b6142c40c919d922a23028cdc85d11e623128ccc29305ad465e1078280a32b01e4002817090ef02ac1d5880b124221da8c9c05101114646051918f8b8e03e28c5d18b01b546268c480daa31b2454417518b905e245440c5189903643e40b8518781b620643f8882f02f121f63fa887ca30b0024285514f813a083c8a7482b923e20aa8b2c06522c9460e0c78088a303019401f8105032e45fe03c915181b645443fe517d871e01bc1f382e2907b242c41e515ba2b621528bdc22b02e145e61c783f8a2ef247c42a517580d6022241cc921107122f648f88bca2e7036c40c87f1118214228b8c0db22df20e48b6c921102d45ae3f59169908a09728b3d1511089079e04f81e6a2cb04b48b1c0db10321fc44178172a2c304bc0c648319062242c42d515f82e201e48aec82b22b7247c3fe5159908e455e49088228593028416450f3814643ca8aac7f510b9240e4918902864f217406d87f510390b261c5832685830b0401082c883d7027c0f5515385260b520f5c13703d5454648f8814a29f015c060514d80de0e3c487c29505c5023e035808e8fef1fdc487514b804600d415f50cd80aa43328a4c09f03d5451e283862ea28b0ffc0c183c707ed223e3d584ed0c351fe63fc888ea25b44b444847b98f561ee28a1c29f05421e9288ec44122391ede3d387b6a283060c1fc513f816a16ba89ec923110144ee3d387e708021ee2453d0f5006d1fee3fd88a6a273016416151378ce6318a89ac7fb114e1212899c48507be44c64538889924a2222897c7ab0c02056c30e512d924a21fa895c3bf07a544a609e87a4a24f0484258512584ee1b1a891c43108660f2c1925121a2421e92421c8431107246c4415121806200cc370511f854a0e34192511d84e602d410d511b8f3242ea88cc38b0645445e1c483248bfb1d842ba85a68be717cc07285fca22b0a6414b8434a22710c421a80a1052e0e2c1924349852e0d2419151118c52188c0a0510f80d6046c04450d589864352886c0a30b9e130c2c2510b834a04bc0b04d8d9b1a442638b87231b2136366c7871b1b19441e6058d7d0e5635da3dec7e50f79441621d8434913b247c44e51038fc6440621f87caa1ff01ac08c81b1011543f60048005000216d4296850902e643ee46190f9921620c287bc0eb01e200da87ac29905361e92879c5d10b0943c608c823903560a02877c5d901f143b63cf862ca1d71f9c3de50e9823208e40d58282a1cf046403581b7011123ae48f88ea851706940978162850b0a2c0708284a1cb1e9c3dc50e38d7243862e585faa1bf03cc14350dd80d6046c04650db823e436624f83b8a1af178c45e891f11a5435605185cf0af9434e35e87ca8d6f1adc3e550d18fd21f2a863c0a3097a431a867c5c900e2153425d8520a18b172486250cd80d604742a9808ca19701ac2e485510a414326035811d0aa6022a863c5950b8e15f2862c5510bf5430e3d786450f6943063b4879b217f110c3e550bd8f3642ee22087caa1731d1485bc38d064d42d614e832291f3248c47c50b38f361da43e550b18e16428a857c5e90be203e2856c13f03c942ae3cf87110e1a0e4417150a98f5e1ed2853c6050c0e00da852c3c30892105a851c29d07120baa850c3a70671427e2ee85e11b15) (q (ReplayFast.packedGroup 6 0x1f40048508a59b46f40a651dd8d5e09748ee91b2a5970b5c964c85f118e1432963c8c922d14b1637282b8a587185c0a75115a22a0afa960c1ed02d14afe0da9174a3fb46cc8fe81cca57b0a4c8bb886305aa0c441ec841308f94aee91b8080a573104c0e552b7900201f295ac5d7256712ec29052b180a645d2957c47d07261f52956c4b50a154aae2488406a553168c06252a78ec60d82952c12f03194a8e115812d23650d8e2eb80f886bf0d8c3e4835ea5430afc14d875aa53f234c2f1529da1f246ca94dc7610f954a66415917aa52f04d43d25295882611fc23e5293822e168406252918976140a947c76306c94a368c691b2a44b489403e44bf898212fc3d25271845e2322933c07922ba45ea929c7e10d2e1f52926c079246f1ff491ac82b236548b6444887ea4570464911c1b1242b01448ba48778202011419a8876a41f216c87c8178a41b065c8bd520780ae083c93851e7a31a05e28cdd19b0a1520660378818a373018c91a4877812a21da8d2c09524990c9e0338326a30303fc8d249258136483a3f5c0690fd5248e1129180895f019c257430b81320c2a490c109246d247e04d921492371714345491586f648b2489c0692371244604a91e6921b01c49294173844a05ca485c225240d241e2da922292030254915407d80c601f203cc06300f101fe031807e80f7018c03d408180c602020e5c09703950b5603382d4815f0254057430d81320c320e6c0970399074604b81d08a1b01a4286450b80d2142a055c0950155159e04d85668a1301a4284451180d21442287c0690a1d0b6e03382da85af019c16b42d980ce0b620bcc06502f105d6032817482ef01940bb417180ca05c22b2c09b0ac915a604d8568815b025405640b1812a02c2188c099062115ae04d856a861f026418741cf812e073a044c06d011123ee0d69266911b246c44648f7923623ea437c92310dd1fbe48a87ee91c324544704853922a214a412c9151049232648f920c9163247c46448af916222ba44dc8b11135221e458888690eb22c443a48e991ee23a247ec911120d23d648888fc8f2f24943cb48f3924a2402452c8a511e9239645288e491b7229446d48bb914a22ea478c8f31219238e48588f0916b242c471484b9216212a3f6c9210fd9214649088b48fe72484428479792261e5a00dc7f300351fbe3f7801a8fdb1fb400d51eb820a018c8f5528b882a08b41bb8454a487019c921517b825a01948bd527b844649ea944c111009e45d28e8c06f23a1471603591c4a37f08ec8df511f8142447a88bc0a1222d446605091188f7b1e9c3de434981420d22875c7a721d5431608e90c4a1c70484871457d814615f2062c09d01891bce3d486f2a16301bc85842e380de0b8a2bfc0a30afd160e051858285d701bc17542e780de0b9a172c06f05c90ba603782e886570284195432381420c8a192c0a1064942d605090b486530284194461d8f56187285cc0a1217114860388520831b01b40c6408b80d6022a048c06b0121030e04e80c28183027406040c7813a031a378c7a90de11be63d486f88deb1ea437a46f78f521bda310c7ab0c41186e3d5861a8c3f1eac30f408d80d602323ddc7a70f7542b604f90ac83cb027c0f241e3813e078a0f4c09f03d147e60d491f8a1bb014c86e50a380de428a943c7e10f954a161c991c2a5071d943e5528180da013c8e2527f8346097293ec06d047206b40c651eba3d601e28b0c23900da06948b0527b812e04ac0f781caa46b1ad42a39234a4f31b7401b5277910a21ce4888872a4eb168c869527389461f2c3b282c2a4e3044c04e80c301820a049388769087e0d82938c113013a030c060828305021da41ad90d0a42701b411c81ab0319478e1b8810b09020eaa8ddc06d047206ac90951af809e01b48dd5183809e04440359182a2a708b403383db23c5228e02b8160913f465442cc8f3114512be1bd822d082a454c22d8859122a227a253c4af0f86129a468c8a511a1443e029910e811301440444837923e20da8b5c09502020cd402280aa902b042c04d91af0d6a45ac40a526f822a0ee2936c3ff077149ae0198504a4d304c401b526780de08e41f5818ca4cb0e0c1da5263847203e2930c0350a09497e14a82c49037146c31740db81b6206c48588f10d0521964328310a16f028485b50c980aa432292ec06b00a6023292dc5d50e29496640d80daa37706bc8dd51af8b6646ba92bc05321cd495611c862ca4a7048c2e480f8a4a3048c927c5cb01f149368c280aea427063400f91c48113069c044482f870e0ee2413c90b104d206603180db00c6206448a882f242605c2925c48104b5492625c9172a48f22f43fe5245a3ba0982921c37522a54906091923e91972484465523f81420e0407c45818146160291ec06301b6205448f87fd00fa001c193523b823e0a0a460c0db102a206448f89150ffa230403d80090a1116160518584a47301bc1c180f8a46f14f42f15235810248ce8da8260a45b08b404b922ca463039407b83b4a45f0f6c42e522d825a0f6c8c3522b807602ba914c6ab0d11489e07283b8a44b2004433520f820e16ec90752218b66018c25c9220a447018c910c5310a15487690e80daa43f018c298850ea43b2064400807c903f207c06d521b865a0ed20b9c063032e05ca90cc0e1242f03cc1da52158e72) (ReplayFast.packedGroup 6 0x162c2c48ed0a887103c11d9442a89712e42dd853528934dfc28454479db2066c75f54458eba1d842be544385121f9420390e4a88301c4318543f8242044c76b543d8b6a14c49c8d3910a1d50ee01d858b015950e632a8564a86b0cc4a1a543780ba059aa1ac0ab10224782a19c70b05d550c639c856683930e1423e400d8b7e1ce41bc81030b1602b440488631162159c2b4800d00324e9c0e48310a85f4794055542d821216cc8b152c380964b0aa15c0a1071603e2a14c7610ead509e8638ed4a84b1504a11c6170c91208e2a08617104601eaa10c13d0852507e3509148a83b04a40968ec09047208c0a7541b8b4617e2a0cc6970c59505e09e9148a2c701948b1541580c200daa09c29106664782a08c7e10fa9503e36c87a4a81b0db4148832f0619502e2e186fd0a154fb62e793eca31708948c58176a8130904215838b08f9501e215911886b30d641ddc11501890ece1dd80e30765501644188aaa80711741e2842ea80302fc10f4bcf979e2f543938cb6979f1cc43918bcea7ff12c498086c6a7fb1f9c3e5416b8262078a0b2c16b003e05929fdc4ed0c414fe63f287b6a7ef186c3cf86f0a7eb180c44753f3822e17e29f8c7e727df101487253ed898614829f5c7670f954fa63ca86e6a7cf045c06253e58c06187a9f1c6030c394f8605f81db04394f7e27b861ea7bb13c431053db8fd21afa9ecc6010c394f5e479886ca7ab076c9e9c5750ccd4f4627b86f6a79f15d49b253cd8d1a198a9e5c8951106472a9e4c31b22094f1e3688754a78b09dc25553bf8aea1982561c4cf0c352ad60c1862c9553076c3314a9d8daa00da543c4ef0b5d29be3d492828837106c3ef8ac30fc22aa433a867314de2a1c54e84f70e462ad254ec41b0fc22aa43358a9d0ce62a1c9dcc6030c3529360af861e945f1b54369803693e7180c33049d183b626ae304866292ff026c04c873e925f10ec3e5427584ea099c07c441b93e62aa434b892f0126025c04c93bf13562a749dc8a6f0cf219f4543897f0c06198c0ed8a2f0836024c49789f315521a5c9df89ab153a4ee45378679150e1eac30186610cfa25fc44b887313a21f2c3a187d493a3025404c8441088629344e893c3874e0cea9dcc5750cca4ee433049ab812e025404c86710cde19b44bf8a6f150e1d844d553c1867621cc44b53bf93e62aa43ec87d507261e0c2e686bea77b0e4c3c1441b8836111c3ec53bb87261f629dcc7d904821f541c9879b0ec21dec3e580f9084617bc9a882750d894ede3cc875695830c6c3ab49f39582025c04a80990cee19cc4bf8a8713571eac3e58443087a27cc4e88a2f0782107444b8873067a0abc4d553b5863610ba9d9c3c108394ec614b8324a75f026c04c93ac9583026c04a80990cea29bc3b487610eca27445608ab50d961d044848875067a0ac44d553ad8d961d029d5c5d30f054ea603388c5233a45548d0801105ad4e9e04d85bf11914e9604e811301f14e8e00f82bea743447422080f9013a086a9cfc7c90b4d4e7602d80c2a73701741625399901622fa9cbc2ff272b12e429b93938a164e46923807ca49f08f4090924ea71f07e4055538d86e2120422a538b8f520b129c4c041020e0bfc2a1807ca70f1b5c3aa538586e2120440e885908a94e0e080858d008e02ba9c0c0410a56142c9bfd24700f54df602780c2a6f70e1c9bcc5cd0f054dde09b9212a6eb1a7c9b9c6090cc14dc611f813703c54dbe3b485aca6db196c85652f581564bd412e536ba1d61ef41435369835206328f5c481044e47aa9b3c23107b605c29b2c6090d1a19829b1c1c103194d8609882370406078a9afc103008e164405752ed8ebe4bb29a8c1e303ce04fc3305197823e4d448cb535d8472124c144535b82460ed29acc0bf04354d5e01f807ca4f31b7c93c53558e0a1e929a9c6e10f494d468a7820f00ae0d640b587ab26914d3e34b86bea69b231c284516f81320ddc8b7486581320ddc20a8864a2b7456c16b515387b6454c41882d4a6970e14247933aa68f4d1c9a4c4a5093a1f2a9a3c21321a60ee41dd80f7017e17e29a2c5c90a414d0e300861aa627083c98952a986b24aa29a0d1a906a6086422083baa67f0e1408f849307614cf6147920b22b60b5299dc12307714ce62db88c8a66f01b412280f8a66b123c1d85333870e1f5a998c6b905114cbe24c87caa65b1f8434b87d8a65700ec29e8591265301ec993d1e501594c9609781a902c14c8611c9320a647091c0c65321893e06b4140531f8ec21d6a898d13109054c76247847ca2d320ac8b4531b8da21bc298cc245070a123c1f4847ca57f014495f5317835e443a98ac38707614c4e0d28280a4c701b4931531189260e148ed530f86f24682986c65103a14c2e3f187d6a613092423e5307882a0ddc41b8863260a00541884495892a1f2a982c415045a072a981c46101f14c061c2824924a14bfe12490eea5fb180444752fb8d6a178a97cc4b50a114a16122806d25094bde12e80ad25eb202c42352f380321422978c3d905b14bbe1f787a4a1df0e4c87752ed8da21d6a975c82510194ba641b81cca5cf0f0420b52e5a38e44b420b52e38b2202b2970c3d908f94b7e3fe92dd90564a8a96dc3d1227a22a424152d98d6a097296bd0f505894b568d990f900354b4e2e485f4a5a30d741ad87caa59f232440f87fd118e))) (q (ReplayFast.packedGroup 6 0x7141ef8f25130a071c78c4f359dce0cd47d74ee3813a028404f8ee31f420cc47d14f278c06199a792c441013a027c10d826f08192236220809d0142027c1af849f04350f7e44683df136a46b44fe488d87be2864074802d013e3c9417189b5111a0abc4fe4f25865a3b7e00e8967805a0afa1efca1901d2007401689d7087e0f7c17189b513fa259c1628a058ece3bf24b3c09d0142027c1b38767157e0acc446cf9f07b63dca229ca0507b63c9c7b881f91dbd101639389b487bf10fc04e80a1136a27f48de82a905660d9c3b38abe838b039c04e802b014206340e2888d07be259c792845315123cd498c8405136a27f44c28aa3038e46f415482af06be275a79acf25111a0f7c54490eb1e6726143388aa29e2b00ec03c44538056039c0c68f1521d6114c4c2492b8fc61f62229c09d013e114c7de916112553c562028f1513093c964b383df111a00ac073818d01d211f47928f15143a2612792c7bb130a19c478cca8915453c560d681a908a1281604e809f1f263ccc0fc8ee492cf0714073802b031a0f7c5448a05111a19c44b34efd887e027400e80a1005a440c524d38b06cd290e47e889692cf257c4c2844912ce29249f74a0595462834502844921ca10145214ef7813a028404f8ee71f2a07e479a4ef386ca3bb607480dd077139862dd939494731b3c3d2492d803a00b416247f9838e2a7a229c09d013e3d52228c09d013e3bb422943df81ce00ac544888d038a06340b68e6127b224b4506897507860f7c22884471cc628e43d787f89cc71f8c13e8fc488a3039c0158a89141a4f640c68e63265a2a5451c8ef708a23bca77bc09d0142105478a81f51e9d398e04e8e631dda09f451c8f5d03ea3c92776cfe31e8607d477e4e63813a027c7e48f391dda28e40fc827d1f310f7e0e2888d12ea28343d783c302da03a4073809d08fa290c2248ef707be3f8c8e6492d9cc24f6444686710cda25c2229cfe71f31114604f802b242649f407393d9031a063c051809d0126111c22884531cc618dc320892d0fc61f643148e7b1f823bac79b8fbf007a03f403d85bb22a13bce04e809f1de63cea3fcc3df0f6a1fe448e4ef39f3a07e47794e61951222340e2816d02863c642238fed1cc228f4338895aa01b00ac00e81689fdb050c5068a3d13d13f1634b86c29e332a244468f1912ea4cb479ec67715293c6644686711e313c862fd85aa9e334cb433589789cc319c44af4e41805600743d58168940b11245024a898146027c7f24a498fc6259a502c7e31485280601d807b23ca2402446c1c50056039c0c6816d013a027c7908e61140a292444687c31401292601580e7031a03a404e809f08fa28fe220826f043528f63d783c307a648b41ef4a3994fa18dc54a4a07951218dc556488d911a110413784aa940b027404f87c91403280410d488da25e3cf4446844313723f1472087ca9373027404f82710435223679e912f014628144468a3f0c6e18ec5248a3904e24d9436385eb148619bc51e488d8f5e0f0c04e80a1013e112477b90431e320f7c126888b111a085c89e88ab0286120c1e983311371281689780a3141218dc31d8a0f140a09c49b286c70bd628343378a069f8b3f1431b8a3f089228227e2ca490892283a79ec0a1013e3f14823841520e13bde3d783c3089244ca730c02b01ce063479081c501d239843e487c30886110423e8ef69e43027404f81ad0352085a77bc0a3013a007405090e51432294c4eb844920863c64182833315964a848064e61813a027c4ed8a01a2c208724edc09d013e086a0e2c02b01ce063404e809f038a258c73081a922c2276c51990e50f86086a4edc1c512c639848b0809d013e086c0e289630056039c0c68e6113b628041df8143225e2894074844107a611f4443891d215218dca464e618056039c0c681c512c644bc512809d013e085c13886731455071673081c521d628cc4c8c731132139d61968e6d81d203741da4e63813a027c7904e618056039c0c681a9035e06b4074802d013e26441718e611cc639b40fa8e7505ee3e4a736ce6d05ee3cf2731c991013a398c17b8ef69cc3264404e8e6103de07c472f8e6b85ee3b1a730c991013a027c73581f91dca0bdc7304e6b813e39ac17b8f329fcf3ce40fc8eec9fc707bc0f88ece943b1f7c3db41c5838a1eec51941c5943a280401580e7031a03a423e80a3013e3f8c0e28fe58c121a843344fe383da039c074847d01ba4cb41434f559f7a3c640fa8f54838b0274a47892b08920714514492b9e3207c47f141c5a91e071449580a3013a024c227932d1456095c77d8fe703ea19547a08fed034e18a47428feb1fca03f432084b90b7645caa47c09f1f2e3ef412b8449291b4cb45154f219eb23f140fa8f20a9170e2414e82e4a9134814a43d15d02e152161c1947ca907016c062548185460a943d2547f8f861efc1e587a5054a10d2a3ec29505c951ee9f38443018551e609185f8a8ef047c24f83b0a8eb16fc25c87030a2151ce381850ea8e326ac2c2546f813616f4464546d86f608d48d0546b833605daa34c6ad0d11519e08a834501895196120842b03c5518e08f9461847603e2a2fc11f28bb08f407c545b87020ed2a2cc5c90bed515e1c0834128ab0a5c19152b182324ac2a29c513006d51060369440a8a31b2c373544fa85603e404f8434a89b) (q (ReplayFast.packedGroup 6 0x1f2a52dc6010f4928fe3f49100945701440474a2988d224aa512c6090cc24fb43194a0f847650aa506c7c91413086c10c8057018927c62ba85ac93db1b3c37849e98da20c543ab473b8eda1b3439d49cd88861da405f83649393139427a8036938b007c935499b85620e8c19f452b9d264084295902293034054812873920591ee61ef87b921d626044c8cac50e3e26d24c0c7310e3626b24b1c6cf12af146c38847b988a21ee439187310e5e26a44ca87670d9e1bc427884ef133619e44cb47b987be43ac22889b50e4e1ccc55f8a5f0ece1b3c37884f109de2a3c33c8a7688a311444ab8a2b1312258c338867b0f7125f68ad807c92af19cc33587b9944a24fc514445187be1ee43f490e50f7211444ab896d9c3a2a8a4abc9890ce226123dcc4510f72255c559893f0cd62a8a4abc4510f722acc3398a8e928f111c3eb47b987be1ee45448947150219b454a494787be255c3dcc7e70f712236051809f0cc9126e01682e288a3126c22881c507be22344a3896d0ce211444a3893f152a07144bac601283125b649f897512da0f7c77c80a30142027c3b08981060a3ec4329904492db24fc4ba80a3013a19bc4b685ad09ee25f24a3c49b08a207141ef888d128e19ec54086711c3a29f24bcc5eb0d8d25c605180a125da0274017801d1321251e4bc894712e126463b089f0928f19b470e8974911b26245078947111a11047a749478f5e262422080a3013a028404f87ab127e2a5410d821d04de050c4f691cb110e24744a392ed155a0c14822856314d6254e3f1928288a3027404f867712a6255c2288a3f0cee255c49f899088a324fc22889918cd625d2228c93f013a027c220821d028619ac4a189e908a2430a4abc6730cd62a2453e488d813a027c51f449b89362714446867b12ad257e7a08f3703e23b32446c9890ce6273224dc93f139219c4335895713122732228c917227a472a1efc1c51e720f7c24d899108a222344ab867b12be27124f8c5ad0b5617ac281498d87a6221c48e87b4911b1104446495f927e19c44e4488d931226344e686731389114621f8a5b09421144229888d12be19ec3388a09127e2832446c02d1119114652d80e9005a0b8c24f848f14e61144446c88d273627c2228ca850ed225f4228900d127e19f43388a6692fb1c8c4be4a85887e027400e80a1005a0b141b34a7394b6128421f84538f524faa228ce0f08a210542294a5b887e285604e80a106ca0d7c3b3892c92b723d444249478f6a1c8c38d872f128e2adc52d863f12b62a124c8cf3913220f7a503c3bf028a0f4a4f8c43f13c3027404f821c89373ce41ef849b1321263604e809f043a056c20649898882027404f8f7092b7180440d49538ce63cec50447f99106471a229c09d013e114c228449b838a3ce41ef8f25065a028c00e80a1005a256c24f849121ce1fe44a9830513e23b8c161938b0935254e074802d05c6028404f8f751f4e3ebc7d98e7707b6254a3fccf250ff209f4206495385e6263224dd2ed1302126c051801d014200b4161927325da19f453947f98936128c248849f01d200b4171832d0146027400e80a1057e254c50389e1082a1fe497689891c81281e33b8a0e93c30cb400e802d057e02740508f5513121ea43e5876513c202a47828ee107b63c424adc1c51e720f7c7928a9f12b637fc5038ef71c1e071c806893f1e79281e19680e901ba3b7c3fc83b5140d1fe618289af0ff20abc4fc4a079512028c05092ed140e28543b087e31bd928564b681c714cd281e3378f0115351fe650a87f90f5e24fc50387b513f2245c89e91c69bff0cb400e802d1bfe39d44f882bf1dc537fe074832d01ba0274050809f1dce3b7c7d08335076a3eba4adc09d0142027c24c8dff12b63cd44f8c09d013e0ccc1978ee892b7122424c8953038e27c44ad8e0e9bff122424c8953065a007401682bf1dc6071c6ff89f112b710542284953865a007401682bf01d20b8c04e80a112be254c4ad82af1dc63d5420a8e419e060cc48044a9f9e720f7c7928ef7065a00740168a9f057e126424481c51e723c9405180a10ce227c470784511c82105497689891dc527c6196801d005a0afc24c848901d20b8c06e900d257e24fc506899f1d1a27a24c4c989055e0ad44d4498993120ac44f849e1932e0abc4f04a9f9e720f7c7928a9f0ce23bda77cc66f12d93bde3988952953f3ce41ef8f251ee63bdc70e8a9e9c83383c1828e40953f25d454f83051c1d3bde79c8f250fd237b419680e901ba028c00e80a1005a4bb43b082c3076a387454d8f0114cd3876051809f1c393906051809f153e387634886649c1f028477b8e0f03e207d479f4e0f9dee02740508ec903de3be26ffc09d01423bfc0f88fd09bdb028c00e80a1005a027c3e5879b0f3239049c586670eb6383c6f689e9153e37fc4cf4e0f803a00b49c580a112b6254c4c08dff855e0c1470e4ded813a027c0e38ded1bfe07e47074f01813a19bc4ba899f01520e941588f009ee7403449f873112a619c44cf47f98ff226027b8c27704353a3605082af1dc63d5420a8ffd1d1a0bcc8044f55a0063dec1ed8ff69e9f0274015801d013e059c10e4f3b927e19ac50649e582c24f6249fc0a3013e3c9a49ac93513ca24e40a5893e93cb051c0a289e4926b24d44ad814912e13ce63f387b69e33111c99643df9466) (ReplayFast.packedGroup 6 0x3f2613b86c493ef076ca754745852a0b8a39fc3c507e9196e4c3865b074a1cfa32dc9870cb627dc3af95268cb7261c32d873faa5226da32dc73f13f6196c3dd473f8e62261a32dc9870cb61cc44fd473b88d21f5a32dc32d012a02643a284010cb6242443a833a8cb71cdc3e287c1012e026c04c873f0e761d043b5841b0d921f547e487d70e1e0924231846b222e0b8c8a18faf0062196a3a2c7c1012a02644ee833b0e8a21cc456894709051d164c3809b012a02643b59529136e0cec43688f30e7e27dc3a28743076640faa94c7672a4f1c9c4f7552587060ba2a91c61702a12306460800300265122a90c431086e10ec88f551f87c60b9aa8ec29505cd546e0098508aa3315f497655178f421c42a8ac6d10ebe1bcaa22d4450ead544e0cb9402a8871244a215511896a1432a87c117018d543619791e2a5b7174c1c687510f051fae96d87ea9dc30a4c770550b8c121a8431555098d4226aaa83c7e10fb1541602e81689a331c8c38d8d1889ab1354a2855038246047c36054f78e4a53daa80c7250e3a1cbc6e754ff8d9e1c32602c71b0e623012a7ec11b077153ee21a8341222553e6a7b8d6d0e62300aa7bc7330e5e30d2a7ac7170e4a1c8c6b74d6b9ada1c6c6b5542f807650baa79c13f0cb543be035811121dd53c64188176a9df0a3c1bd82d4a6fb04449be54ed80a204bc0d3816285870a5c16154eb8c06198a0b5c24302d553a63d284bf29cf1b6c01b54e5896e16242b254e38ea251c2a70c69504e9445e14e9116a85f03f4a178078a9bf04fc32f91489df30904215838b07d204dc23e91490c123be4315531387660e041b34b698472044c9894b5f809a14ec37284d896b304dc8e04b438ec21b742b9875496832d045a18b5905662d7a5a1c2af05622da25a0cb4116a60ad45a154dd804612f47b85369825e0f949b454db852a0baaa6cc31b06c1535e8a194d587060b92a69c5390b22011c08185b5096a3e4c45f919d10a2235c26b86390bc5534625a85b526be2034a67d19d0a1153361418a3f05013dce3818f72a95f07e4a5754cb901a214c15c54c9840a030aa63c20503c9526e021949aa98b19740f2434988420d22a5ec2252979530e15f86f6a9830f64a0454bf8fc21b1aa5ec10b22c54d3e3f0934ea9770894a5cc129236552de11991b2a96b165486394b3a7c613faa58d3d909fd52be19a80aaa95b0e9c24354ab84261f2aa54c6910bf5529e9b281e4a94707e4a5154a581320a4c3f654a381fe02b2a50c04303ea053aa4fc14f293b209441d549b83f24bda975c04301fe4baa903c79f0c3d465e8cb914f06a2481aa4cc07100de1c42a4bc3d902ed52561ed890aa9270cd4057532f8d06229441a5003a0061284997549180e201b43cf8632a91f10f40f2548d8f4618ca2f0c5e10cfe5102a1ac10705e60dbca0fc8c922c61ff40028078a8330a4c193519986ea466299ec7b7081144ae177933c9d7b4d0c0b44eb78332089413045e18bc23ad634b944095231dd43eb4a7f83b60f1421845e1a202178450e8aaf14fe18ec0358eb51d7a19b43508a909d6b14dc2f08eb52202176c50e8aaf00e201ac53f863b1d6d3ad607880df0a4617ec75a5099922e44f48954eb580e201ac84c8eb49d6f3adc84cc5490a964262a00c8c3233a43e48d0800f2365178635594010a4603c406f85fb0bc13aee36786f295171e7c31745e18bc228740358a8b1d75460604b9180a8070dec9174a8b8c8218d48808a8aa803178429180f101be01c429b854b0bf642629f7d13d07ad4bae0fc92eaa7bf20ac0b853998c024f7a9cac5750ea94e4e1ed837b23154e363b480bf0b5d4e0625c8564a2cb08ac8b248819102245a975c0ad25d6053a96dc019000e4e4a806c43d20194ade26c92a190a21ffa939c7fd117a1422935d399015948b620387baa41f100c3dd51cd877e4b6a8d6c3a9090d456e25a938094f319ac53c513392b60f42880c07100da430e300862ea0e3214426b4f418c1218ba738cead033239c2796c1911ce1064e0c98197033a3cb20c9cf4103263dda823d20f05b5411614484410505410e2219400a01b076c10c50098252458a801c0ef01be0ee27fec463087212b27fbc06f00da11cc1e283fc9fdb0bcc17790069fcf1d9c37c4fe380e201bc7e8c6cf0e213f263eb848f0f7529263e38a489f8345d47dfc02105c53ef640188c30a621424004807a9f671d443a9870c9f47089c9c64fa1a2ba05da3f5c7eb05ad3e7e3cf87a3054d3e761958325078a3e6621d84309f2712d429385089ef70a3c7b9c37d05ad3dc630d81669eab178c95b88d69e7f013c088808a9e7b43dc2904f3b8bae148279bc6d70eb93cd62cd8f25897a15f2788c12b03ea0732782c3730202468232dc65b22913be6231941e907f450c17141cb882a0cc441f81cb000a005477c483f907e20f4435880f0616001c0554f03887a1f2a780c65503a13bfe11a837f08b53be61b694349def0194119881c9dd3182c26587a49dc7197486a4ee186ea0b6a746c05f0aba140273ac23102f139062b693749c1f04440464dff8d7e51048574ded84fe17bc3624ab788862ab610d821f0262452254fc5d30e9a132c2bf49758d2e494c99687e127b23f144ba86bf22c20fbc30087ab0c56186c9aa90ce950b09d43624a818872500a539c06f05ca00b407c4a6b8872)))) (q (q (ReplayFast.packedGroup 6 0xdcb32c1d72c3d598e1e583cd006d50b604d942cacb710cc050965aab4f44342c095a70c65598623184aaacbf086410e8113051156bead785acacbb0e04192565b8fc6118c89184332cb30e343eb5625878a11ccb1283fcacaf10bc88f87a4acab053c8ac825caca712f42bf56518f520f2c36a87a4963f1914320912f163d593e13984acac9b0abc1e8564b8daa1b3c79e557d8eca55f26cac7a90eca3c0a6bacd950cde35d2b24cce50cde3352b23d0f5057d59163378c5a915710f443888ab0906121c223824d085e087c18180a50675590e1e28473086159061e28473085d2eb615795d0973f2eb43398677173d2eb66d1867b175957beaf78d9b8ce619ac6cd55efabde368ab1fc037079653a2b1ec4f70c3558ee3358dc0ac7312f42c153ef8fbe1f529f4c6010c55359e1d382b5239931ce27b9342966f015c06048f998e6371415a88f90c3a223c0ad8d670c8e2cda47cd3ef0f6a050c48b861f11f244f426793e8ac6f056c31053ef9b9a4fbc65756358cea19ac6c05633856a0acc5df5631ac6219bc3358d8aac6336e433a8d82ac5f1b6c3d2562d9b7a19ac6e3562b856a0acc5e25629ac5236e43388baeac5319acb13c677174d589688b842eac2b1e7cb0a562389f216bab10c2090c3d587e21a843107160c92652cca50cd632aab0ed61d16ce19c4651561d8cd619dc5b2561b877e2632673ccef0cd6339ab0cc66f1b65585e15a8bbc96f32de43358b7aac2b0b7c38a56138f4210bab03c3c52a8d0f5644188f707aa581c37356118c06186c9f1960f897a583602f8500ac170abc615560992b65142b03c4cf0286187ab02d605172a19d45d756058cfa19dc6c55601ac0219d433b8b92ac0719f45a856019b0a19f45d455ff8c0657f6030805d0c3d57ee44195d0aabf557c19255f999b219ac66d4c5f98be19ac63055f7855e0ce2afad5f50cd619c45cc55f59b2a19dc5cb55f3878a10daaecc3972bb157c61d191ccabdb19ecaf6555f8daa557a9f4d3e907a157be33686731b6d57b63368673174557ae1718710abd319b433c86731afd579e0188324abcb044c06055e3855e30627e0c11b1f81108ea8484230fb12a7637c86f309f62a72af0c2b31775256e4ad83d6abbf182431555dd81e60a02aedc2b51103220485455cf887a076cae755d9849a121aaebc51b0c55575613e86c2aba70ad4ae8c3bf07a1573e33195cd8f361f2aae5c5d301f1572621c83c508ba10c2ae3c06d0c652e36ae395c9171a19d45cc55c98cee19f46ba55c78cf219cc33d8b90ab8b016406155c3974219f46be55c192b60f52adfc5c70d7d56f630881e10cc556ee2e3857eab7311cc3ec55b78986173c2bf55b58aaa01542ae4881877e2202ad9c5950b8e186c30286030b0956c62e385faab0b038c07295849667095c1298b32a7df4fbc3da55af8b0a171c2d74b1396262df258dcb1b1acb35943238b32963719043228b1aa4d3028c30d861d097a49a2ad6c0330b0956ae27c8a4cab534d843614a378fbe1f622f0c5e1146d569e07a818cab4b0e0419555a3806200cc19580f70b09568607980f52b09567e08e808cab3b00cc0118166ab3719ac69755998bda03e2acbc7a70fca1f2aacac60b006d564e0c18630ab23098c07c558f88e61f72ac6c7e30fa9562e2659589897a1bc2ac3c2a5052e1bca4a3c76b128d561619580350b09560e3068036ab0318dc31d8d66aaff1e7c315557d89de27b2abdc3f72af308fc09b81e4aaef0aa437b5575824217ea495c463125555ce3358ca8aae33ba42c2556f91060f5aab6c18d0c654fbe9f78916aad700dc1e695698c1a1e92ab3c60d028137266e48dcd0e4230baab2c0230589558e1d78368a7fb1e9c9fe556181e60a229d9d3b3225a471aaafc2970ded557627786f6a1334264854555b89f6556615e86f6aaaf08dc07c555589f616ba8c5c0652315554e1c083b896270954589484390860f5aaa8c29d07120caaaa7c0e301c20cac01881e2aa9b04c40b4554b846e0a1a7aac1091ea9072e1b881caa72f16ec9cb52f581fe4bd29b1c24726c5477611491dca2df08b48b74865845a21929a0c115268146e608491b8aa47012ca9154e38ba6538aa57c10b295d526e07f949a94931f145244fbd82123ef2782c0951e0951b6033946ca4ff041493f54698b6e51a2a1ec109287955261249420a2a70dec8a955218f425482877c09d21dd53663b194d8a6bb047c9ae54a182565282a49c0452925529603394a49f830e0c7e04f01845e3c02aa3c7ab14b5506e08b941aa8e7170ca3952e382064b8aa31c38528c555163f08fc4a71f010c9c753e1887a4f82995c10326550c2e1bb830aaa8716fc48f491b846a246a489c3791225244601d8910aa3f0a7ca8f54e58b665392aa0c2432989528e02194a293d31d8c4f4526582364992a19c391286551ee08b947aa553045c9545321823e4c82480c0fd120154fe381841a8e771f8c39d53c78ebe4f1aa79c24329e50d261c583489c1f013c707536d84864db288fc74f223d54f63ef87d6a16b0e2485a553b8cd619d453255398cfa29a2a9bc5810afe180c25e861eaa6b0084011832501ee15faa99c7030fd554c60ed8664aa5f198c3d18434aa5b025c04c93b2aa571764a94c38d01f1549e15a833c93a7549c4e7875f13a52976392872314b9549e3b387631571) (q (ReplayFast.packedGroup 6 0x58d433592fd0e5e357a455c3a7131a42a40a188aa91eb03c40148a1d2c5a3f4c48c46438cea363a014c723143a190c0148aaf156624641e683cb0f46355cb1895ab006e1ca6273861a8c8700a41e683cb0f46287447a89190e52187430d815b02be190c58f864509c625244a596628c872b2c5638b3f006e190c2718d708e5323d401483c513ea1ca46ab866b19d6576c635472991ea2874b1d88f5143a2b1c565891900520f341e587a3087a076c55486670d3e1ca40af80370cea15c46c949f591ea2b0c01488f513ea27e448c83cd07961e8c21e81db1552199c34f872902be00dc2b89672958719ac6534a5b856a5704a2849eb825647ca47cd6a72b4d23d6391891900520ef43d18a1d1aae23e447a82b50cd631b247ac3d1110a23d4a2884cf0c3e050c52d48f99aae2874ab947298c3e08742cd9536805324644f58029143a03c47e987291b6e3734300866f1b1223e43d78ff719e51ca648c96671fa600a45618c690e52315c97e96449587246430096670d963f4c4f5802915861ca47fb964925fa3332b33ca1d12323f4cb339630acf31e94a73c6d929cd599e0148a1d12324bf4b32c7251ad127aeb3380292cca10f4b3c89190f5627ac30093d90c36057ca74871919595b7e273861eaccf00a4b0bca1d196158263398c149fef3fdcaa386010f5610f4b3c964127b20a940af861b097e599a561c2b5077e0f4444288f515861b9a899c4cf08c344cca2840298e4619ac48c8a1d08c200a4b1892fd0e4a358a889c4632cae4c2a52dc6010c36133cb04446188c24f6448c4461923228742308a5b1fa71a844fb4a5bac2e32a2230ca1d1232056c20880f105821eac21e84612c3e10d41528a5a88c3080c0ed8fd31a7a09645984029887a59e40ed84352226587c88b843d03b610d41528035086211844e886090d3e199c014911d0afd5b7628d85549fcb15847f256db90de22a248cc91901e25b6c6cf8d572d995b6e48c80f11aae5afab6ccdc72daf19cc6d55687a3b2178a48cc7231aae246450e96871b495b563d0870c923319cc48c56d391622022b3dc6a70fa92466391967a91572464455567b9aae2874b3d56d18e321cac61656cf86060ce2b27d64f01f158666c28d572c315b363368db2ad9731a43368c60accb10f40189664ad93303c3378c20ad8f02ec10f4da98ce636a2b0bc2b32c2d57ee15a95faad8b205c46594e498bf19cc62f56c38d961cf2201c40321c95b062b89662ad7f19cc3358d96ad7b0ac456f56bbab56139cb3156b98ce6327ab5bc5d90fb15ad62769636ad671a9c28b8630ab331794acc436380e20d8a793c1db1e4d5ac602b8166ad5f0e4441f56ad8de2018415f56ab8c86356ab54c73117ad1336305851309992fbe1d383a517dd5a9e2e88580ad4b182c3d256a38b8e1602b50d157117d328e65186730cd6325ab4fd1152d3b016c10e569b93921bc2b4cd1172d130f9c217473589ea1bd2078c7350fbe03c46ca8d571ae5323e3398675191d324664c8679192159f6b44967cacb7118cb2d56898ce65a22b48c6090f495a2633a8d7cacfb369433c8d8aacdb17442bf47359aae1cd2b2ec6cf292158961578c28abe31c341c882e2abd3146c2ae555f852e5972a61c6cf0de9524628d870c9947328c64c51158432087408980c49e7b060c1fe4d759502445c39fc45d0e7d1cd639a80f11ae757a46ba86750cd635ca51cc7a9147137266a486751aa51cd639a8d578d42274239ac7650e6a13bc6ca94c32d0a56bc04e955f0de210f43d086d5085e599c3e894908e6b1cd4a849685087a5a243b291150de51cd63b28f211b2a076cb42969909d2355c39a46398c72571a6cdc6370c7618fc58c4d57887a1e7c3d086d50d9e3cf4b3687d1085d1cd621e8d950fc61d9479081db2d0a5a6427496250e6a5a1c0ed843d1b2a1f8c3b28f212d0a5a6427496250e6a1bcc15f9691052a1f3c38786732d291e5e336867319c91cd6b428d950fc610f43b280f10f521bcc15482bf2d220a5487a84470f9e17fc38787352be2328239ad69b178e59f41e8887f0f2e366c3668d570e6a306a6cdcd9b1b9159f61df95f8ac4b5894b3e818308215a6e3d787ad19bd5a660ed96850eca1bc437c86d5057d5a5e886862aaaab1d9405d9554ad2b1cc438d8c2cad0b1d9401180bb09f656ba31ed6872d0918e631c863d1ad157de1d295f6ad270e9419c5691a3de0afc1e5842ead1f33d431a8ccead1b0efc3d783dc994719b4651568ba2c218b2b44c7a10daa587ab43c6730cda36e268fcd1f1a5d5a16b3d8da4ad070e8c24155f199c634dc60f95f118cd347e3208d1ead03336c31d8cccacff19cc3368d38ab8f2ce45908635165d3cf60eb809f2ca23cf4ae396669e43027405180dd01d63c82b3ec4730e7e01bc88b831dacc610ba014c029054e0c7407c567b8cd63672b36d66d2ccd59e604f802d2c3d59de090913eaabf557c077831d2ccd530e01a80230da6530ab3ac5d10ba64fbab39c675192559b60778324acd708ec10c4bc78e5e1cc45e345e18e5e322a078d66b268613f427884eb087a44bc300965101e2599c04f966908c659c2078c0f10bc2118cb36930aace310c421980a12cc559be04f80a1086559b60778fe30f0559ae23f934309fa13ac21e912f2cd21804b2891012ccd59a606e80e70512276ab33c43d2cc6) (ReplayFast.packedGroup 6 0x4876031921caf2700f409581ef020a0734b91807aaf2316245af578f846652e2bc6c5c11f255e2e2da8f92af1302841c480f8af0f16ec25c8508af0b04ac11181cca65315042c69328af071abc114927eaf0304dcaa0577f8b8e1664a8780c300460164a6c857e904700f4411577d892e12343e5577b846605e2bbcc4b50a4e5dde30b84d6aeeb045c2e385990186008c2be57738da21d5abb1d76311515dc6083807caedf13c43b389ecaedb200c03d576b916e1362bb4c6d7158111561bd8454aecf076c218c43d08615d963a8857eaec7224c8e457618e6e1e0abafc07100da3d02557caaf13450f761e1844907b92abe50e8731155d4ed621d93b4aebb118c985575b95820c6cb094ac18ec62b02bacc4f127715d5e1c694811f395d5638596aaa95f010ca574fbd8b6a3ef28cbc7c5232d52ee0c894baab031f8cac055f5817e4dba7e4c7e91f9157b6af695f4aab71da4aad53d18eca4f42877c24921dd536621d94d8a9270404a4949f18ec227c29c7c0ff271d4eee3ef93baae3f1d9cb8f57538fca100aa6ec4c929b94a360ca928ca4070dfc901539380ce4e4a8c4c06523114e161139384a68f045c9a352bd86ea4af2a00c065280101260248533096a1b9430b84daa3371c0c8cd8f72aea314f4020807aae9f216c4018079000e0b5aa24c1971f7a14c487c8173002e0014a245165812e4592ba6c3af075a03e2b30c7e12cc14eee9dd87d4ae971e043eb5749a6f61f6aba3c05f09fd5d1609091c2ae8715b43305741870e517ab9fc46d08d603e2b30c6910d89560621c96609ab356046ac86411b455cf61a0848f0865558e0599562ae77015404757398eae42d438a5737ae0e0ed2b9ac09d014616b2b99c09f0146199ab98c1890c5e5bc4316572f83120fe2b96d6a72ad15cae3d183f6ae53044406257278da613ac3784a678cda19e4533570d81c209b4b8641cb8202072ab92c7a107ed5c8e41c87fead03110413b821ea6eb19843339375048603e26e4cdc90ce619e46a64d1fad02347a303c6030c0e4522b90c9e102b659a2b8fc6d505761bcaac3d587065555860719560ae3b08dc8a4571b843e086c0989436ae330f248a45717806e075cb384f2d860a0ce2103c68d1cde081c3614e6f8d1a26aa0c9c1931d0a3cb47375405855e5012b8ac32f09055c4e30095aaae23027c0508434ae1f1f0c10f570da292086a680c0a31a01312e1248430989331243398c4a9a4f19d4693570b87ea3cf42085709ad4e5a42a9bc1d92a6d5c1e1c083870ead5c161c08322ae070c1420b56c18da21bccb60970180c21bc2971c04725c55ab63d082992d595bfe11f813703195bf61209148a74700c49d14d01897a00da67eccfd1a0218ec6854cfd8c6e33f2b7dc00f11915be61c5832aadef1ce418656e9899215f2b40d6810c825ba282bcead20ae0bcc81449eb86ee27aab7ac18322820fdcb79c38f05c927ae20a89eaade317542905405ad0650148e356ef882a2b8287bc61103b243dcb76d66d0ccd43de33086630afe076487b56eb83aa198ab74ccc9199a18dc66756e7ad4e1e92b72c03d00f53fb6479873c9d3f3a7c7458fed1ff533f63208cfcadc70abc8e356e1849218c262bc52f0a923a9a629cc570c6e314ab60c6d10eb647bc37956a7878e5b02949c05b25253a7eb538e9ead830f2401b56bb8b9617d2b55c39105c9571eae38b170c8a354aae3c63f0c6e2c62a1ac0672869569ead3965e8c7318e4ae396ab1b495a9e17c82ed1d255a3e9278630ace72724b33c60d07921e92b2cd0a7006e055c30e5649843e08741319148ac8b02fc2d5563b83060fea692c62b1a471e8c1fa4d1fad1e338a31acd1f1a4a34dc31a8d429a3f347c31d86371a453a7e80d8fed1d3d58d61e784be918301a4460562d80be059ab0cc1d50ccd57860c58632a52f04cc94b55db81ca03d4144559184da5642ae0d1f320360bdc74f55a7847a0862ac4c7a5027218ba432c29310c955ce13a80f901662adaa9bc6110cc554be22491cca3e70bd417f8e92a227110c368876306361d5c88981db2a5e1f4c2195113a3e6444c368876306361d6c0518757088602fcaad89cd0ae60d9c1c382bb0772037c08f803703ae086aa70c86310894c0e34c86c0a3e71d8c368831b0eb61d5c2e995890af9444e3d490a98ec6440a7fbc45f26053f4e3b18a3e9f8b183c2bf4db78fd209dc7e24b1f805225d4014843d0d2e4cb4aa2944108ee11d41388f4f163d364e2cb87ca9ae34fd46b84d8f8c5e4c8c3154ca78f4656ac0ed8ca69ae313b42f5888f0c4218143f086c70d7e083c6b2d0f30b51357e19a942e99d72cc43378b2499a731e415a8cb8994f1e8c49f96c10ccd31ae13886c698d325d40144b1f8fc203c4563c6bf29c21b1a561c66d0cf2334a553c47326592a9615a95e093f3118c99649d18d1a27424fac7e92249252e13894429293232c46a4919923219b43378d7c9233367433c8d8291eb10f423b81d3086122ae23a9659085d03c62f785e701f100a60788a1d005223d46e388ab123225246c2866f1fa636ca4a4d12f25fa3592455c02901e223d45528aa7143a371c48c88ab0f460ef41e28cab19de1ebc4c681430c3e58643d196ba915700a447a80f1195624643d58c6f143a371c21e86011fee444c6778d3f0f5e0efc45548f591ea00a407889191aae))) (q (ReplayFast.packedGroup 6 0x15b42d558a18da200cc18d83cd15824bb488285d303c215f2c4fc0a101464bb2aacc76709fa5562a6cc31b08765364c4ec3673137045406158998daa0aec9e858978d421f52c4ac34510a9624e2b78754b1231e743e387c501420274b88836508a132ce391871b1965623e0f6926a94931e743e3802d0142007404e971114921142c46c5170c5d622e08481071c7562260948174b10f166c9ce5247a48e143a65bccb717aa0ac461f5633979a32ac1588c3cac1758ccb058c6eb10b5f7403d58838a9e18bac40c7a900a60b1414b82c10f8e1f1470790dd06c961fe45e88dcb0fb076cae4564fae9a593ac3dd2472f0d61e62cc81170b8e17dac3bc2770d8561d60c5862cb0e7202ca51549b8452526ac38d24700fd61be35585f8b0db22f4459586b8b6a61a686b9786b0cf166c28258598ab61574c2c98658b424e72935c1032f0e162c9354bb38f521e9c65b814b1765618e11894b8b0c3047c1b4585f82125d42c2ec26930a71a6436152558f3608f492a56d19b4219145964abb960e0ad459d49b18c6e18fc59a49a3974205245b649358f52614c55d89b10c7618dc31f89a3126a31ae3918aee9347614c3d487a71346052c5e749a38f521c8c5a949358f7e617463581430f8e27843d489a3180230ac49a96d0b0bb050c3cd985d0c5e01b4c2f81430f8e27843d487a7126a601ac2fc7a90e46300ac2ec7a90f8e1efcc2e82710d86087c31481b90aa2383ac2ecc011856146cb6849b195761ea43d398070f4e614c5ea814b16ae052457989b1136a1ea449a94f7181124d60a187990f8e1e6c28d862f0c561c34388818112692aee3938abab0b72cf40a48cb89adb1f1cac880f9022a087a55dc7a90f4e53dcc2981430f521e643e387a70f361cc465b8abb1ada2afc0a4814b16762eccc2b862f0c56091cc2a870d0e2224d62ec8391126a6164ac8821eb0b3045c088855cb0af146cc2ac7a90f4e601a49ac06d02861f1c3d580f9093627840c18934b0a71ea43d387ab30a61c9c3988daab0a71ea43d387ab18321c8c60f585184f61b1abbcc04b2ef1613e1e0984d860a1072c25c42d26da595ac24c6d7308f1dd43ab584582625502c21c7ab217d61061c48714b07f132432c8584b07b199c0b58660a1231cdc2b18583212160ee18b9104b0731dd43865837943a2ce43988aecb06b1d9c8a558338eea1ceac18c7670de560be08c8282ae5b5cb401b57418bb25d02a98c5752a6140ce35487d8a06317642e893869897090c625501d8eea1c3a785c6092dd100368189033203a0034785425f8d62097ac16c063020e0db492c5209afc20be49044bb18e462ec2c15c6013053060c31758278f561f2ab2ac129044a5952b94c04f2e514f9e02c93e6a64b18049ec861b00be4c9255ac601156960769ec8f9780be186a775d81d1f2e3baac12c7650df1608e09881350cc56086348892ab03f02841c69744b03b07e4775581b83f207bc772506fa0de1c0480f581986f60b62a99c5c32a6520be24f882ea56f010425b858d256e605e07e807cb02b089c086881ead6f5adc3c15813871a0caa3d8c7b105a20f723fdd0a508921feac08d81105f60bc480d5811a00e0bd47fd50978fc65cfc3ec50358d7e0484361502fa12e40bc37e9034a12f1c0437f9096b01f008c0464efb9da23b1c76985c3051e12d4293919a9dd73bec0f78eea9f2f07d47cb58079866601c61a8717186d603661a8bd5056a2f12c05c2af056232da619c7310e461c6c619580980a6591ac03c7270e3e373aa65c045066a532ca49449b893603e2bf0c03f2fc1601617f8080b00700fc03d4f8b871e20fa43dc25f109621ea738ce710346065c7c55801a7460582bffc2f32e9d5ff68a182e4aff700c40b057f9805e1402bfbc03b01555fd694b8160afe704b40e657f18882086abf7d48106455fb62e8865d1e495fae120842b26a15fa62e88f24afcf0cc41b683aaafcb520488c5209a4120eaabf1c3db02ed5f8617c8078afbf212c13057dd900622d432457db897216ec28557d9807601eabebc0e101ea17dab29c5c72ca55f560548af8afa3007cbe8441987861062be9c24303c53b9e04c80971dcd5ece37697b2afa300cc2805635806a00ccb1a5245844a49140b857cfa19a1b1abe6c8bb10255f2e02982c5057e1d9c37853138f6e1f043e1931307712dfe5d58ad904b22dfabe4c11904720a2296cc10d25b10e2614e838905c5464e097919303195f1e3a2805301c645d28ebc11b23ad5f16b2f823904315f0e0288166af83048cbdfc55101195ef69d4850b2f77004c00c8326af73180431645938b260cfa97dc52d25f55ede25e966caee71d7cbb957b587220ba2adfc68f2b7e1982930c183037d0b1e0309261058d5ece03082c6af631e7c3318667099659b2bd7c5d10af95eb63d1862caf571a0c0e6883911d95ea63b093fcaf4f429c30d57a58af61982bd1c60d0c5d5a5e8799696af43018468053f38b324fcabcfc6a126e55e7603995c0a49f493c2e4862aaf370c7c1898028a31f08dc04f8121231d5e669a48280af2f08dc0f148cf897216ec034809b0456207c40b88d1234e202c2b291e1038e02c2006c73906e616fc2c5800d066200240038567061a21ac467400d8b160cc439c8373021e16fc00680af1012218c458830f038e15a200dc4b7009a006abcac20903c9) (q (ReplayFast.packedGroup 6 0x3ac6a268f629d473a8c7b4858d1dad3a8e2c885891da93a8620a83109d3b12d4a054e9b8f52497a74cd1a706153a5611281769d2301842824a0181fa28026f9c7a7082237ca745c05702d13a1e02d87a90f563a1a744c05f02d13a1e25e98669d070df417b923c9d031e9c2088e069cff24d47054e7d8f32524273cc41107ed39ce2e289229bbb1e9c2088ddc9cdb1664adb4e69a2c6500400b85089ccf399c17b82f11d15399e7fd82fd1d252dae8828241085d2b6656c8b9d02922daa732ce691cce0bd47324e6985ee0bfc7834d55ad5a0b02559c2f105ee3a3a538cab314e12d1e5a38fcf05ee3a025a3c2fd05e23a0a571c6730cee2d32559cab304b209545a34ab397e2094c5a84a7195da2b8c12b8acc94cf04f40f1402594e200945338a71004a3a22555c6170a4e2c5a53ec6e51aa929c617d82fd05e23a42533c2f51d0d298e08d8a5380aa0232527c11b012126be2a686f093535d8c24143df887e027c1ff973d07bd233e3b288ce933f26bcc4f89a8932f13c49fb48cf89ee5cd2006c997001a1c8c398872f135226543b288ce932f2a2400689970e62267a4cbc00d0cde1cc44cb4a1994ce29f43378a62940b0274050928e801b287400649ad89e24d0a4c8c33306623d1a4c2c4392e2125b633c866f315d126e234932c889b1da485f400d9322003428d8a5f0e6626d2225c0a301423cda202cf2d060a3fb44364307860a1fea006ca1d00190c061dc8a1483ef0b141af402585ee0bfc17e8ff8801b0c040068989156626d4074802d004a0b943938733157e297cabe867514ed00964da89910e4e3f4455f400d801a26d40128a53060226d40fb8acb001a0bfc17b806301d20374051809d01260284016809f060e57cc51984050762275c1829013207e40f4786903905ca14dc2dd84b901fa113422586fb233d101607480dd0772110c2024307860226d40fb8acb001a0bfc17b809d014200b4c5e8a33060e110c776835f06ca27843b3939a880b027405083650ece1012183c0e901ba02841d889d7060a404c1f39036860300344da82fd05fe0bdc07480dd003a0284016809f060228cc4b6849b2be60c1c1d882bf1ff20f9c803449b801a26d41808a3312da009607580e901ce009406e849b08120ee4bce496d88c662da180c985136a07dc565800d05fa0bfc202893112da26b44eb8f2d10e2220c18049ad8f521d9c51f496d94a627f48e3887f227a46ac454896d135a3c648e449ad882a120a4b6d3b3038e25b2498c9850cee2aca180d1c713f907dec4f8727157d029e8ce9786801b07dc18080a7316226449fc98c1227603ac074989f0f060034184c7651261003601680e905ca03ac06e85f9001a26b45278aab14e20ea42ef8ea2801b00341848e9692633c84467c4ef2e6921861e29710801b028443080a3205e027404f86ff0dfa00347d5486190c21bfc37e901690c3412c380901886131c0475c430183ee0c0405343078142027c1e29104860303a406e83b9227626420fbc0a7316203a406e809f0d9e1c4416581f7072e0ed41dc87672276572475d89b513fa28cc154830110c2471a0fbc307313e0284c5e81f7143a2b2c4da8a3313ae0e941828e9883ef0274050876706ca3bf43e184430f6e027404f89b514a626141d48e6703ee39e2183d89f01ba027400e80a1011a6304abe8acb136a29dc18398bd14660c244eb876706ca110c33e89848613028c04e80a1074a0c14786903f0b1a162c81d90cd20810c1e07480dd076a28141dc40a7814e39b418387b908c662d2183ceed014f62c405383070612233c074802d05d6007415f8463143a26d42049810919f02740508767318d0c2607480e70f7211f2183d8c93161029ec58989f0146027404980a1013e60248378e9d126228645658a531d2a3ac40e28a331cfe112473e8e9b1cd23acc7508e73060e0c1418481010b7612e4115812d119e49648b68563107a029c0e64eb1b13e03a4050809f086654843e498ca9d2b294c50c80e9014200b404f8ac505d63a54519843708661e8c21e97331e653a5673f84490e023a5274ed8b101d200b474e86cf2bd53a76a9e989f01d603a43c14e7f8142027c74e8eb11cfd632e3a28ebaa0df2874c04906f14a5602604e80a1316e11443b3843f06c941be4da8a190f5211fcc048a33089241bac04c02501ce03ac06e80e90936028404f8437316a10243d19809302141be23f802501ce03ac06e80e909366324562840920dd632606e802501ce03ac074849b1fa1631e21d8364b18b03a4073845108f95486389809f2a421c42c61cec50dca3b42c60c0dd003a483c8ba58afb15e2a3ac5fc305074e4002c5ec0a1013e11ccaf958bb83e20972c5cc8c7302962de050809f316562d6050809f087610cac59c439086562c650e8405880a2afac1cc6d730713ac620a8eb0b15f24fc5514a9d8eca2a72c56c03500660f3ac55c7650de1481e367984096eb13dc90393d096e362ac5ba867316e162ae33b867b1a1562a6019860f2fa7199cbe98660ac4702dc21d876906ce0da418b81232c4600da5bbcd2f0cee2ddac53cba10ce62ebab27c6770ce62e6a69cc4432c9d2dce69c8d110cee2dca69cc6710cd62dd25bccb790cee19c469c58a58876629418b831cb14b00dc0f09670a6df139c2b8936e8adb15b43478660b1471da41d6974d01e2) (ReplayFast.packedGroup 6 0x12d4299870106de4ac4762828f259563461c3811928320ee27dfcecd071e0f9c7df90e6b19f148c2a1852109763b42c66c41503a1632e118806507b6411c8d09187236e005416d5047801e004482354a99dba03dc07185b90b8617142df8ed71da63b6c76a851d0a36632c36b94a92889632e28d910d0d1a43827f6c225044e1fce75f83f31d9d0ae607280e101c6037415c8e5f023a5f049cd8ed685730a44154870b1da61bec07d80e5007e14dc17e807d1cc21ff43ff8ed510c63fb43f98ecb065e503415c873731861e2c25e8ed70b2a15fa7f6c1231dae3fb42da85b91da61c2c76e4fed82463b5c01f86fb1fda50f47694fed823e3b0c07d806301321c2c76e83791246232475f82291fd963260918ed70b6a16dc7f68ed29227046c72f811f1d86048c76b80fb01c6244c76398c9318e0b92900d15d2401632607d811b1cbe048c76b811f1d86244c76380e331963b4cc6482e4b197047c761811b1cbe048c76b80fb2891632607d811b1cbe048c76b811f1d86244c7638035032e08940728deb0a42148c7838ed930063b6c35a87fd11d61a22c63cdeb0b6a16dc7698f071db5244e04c8197044a0dd41778923280616dc2dc8ecf12263b6ac60c18f032e063475f529586da0cbc904929523c162f645e904b2162428c76986fb315f14dc287531d8a96041c3fe980503463b0c3c5943e902b148c07d8ed7287e04747618e5f1db2068cc0243ed885653cc03882490baa50ac07d838b1bd62054765811b28ae397c762819707da3b1c89583d9263a3b321f6c38929160fb4ac2c7090f49553e766917d1d893dee08e8ed702364e6a40ac42b29e61754124942b1bd6205476a865d2b0a45243a99128902b3dec21594f30baa0924a158deb102a3b628cdc7370655205607d80650b66026c92c884b085602840cc86b5102a09840f6847f28ca553ca04801f00661b5cb734f7b80ca4fb4b788ed500663b64a32819903da205215bc37d023a466cc578ed30b920adc37f8f7a856f01ac42b885b234e1fcc87c817723660f6c002812d283a3b3c04f925d048250ac76280f91d920e1415b8eca9ef73dec92e8ec4b163005c00c91b310620b5ac57d19b06fa1c0c2e1986728ea366c2888ed51da212cc2ca94b180aa52c2c33c8c3118a43e48aa91b33013005416b519b8a4615442a98ed31da212d42e18d9b2336230c00a929cafc701ac75f8225001a433476898090aa23b4c31882f51b363b2c46193012fc5602608e980901195f8e87c97e31d9d602602982f11d895f06035811b01f15e7620981ed03c55cf6113837111915cd604c83772341594e0d68ecca4830dbc1ba8ecb24823b22a0ac4bf282957ce76683eb1d7d57ae3c48912a2bf457c13055c78f123b2aa52c119287e397c91e82f9007e4dfa9bbc2fd007e398274cc29d052a0d7c76b85b500d20cb49bb8ec3021a529421f83670f82087c74c922f891e3b3274cc29d1d92026414f828d00623b3c21784ab245e0ddc0f188171d323b02a52c29d052a475c1af53f180420a7414a835f023645d476497c11db23b5c76681b7035e3b0c75f86b500ca08948eb8ec3021a063c23f93f104c221142478ec3021a02647678377300e1c2c46493038b723b72427c02d052a3b14a52829d00420234150854f0dea630ca9092391da201342a88ec9051a571c19682b9109e218c981823b046e3b3c1858ec0a6073b5c76c8ec30d6a4c0c61555c7852a0a740108ec5294a0234150854f0dea630c93295219d923b14765835f065e5482a52c29d0552046408e811b1d960d7ca52552185f62f02a52c29d1d920cbc76c8ed71d861ad46f58f070d820bec5df5419893e3b329cdc78b1d954dfe084807ca6ef3b34990838702324362990c7851db949f608c85070bb649f42aa8091251f06dc766527d80aa439c766523d8a5a3b62917c227046208b47618ebf1d820fac9bb51e387d63b328d8c5c30a1d467e03f82f705fa3b1c8b6c7451d8942fe2e8983ea0df0e24825c3e71d9940fe25c84b71da63b4481dc54f14a540e604c9418a05f3b24a048ec0a033043c1be82f30a6254ca80bced120271654b294e838cba44324bec6ff12fa3a0a7fccebf1fdb18a476d4feb96b23b324bec003002225f27e7cebf288e48ba7d5c43d043d3dde03a8ecc9ed30be47624f638a663b627a3cecd1e6f06bc799ce5f129714d476c407580ea3b0c93e81ad026e252c7608ecb045e08b476d8ecf28863be63e9943f0f123b7203ac2230452089c7608edb1d9e18946f580751f163b1a03ac6291df23b2476996ff035e397c76c8535031e01d4489c7d31db901d603a947300124dfa03ac5c30e060a4c04c837d00da019c6f5919b0a160bcc17788bf118a46744638ecb1d8a4554403891307b201d48d0894b031e06b48ad807b1d863b4401c82230452089c7608edb1d9e027c09b862521ea552425f803680eb041403a8ec3294a049c93e494badfe3b04111822d1d863b3c08f932112964d7278cc2f11d8a4c5c7664f0d835e3b32775c00d0f0a1e1c76b8ecb070a24326cdc703096a170c28842b785220cbc15b91e116534f2c8e4487ba3c61204113887a8c8f0d4c9494641888602cc10f46398c72571c6cd86470c822ca24afceeb12bd3c1e31191429d0b3fac742819b1eed3bb608291b096d710ec5b54eb9ad4e0fda759c1810379))))) (q (q (q (ReplayFast.packedGroup 6 0x636c76e449981e60b8c01080e10496023429182e11d860e247648099052a3b1417486fb04423b4c17d8ecd1d96126476b810d0b6a143c73488c306ee43e476791b30482507224cc0f305c6008407082e9011a148c1c48ec901320a54762828d0df6019407a90cd1da24cec93284b5009a54442478499117e0d9c3f68769283a17e41219506a1b3475c86c56ef83323b628ebc2df02da49b476582fb1d8a014c16286cf2f964334c6950d981c203cca3e82e505d23b14010917505f63b3476583ff23ad0c9e1da8eca8497397c07080f305fa0bfc7628ecd1d961d141f583e71d7e092c86c8ec282ff03cc17297551da60b8c1ec86fb04423b64299832702fe3afc0bb883521f2231c401850d2a22143c0048ed10b6a01fc76b90cd1cbd0c9ebaa8ed301e60b9476c853305c60f6437d80e12dc20c9c76d8247047a3afc761824b1d2a45d441a8055118e54447684327aeaa3b4c07982e30b820c9c0c58ebeadc30914b70524d9cbe088414a8ec5007e5224b778ecf047609141208ec31d7e5074082924caddf397c14a9489053a3b2414f84472df63b0c11b8ec1086e5bbab7dc4471cbe0a54a4496fb1db6091c1258ebeadf71abc9968aeca9130bf47624327844203cc17282e32eaa1bec1ec8ed302ee14cc41a88c70a1d094676c80e101e6063c8ca8e5f05c23b0c8ba819900423afc76682511d8e0fac17142519db2465472f82e11d86066475f823f1d82025c10b818f01c245d40298ec500aa08841bd828f31860bc4a44832704a22d4ca618b54a913465472f818f01c23b648ba80531d8a0b8476181991d7e08fc1788217012219fc07a80ed01ce1c0476985510d82425c5385427af1a1a24901c8e31185465676c9447034608e47614e73a4063b2a36dc76b07b2038407982e307120ba414a8ec91d8a02641bc91951ce61b6c72f519587b203cc17182a105d21dac07a824b109e1c328c5c22106fe170ca00918b0132004c76485110df6522a125ce5f020a3b3c11080f301da039c6f5824b1dba4654b7d82fd1d8a3b3414a8745290a63ac1f183d90df61c1c76987a50a6e63a476d82431d8250749069489106a43e476888c71006505403d86110012241c2858ed70b76509ab7dd19504963b7472f81051d9e088407a80f300c637acb7d83d9121e3b1401f97b505c60e2403c86fb0e160a3476487fd1002450c76983772e6a218c73085c11daa3b6cc1f82430e6e3a8476056fb9cbe041411096fb1d8a00fc9008078adf7092c76e8e5f020a3b3cc758ed30a6e63a40408edb0ffa090c4159209a41a3b028cac24b1dba397c767822101e63b2c1b8892307b2227a491ce5f05fe3b3c2408371020a1d14762803f24120cb41978ec9053a42c485183251da61bec3a88e611da9092ec6a8e5f020a092c76082431db61714c728ecf044203cc07680e700c637ac49182fd1d8a3b3414a874531d252141ec83e31da61c243d2813f282a3b4490294892df61ff2491cedb0b8a46541ec890f1d8a248cc76c38901323b228cacecf020a08848ca88592405227e082848105fe227c22c58eb81e61c2ca3e58e9820a088407080f30a6e1704460837106ee3b2c76498e786820ed2125d8e50442397c04b824b1da61bf42e185370fe2206417e82951d89092e126816d0386092c6f58f07025a63940798e5f103216e42df8ed71daa639c261822101e603b40068e5f1bd61d141ec94891da201848678d012d4e1c24ab44819825a025c11080f31031639607a80e101e603b472f80cb06f20dfc1b98ec91d9e3b2c14e8a0f048a09047618ebf1d82065cc7298e79d8a00fc17e926707b20b8ac72c90f08e2515ac38c071001a03e41c298d4a7e31bf429b98710a1d4cd6084921c9ce708ec1248ec31ce63b6a36dc29d052a0e3c36d802d00420b848ba808d31ca3b4c28c854f266e1bd4c6181bb27e24cd4a9058e58db6141c38658e18cb25114c1f491386f23b741b68ecb0572244a9bbd3770df65ed29bbc0cb31c23b2c48793771d8963861b698d6a0df0034c6c8ecf31c241bc76458e3853a0e248f1926cb1b30dc41bf98d8b1c30db41bc98d99d963b7409185cd2471635e1c48ec8a4db0b8408d838305ca635c8ba81bb023645d41c1926cb1af3afc08d838300aa3b34c6b926d0236024476b85550e164c82c6bc0551da21bec1708ec302360f6476c853f0332635c04885511da63a5487d9510b1af046c936568f823e498a93ec5b31f8312dc2b34fbf8b6a235c8ce8f9285c33efc769928f001a01ac93e8ed71d9a439c010801f11f63f0417082e52d560e0c989d8d51db90b86170968e9f833b3487380211f7e3b4c93e8ed7219a495cc6181b7251e0e247e082e7298654827dfc1191f7e3b340db92571d8a0bec765849f262610427dfcfbf251e478c8dd4fbfa51e01ac08c8fbf1db608f400685d501f20e44c6b8edc9f7f19fc7df98d8b1bf1544c0790cab1b3637c76e98dd251e637cc6c8edcb1bf4a3c2eb884f2ea963762e498db8f0a3b5ac6cc00d0232635e91c98d58f0e3b2a7dfd28f1f7e046407980f5109e0b94171851b2f5a02440db83f6a597217c4639510a51f3b1c08c92cb1dba1e1c765928f221e02448ba8ec500aa0bc476c87851df663462a88ed6a5973b1c08c98d11d964b2c769928f01221544c69c78b1dad4b2e94782f51db249f476b90cd1da2) (q (ReplayFast.packedGroup 6 0xb8476141858df60a7c76980ed1dae05fc76381851cbe0b847618e730a9e3b4476c86ff0d6a3b744be829f1da603b476b817f1d8e019c1108e951d42496446488e311a6178c2c390d50ca21a8c3418eda9d430a7c76984c302fe3b1c1bd83751d9e3b24120824929c53a560768ed702fe3b1c033822101e63b5475184b70bc6235c46a88d3116e232c46497910ace0dd41b78ec50e6e3b24765829706820c92739c2e11d860a7c76980ed1dae05fc76380f501c214849f680230976131476a85a90116026ca26818f03023afc9c98ecf0482092476086691db619546a541859ce605fc763837b05a60b3c76791d724120612739c17f1d8e3b648ca82f71ce6000c8bd497d8132026c76492db1da9245629292f8853f03b476b85b5053e3afc11f8ec1012e08840bf8ec700ce08e4761810d048a3b3c1bd925911c6091c76d94691db10a7e76c80ed1dae16d40bf8ec7053e3b0c94782370476397c7608ecf0212245214fc0ed1dae14b42da810d0d6a066414f81f3906a236c47285e30cf21922076c17f1d8e03840f98e5f05c23b0c4be8ecb01da0bc47668ec524ba4c5c76c90d91d7e230c87c829e81db07cc72f82e11d863b64076883522a63afc14fc19902fe3b1c74a829f1d41454e4be8ecb03e6397c766924d02fe3b1c0708245262e06bc7678ec522ea0dec147802322a60b5a926c85f01db231c07690d983e6397c0bf8ec70a4615442a98ed31da21c04a88497d83e6397c1708ec302fe3b1c11082f506de042c4be85230aa2154c7698ed10e0212d4bde92c921b1454e37d870121963b4a4bec17f1d8e0bd4076c1f31cbe03840468023003e497486698c31da203b407397d7153a300c29f8ed8903343e40b9424b88fe11620f9c17f1d8e0bdc40c81051d8608e411b823b1d7e3b0476783db232a07cc8a9883321f2001c8aa880304961becc0c4819903205fc76382f7044225f476987010a6e5ef41bd8ecf23ae0a7c904d15d010125f68ca897ca3af08ec1228ec3032e3afa4bec97d1daa026c40c8ed91ce705fc76382f71ce63b6c2a580810ffa2004415946d053e3b3a4bec17f1d8e0bdc40c822123ae148c2a68ed1008225f476e917b06ea0dbc7648ecb0ea2146c9bd517ba32a05fc7638067044245fc04b8ec1047e09048bd497d85ee0df44be51d7898605fc76382f71ce603d40798deb27da1bec8eb8ed10082150c03e87fd22ee46647649209221a51c430481df2437520419552098dae1d4438751d781ea03848c5481982fe3b1c17b80f501c203347398edb0b7a3b5440c85230a863b448c5c5950bed20668c58edd019a39cc76d85c11da620643fe9195010139ce0bf8ec70442091c124823d1d7e39cc767518b819a03640bf8ec70442171476d8247049245ee7e78ecea1b303640bf8ec70e02170416c8edb048e092475f8ea187b63b3a427c32b0b0a104c98648199056218c066817f1d8e08844278ecf10323b6c123823d1d7e39cea898ec2909f08ec12282411d863afca0e81729033033406c817f1d8e088407a867f0b7a3b542618fcf047e3b04a3894e30e6e3b241498ea08db7042c08384999d860b8472f429f8442091412091d71d7d092e03c807f0212150c29b8ed71da2433c76941f3847208dc75f917b1d81061611d824504823b0c9048ebe82ff05fc0c28e5f23c607ca0c2d195030a05fc11c8ec3020a08fc76082451d9e092c07080f300f21ff4402886310fa0a7c1718389051a0a547648ec52a1a0c2c90d8eca853f478c0bf418582fe03cc07680e71bd600fc0208ec51da20a5417183f1030a50520bfc24b1d7e05fc76e84991cbe0a7c8ca86db103112664278ed317721262427c1f302fe3b7412580f5109e436224cc1f307b20b84761817f1dba3afc24c926d1d96042c8c58b45a0963b3a24cc0e10042126214fcebf0496088472f91951032041476c946b21f2200c2a5808082ff3afc12580f3053e0b8c0bf83d91772397c0cb8ec31d9a08dc11e823b1d82507476d8ecf168a5dea5dccebf105f0b84b778ec2853f0384010829f093312648ba429f853e397c75f824d032e3b640dc924c853f0a5414e8ec9053e092c0708ec3046e08ec76084371d9e3b3420a882f1d923b14765835f065e2ee25a2c82d106a469c4638b45051a0a5414e8ec51d920c2c196832f28ee3b2a5a2c2e52eaa1bec76985c1315d2066761823b1d9e08f476d82371d82092c0798b4505c605fc1ec8edd22f617141bf8833103221640838e72968b3b0c11d8ecf046e3b0412580f501e603b4073829f053a3b2421b841515c209a4ac88be90cee2d128ebd41d236512660c781f3049603d424c884f02fe3b7486cd26d31a9126617081bb031e3afc0f983d91d863a5441688331072216431881f307c60f9c1ec82e11d86092c0798243283a126414e948b1f3a05fc36b870c8933090c7608ecf1d9210dc20a928b260a095c34c8be883e70b84761824b01e60b8c1c4829f1d92126412482431d9e3b0410b8437082a07cc5a24499849603cc17180e1004245d407a884f030218c2125c0e101e6126475f90d90496475c17180211e1b3c348ba51d7893257ca86cc4991d7e0384079818f232a397c8ba802123c60b8a24cc49921b2397c8ca824a8933038407982e3004212640c79175232a397a24cc0f305c6008417480e10496023424c870b0aa2) (ReplayFast.packedGroup 6 0x21964328ec8a40737ac9018edb0b7a3b54905d1c10f49480e6f586291da6482c2dd8ed4902b21a46cd81371d8208b42108ec700ce025c09d813901a200cc013802b01da200c92c85b101f2480c76d88150b6a18a47694815806604e409d8869100604dc760822d012e03442108ec700ce366c92c802b004e03b42d880f924063b6c42d8447006237ac76b9251023a3b2c72f82f3102a3b4c2dd8ed524161bec8cc8ec90ea22d12905c7830e9a1e9240acdeb26aa205479d52039bd616dc2e08ed71da6048c9aa8f3b102a3b2a6cdc027005603b407d849901f2173476b4869826e3b042108ec7004e00ac0768edd10d203ec24c80f91dae17242e585c71da63b6c76a86551b353cce39b8b451d91366ea3a9203123521a676e81371d8208b42108ec700ce025c0688869233649648d088e3233a05f49058ed31b3651cc76885232e763cca905c1371d8208b40198027005603b43148edb1db2246ca3486510caa3b5c76a93452b324352434cedd026e3b04116844708423b1c0338097027604e40688127006600c46f587a50dae2d147648293082a21a418887391daa466c92c883d03a2194487987dca33704e409b85c50b863b6c8888ed290d3025c068812710d2469c41e881703a2170c2df86511da6443476a4b4586563e641924421a3c61082420c56b0826466a14fc03128661d34b3340d181a221045a283c9053e37ac1bf83771dba3b243a79568908303441b5842180620b8a14fc0d106d600c417180d1053e3b741bf8b44853f03441b5812700620a7c2e685d70bb2174c76b8ed31db63b5421082eb07b248f44208ebf2ef643ecbc34841806203441b5842105d637ac09b813b07e63b3cbab924c88431dfc14fc0d106d6009c015803101da03e414f832b1d920ddc76782e50572553a14fc02b06d6009c0688033003e00c46f596630c1a0b94147c7070f490346065836b024e00cc00f8027005603b4763837d06f60dbc1ba8edd1d9e3b2c76492411dae0344a3197c11d86397c14784132cc610ac2108ec1053e53ec76287d30f0600fc1778edb0d62210409d86111d7e16140cb8ed524165c8c78048418df603640658deb0f4a4d5476985311cc23d5476a8587153d0a7e76383751d920a3c019802b004e007c1be8edd006237ac3a7956a851f3b1c1b78ecb01da00ac1b580d106f63b3c01380f906ea3b241be8edd006237ac19591190e9e0ebcb33847c81a33b1c1be8edd0ba63b542eb8ed30972176476d802724823b5c1ba8ec906de3b2c1bd8ecf01b2035406980d106d6049c018877b064a0cac1a0841308563b14760828f0caa3c0441d88410fde229401f86871cbe1ac414f524186fa3b7407685cd24814c363a787a4a383174c3a694709fd7063c03185b70cfe12640768ed9288e068c7f58ecd1d863b041f484912382025c01981272886038c08f847d1d96104ca3488ed11c620e492c982d1e020dcc7648ed529c63b72982c23500ea0fa4767528f9cbe151c356878b1d961264947980301023b1417b94851d8d4a3e2db84990ffa201c47588db251e178a7f5c18f1fd54a3e2c390d50ca21a02945c3c72c2a58ba936c5b90b8616fc76b8ed31daa028c486489f9d8608941ec80dd1d9603b40398197024a3b341f38ecf31b2227a926c3771d91241e118880100ca1264b9a8ec90ffa22f40b6800f002e23241bd83711d8e3b2c9268e5f29161bec38589071da5493614e926d07114806118819724124804922c499030a01ea904c23100ca12640018009000a00fc0b88ec5106a4634a4288c70df6241c769870b1dba47762dc837f2341475e1799770a387178c2c3917b21a946562eb80ed070e0034be0517b8ca21a0a8a9c11b23ed43661c391c29d4304140d1807a9d2b23ec7664b5f86f25bda29dc7871db90fb6a00850882ff05fc2618ed509763b4425983ed1dae3a8c2d98ed70a7612641708ec31db21ad42f188d7116e2d7c76290dd27350fb60bf811d301d05fe2ea96f102fe3b1c3858edd0f0a0fb476b4e7381da0dac1b98e9487db003403580ed023a433492e97892472530cc61952082ff39cc0bf8ed70baa0b8476180ed001a09441f6836b06de3a56be08eca87db5bc437d86291d7e089415b8ecf093240e48b28ec907da3b02739c17f1dae0b8476186291d7e0894b7886fb0b723b7412882b712fb1f4c76742b787b653c4c0c425185e20bd476290dd1d9505fe1708ec30baa18a475f82252de21bec03580ed023a05fc76e87d31d9e00341ed80f902ee0e344198ec922aa3b820bfc2e11d863afc11297e3056d03b61288e5f02fe148c0768ed701c23b6452985391da109460bf80ed1dae06162a38ed882ff3b640bf8ec701da3b5c0c285b71db6092476782471d7e0f6c11e8ec30486507424c86b503323a84922418581da3b5c24c822112fa3b0c0c28ecf048a09041248ebf283a3b6c35896ef1db247748d9883511ca19ec324418581da3b5c24c81851ce625f4761817f1d8e019c110837b24b2212c74a8ebf048e3b6c3588ea104a20982750c0e101e611fc24083b91d95094612382511db53a560bf8ec701da3b5c24c837b319539ce0768ed7093205fc763809701a23b0411f82411d7e632c767497d81da3b5c24c817f1d8e08849478239046e08ec72f8ebf1d825074767809706f60f6c8ca9188893304240868498853f))) (q (ReplayFast.packedGroup 6 0x3b1c03d800705b5213e170817f03323b0a3b9ced900ee108487c94470a8e200c420468b893200cc0bc85210df6183403b8ebf01a2049c6f582330b6e461c04b90471d823b1c09e958482f301dc291817921f2200c3b98e5f0d163b1c09d8ecb288e210636d9804903b1534a2392051da10a7e03b80311bd616e42db8edd1db650cc14f83c91d0660fc0a0413b806203b41d8838302751a2e3b98e5f02f243e4401883322aa148c06886530d163b2c06683b08ee7154476b878b1d960ec48ca93028d17148c06882f70bbb177403e465385e6475c2eec00705a905e603b8ebf02f2089476182e11cbe108603b8ebf024e511c0ba417980ee3afc0938178876301dc75f806501a2049c01983b1070e0e0c1c283811dba3b1c7678ec9046202648f391a109323b5c21086ff1dc245542a888331cbe511c9b344218a421bec73a88311dc10ec603b8ebf01a2049c013802b01da03e448697c101f6047c76b8e5f1d86065c1128171231243e400188030a9201ea09dd26d1dba1c2c172407781a2049c0198deb026e04e409d8ec1012e0ec421080771dba0e1c1c9838d07223b2c7678ec91d8e1b6c20a80670bba3b4c3148edb24163b5478085bd22e117761d880771dba0e4476385dd071a3b2414980d1003e038c1c38ecb0ca61c0416b465385e63c3472f45dd876201dc76e83911d8e019c09b8ec107263b3c1c68ec9082a0a4c1c38ecb0db6108407b809701a2049c0198857236e469c41c91a1062207442dd87370bb901de1d887871d960e041c18ec91d8e194c42b80770df6466478c82f71cbd01de329885707621e1c76583831d8e019c09b8ec1070a3b3c1c08ec9082a0a4c09c84370842025c068919b102e1a2c76987031ee63c647668e5f020a01dc76181ad161d1a2e1d887871d9604dc1c281390ed644443ee4653826e3b041d887871d960e1476783811d9210541c18ec70526108407b80d1024e00cc8d388390622074439b87390bbb19442c28ed48ad7152c76c4421876203dc07181371d820344013802b019208bc111822d1db63b0c76792ff05c2518c1c78edd1cbe3b2c76382f30c523b4c4a59532876300ac01380ed076203e42108ec3287e15ac76e968f2b8d10862b58edd233604dc76082230d16194c76a856b1dba1774015802701da0ec407c80fb08423b1c033809701a2049c019803124b2207441e88f120721dcc7648737109d1a2e2b58edd08421bfc76346538ad63b742ee802b004e03b41d880f901f6108476381371d8203442df868b1da61c0c4208ec30446194a420c0fb05c250fc91e95331cbd1a2e2b58edd0b7e00ac01380ed076203e407d84211d8e019c09b8ec1012e04e406891111db608bc34546539ec65ef22b5c02b004e03b41d880f901f6194c76784211d8e019c09b8ec1012e04ec09c80d1006637ac3e987a51db608bc2b58ed50b7a1a2e32a925911c61a2a2eec02b076210843a78ec68ad71d34926456987d23b321d8c6531d9e1084763813702720394420856b0ad20bd47658ecd2632123c88283b08ad3108476388410ad63b243298ecf026e3b0409d85dd1da617542e785d71db619a476a8edd045e195439c8569184d17764328ed708423b1c420856b1d9216c403381371d82025c06885dd1dba17642e98edb1daa08bc91e92488bbb0a4c2d881371d8203447b9870310be40e4463822f0bba3b6c25c85d11da92196420856b1d9216c407286531d9e108476381371d82034401585c9250a172c7698edd1db61c0c11790389083194c76784211d8e04dc09d84991b363b5c2e585c70cd2210476084991dae171c76a85cb1db619542e48edd0e263b1c24c8ed70b923b4c3818c2490830bd47658815a6963b322b5c6531d9e15ac76683e900e915ae2d880e50ca63b3c2108ec700ce04dc760809701a2496440e91a1103e20f48aa919d11a2205476e856b0b9e171c7698ed70e06177400c8f7305ea3b2c91783b88bbb16c491e850a8ad704dc760809701a216c42108ec700ce496441e881f11a2205476e91a1233a194c767812700623b542b4832b08263c0476d85d51da61c0c25c8f630a1515a676a8edd0b62025c0688067103e23448d08801233a1cdc9e385690caa3b6c2ea85cb1da63b5c38184b90a1617742b345698b6200cc00f856b0ad212e425b85871da63b442ea85c90a023b6c76b85230a9e397c7f582f7010120562d881270062175c2ec85d31da63b6c76a86551e0212e4420465388423b1c03381371d82025c09c80d1024e00c4223822d10d2366c40a883d0ca616c42eb85d90ba6207c7698edb1daa234432a8f0109721054799856a8ca7205441e88691b3604dc760844708423b1c09d8139005600c46f586530df64d54769874f261a08b4068812700660a4c20a9039233207442dd88570ca23b548d385850e6e0c423a7c0ed05ea0bdc76597c11cbd194e40a883d10d2366c09b8ec1045a111c2108ec7027604e409380330062480c98b86531daa49045a290f31d921944c664653806621a46cd81371d8208b42108ec7027204ec9018815107a111c09380310e9e2d1476484150ca607423a7c0671bd61cdc3d2874f10c94c5e4348d9b026e3b042108ec7006604e409d9203102a20f42238127006237ac76d93171daa3c0420a930d9d924c345a253179d824904926c6630b09490603387370ea2) (q (ReplayFast.packedGroup 6 0x66429683ed002639a21f6c1990a5a0fb277fc5d3070e5f021f6c22507d923c62da8525255917767698ec706de01a424c85b10f123b742e985d91daa3b6c04d84b9247a45cc00380ed045208cc7618ebf05c2397cbc388c5118e455440380810bba063c47847f3846608d43f94a7394e6175c9904a73963a03b4539484181da17544208383163a29ca420ced90a8e37ac76586291e0e3afca2388410ffa20ac17382e507b20e3c0bb82311d9d39ae0768b1d2471366e2098fa2984f065caf94b1d963a54925dcd3631db52c7608f8ec302463b5c417cecd07b20fac1f38ebf24023b3a175c0e328fa3b14402887d0ffa218c0038b1d1d9e20bc75f83eb11f60bac1138ec2905f1ff44318b1d1d9e038ca3e8ec5100a21f44158231292e0bae07d80e3105e0bac85198c71d9250fca868ec2963b038ca3e8ec501f603b41f382eb21460a3494a8ec8924700fc07d8ea100fa3b0c17c811f1d95246e179836f0db6001c0768801236e0204329818f288e23c61ec818c91a33afc1188fce913f1b4437b424b84963b3a432c1051d86594c00686db1d96126476b80ed00e60adc4868ed30a6e03ec03690d91dba1bf492881051d865a3c43295db0c5642bc3cf870d163921a6a238ebf001a1b6c76584991dae03b403982b7121a3b4c29b80cd0192032c4348edb24a2172c0378ec70e9e1c04c5898670a1521a6a238ebf001a1b6c76584991dae03b403982b7121a3b4c29b80cd019221a4427850f00de1c0476348698a6e230c46390f9100e05dca5b83d9000a467a432c6db1d960414a0c8ec2856f397c36d8ecb070e0e0c1c08edd1d8e3b2437f82f72332217c46382b71da614dca3942b79cbe1b6c76583831d8e0bdc1c38edd0dfe0e04764919910b6238c45083851d9e041476182b72ca6205600380ed031a18a41ec8edb1dfe246c25784130ca2205215bcebf288e1b6c76583831d8e0e1476782f7070e3b7437f80c9056d213e07680fb09323b5c00686db1d96436476e890d01f23b4c2e3877309723b52417c0632146536c7648ec501320ddc01f917e81a30e0c068481d917a5e1a40ad1491d811dce29b940a8d1708a4a374511801a03b448698d488431abc2408260876303b400680710b8a3b740bf8ecb0b7a3b54066854d1da20104291807d1006212c3fe80d71db25d14acc8ec32b6e068c35787370ea20984764847f09024af4767429f82f23b6c7618e5f032e05b476c81b90d5e2bb20bfc12321b105e67618e5f032e05fc14f8ecb02f2033406c806f1d8e3b3407780df1bd60f6c8958ec5076a0d54801417f801a03b40bf838724a10a7e037829f1d8d05fe7618e5f1d9605fc2d880ed01f20a7c76387d3113e397c0bf819712450a7ea4a897c82ff0e441c98ec7292a3b3a0bcc8151d9d05be3a8981282771c0c17a8077a7525eec288400780ee001cbd140d1a0960b8a013c5c91dad001e0bf8e5f02761bec00383d900ee3afc068802700560ec476383db1d9e3b340bc80c904660894115816f1db63b0c76085d509225024a318ec91d960a4c17982d722ee1ff414f417987623b1c0bf8e5f05ee00cc0158027003e01dc75f800707b63b3c068813b0df605e40bf8e5f0d160f640768ecd08423b2c247847d2cc6243476b849920723b24a049566884301dc75f80071d9a0f6c767817f1cbe04ec37d80d1024e1b6c179842109223b0c0cb929d2e9d108609d853b0e0a03440bc86fb02fe397c03b8ebf000e0f6c767868b07b200cc00f8027005600c40768deb08411a2e1c2838b1d963b2436d82f320710ec609d800707b200c438591d1262505fe09d851b076201dc0bf860d0c5905e634581791d9d1a2e09d800707b201dc75f803107b63b1c385838929520b8a0bcc1791cbe16c409d8027005603b47bd80f928560e4ca5443b180ee2ee20bcc0770762511c0bc4421aad611f21d8c5b1000e0f64015803101da0ec407182ff05ee3b2c91c8ec687630b8c735417982f2033414fc56b010105e606b80771d7e049c91b413b80ee3afc09380330276148414f8ed70aa2397ca23817901ae03348d9915d103905e6019813b0a420a7c76b85511cbe1534768804100ee511c2918ebf024e009c01580ed07623b6c11991b302f243e407d8107100603e4765807f070639aa1d8c29f1dae04ec00380771d7e009c01580ed07623b2c98081231d9e48e41ed8ec6876300cc09d8521053e3b5c2a88e5f00ee3afc013802b01da1b6c0bc822504623b0c767943f25fe61c476e429f827601dc75f802700560ec476d829f044a08c47618ecf28c657ac765429f806604ec03b84211cbe511c24c85210a463afc0688127236605e4a1690f91daa200c14f8e6b010110863c28edd232a4e6a1d8c60d00ee19fc3164179806604ec290852300ee3afc068812702f246cc8b190f900065db20bcc077288d04ee03b8ebf01a2049c2d885d50b9e172476d8ed51dae08cc04d849922c63afc41794471cbd001e03b8ebf01a2049c00385b10baa173c2e48edb1daa3b5c119809b0932461a003c01f02f2001c76b813b2b3e397a09dc13b1d961b6c03b8ed9288e108487c88030a96601209dc0071dae00cc0bc8521004e00ac07683b10246243486c923f2951001e01981790a421bec03b8ebf01a212643458edb1db2213c72f87730842511c2a38ecb106643e409d91551006) (ReplayFast.packedGroup 6 0x9c24c8ec706de1b6c09d451f804e1264763836f0db6147c76e813b8b8604ea28fc02709323b1c1b780671cbe0bcc36d87010a6e249476a92db1d9246648bb87fd288e0202149c507004e1264763836f00ce397c17986db01da40642ee85310b6a3b741498ec901420e3407c806d1d7e15ac494851e8ad708c43898ece8527126476380671cbe009c17990191dba141c2ee82931d9e0e4c2b587131d7e4cdc04f8ec1045e1b62389c2330db31f4c76d456b89323b1c04c85b500ce397c298802706de0bcc36d851f80c64b3a149c4991d8e0a4c04c85b500ce397c298802706de0bcc36d8063259e16d40338e5f0a62009c24c8ec706de0bcc28f82d510be45dc3fe91d700124d3228fc2311d7e009c36d83d91eed126624c8391098f3b743c38026893301bc07684af1dae464476a84c709323b4a263c4af1dae01bc07685c9098d12662578ed700de03b424c8edb0b96131e00680f8893312bc76b806f004e1b6c0338e5f01da003407c85cd1dba1bf41b9892509323b32257c027072e4e6a013c0271d95126698282331d7d0d8e1c4890f06cd0b864178ec285b714c49bf42b7b1823b0a128c03f01df61ec03e402780ce397c00680ef0df6094415b8ec71cd6521440a8ec5007e009c76986fd0a6e3b7403e85d30ffa207476a40278706019c72f8a73004d0ade077800d01da1bfc3808edd1da6092e1c3836281df3b3412582b701de47da15bc0671cbe01bc76382f700da21a4767837b11a1092e00680671cbe001c0768deb05b6092c17b82fd1d8e3b1476692390706243c14a83eb22fa16c41f18869282a3b4415b8ed322b6309c86d8ec2856f17543ee424b85b63b7400680671cbe03b4263824b1d8e1c4c170923f01f23b2415b838523323b3c42d91771142238c3fe84af00ce15ac72f424b898e0b6c76e800d00ce397c00380ed247216c428f8ed32daa14dc24c8ed70b8e172c8378ed51db612e43b988c7100e092c4878ec5007e1b6403f8869031e0632125c0671cbe12e43b988c31142026c29b838307b21fcc3f8810510d23b0c1f9824b23b512660338e5f0a6e00340038deb09321b647628295282a3b444788041118e201c9bf44c7801a019c72f80ed098e3b1c7358383290a3b1440a86d91da624345398ed6902b019c72f8007020a21a474a8ec28db3019c72f8537007e16c49c844c785b63b7400680671cbe03b41be82e1247e03e476482b7070a4664767885b22ee228447187fd098e3b4c2e18348898f019c72f98cf00ce397c257c081031e2054a2342e186fa00340338e5f01da03dc2d882e106923b4c48698da869314dc3f542e180ce397c00380ed10d2213c43288c5031e4554978818c85b700340338e5f01da05fc1c38ed701f212642d885d70ba617647698ed51db6488404d88c5233a45543bf82511cc200fc76294851d8e51b48cc8ecf1d921deca2b83490856109ca7d425180ce397c17b82fd1d8e5214762406785b61bec7bd806705c23b2a033cf7b05b61bec1288ed300ce3b74006806b01da1e2c76b85cd219a03e47688391071a14a425a8ec71d920bd4964919885b73dec1288ed305b63b1c38080671dba003403580ed05c23b2c3c582f51dae173486680f91da20e342948ec925964662170c2511da6019c76e800d05c23b0c03580ed02fe0e1c77f83b91dae03e476a847f093216d429785d909723b6c28582290d62230c8ce884b11ae09842f1818f289a0c9e02a917485b7094476980671dba003403580ed07225aac7bd80f90b9a3b5c74c878b064d09460338edd232a3b2c128811d31a50b6602991ee84a3019c76e91951d96175c00682e11d8601ac07680f906d60e441c683931d8e3b2476782f50526094437d82d7236e21e4a868ec50f16634492e425180ce3b748ca8ecb04a2634a033c0670df61bf476998db04a30474c6f406780ce1e1476b90cd1db2094476382d91d8a0bc477d42d98f0a3b5c0338ed30b8643347688529096a142c462915504a23b1c1be82d9023a1e1c76582db1d92466478c8ecd1d7e0f6c767838522a50b6608e82d91dc20bd41788ec91d963b1416dc38131cd094616d841b00ce3b4c2e187851dae43347688529096a142c463811d00d20b84761948b1d920de42578fed103e1b6c7658383290a0b94128971f076912bea458ec92a4a5474765835f1d8a0bec1978bc285b7019c3b5800d00d6001c38982db00a60a5401b86d90e190b6e3b580670e261e1476b90cd29860944c7198d484a31e1476b90cd31863b140338ed30b863b4429484b50a1622fc8d3811d001a03b47649521052248e41c185c71daa0ed41968b5e80cf6374006806b000e12bc0338ecb05ea0bec7638ec500a60a5401b84bb098e5f2a033c4af001a39cc1708ec300d603b408d923f2f8248e476483851d8e02641498f191d9e019c1288ebf044e15441ed8ed705b612648db91dc895f003407684af1d8e1e1c765811b247112bec6a84af1db60b8476182290b8a0034739806b01da046c91f8ec9233240e442d849911c63b5c2a892290bf512be1708ec301da12bc1138eeb1d9d12bec6a800d1ce601ac076811b247e5f04764838523323b3c42d88a111c612bc1ed8ecd1d7e06bc40a44afa332216c45088571196046c00380ed095e116c76084132292194432e8ed50b7e40fc48f43ed9b36078a009c5b5044a)))) (q (q (ReplayFast.packedGroup 6 0x8c401380fb01be019c72f800707b201dc76382cd0132026c0078ec91daa0a741698ed12f423b140d68ed7287e048c7618ecb032e0b5a0d6c00701323b2414e809b1daa009c06f97a11d8a003c00183d900ea3afc0d68ecb00fa1ff44158e7480fb019c72f82f9004e03ec2a4807c85af05c48ae97e085a70b34007800307b201d475f8231004e03ec0338e5f05a63b2c091811f1dae3b0c29e8197290e01ea169c2cd012e3b0400783d900ea3afc118802700ce397c00380ed0f1650fc7618197090205c48ef883303da21641f642cd87b201d475f8231004e03ec0338e5f00c623248d087fd108a463416981ad059a3b2c9c48ed085a701d475f8231004e03ec0338e5f00c6001c0768ed7287e048c7618ecb241a12049c28ec12f3a3bb2166c0751d7e08c40338e5f004e03ec06f80dd000e37ac0d68ecb1d9a0f8c1498ec5007e0be42a4921c85270a54a0a41ad804e019c72f811f05c101de03a8ebf1d9e08c401380fb00ce397c03b813b85ee500a03bc0671cbe511c03ac02700ce397c03b811f1d8601d40d18ed880eb06b4763807505ae04ec0138077023e3b0c07d80671cbe018c16682ef1d8a3b341f48ecf044e0dec46480991d92515c169847f05250b5e01398c900ed0b4e0d68ec700ce397c16682ef1d8a01dc167c34107650b360d68ec700ea0f6409d889d004e01dc08f8ec3059a104c2b48ecf044e0dec22d42cd835a3b1c09d917700ea0f649218ec911d6009c03b811f1d86048c76b80fb00ce397ca2b8ec5225653bcc6480d506fa3b3c76e87d31db60ae63588688852706b4763807507b204ec44e802700ee047c761841308ba3b3c1138454835b478c03ac075035a3b1a03ac02700ee047c76180751da618a476d822902463b5c2db8ed90d6a019c72f85472a0604ec07d806305260b3428d8c01199a296415c42cd985a33c420d82b9859a2322149c02700ee047c76181231dae01d47698ed90d6a18a4a818edb027603ec0338e5f00c61bec9478ed50d160b3c1698bdc80eb04ec45e802700ee047c76181231dae03ec0338e5f000e14c42da94732f0e143c76e8ed50df64b6c7648375118208a403a8bb8835b04ec45e802700ee048c76b80e300ce397c6f58b1d0df620fc3138ed33192487a09dced9004e019c72f807702763b1c3fe811f1d86048c76b80fb01be03740038deb0a8e068c49197511d8a3b44487829507e2505209dc7fd00ce397c17b802700ee047c76181231dae03ec0338e5f1db2151c0d1808080ef009c0338e5f1d963b6498e8ecb31a623ac03b8ed30c523b6c76c8ecb02763b1c1b780671cbe0bcc01380fb01c6018c0908ec304521abc3458ed50d121a142e283b10ca23b749f68775221901de765813b1d8e0dbc0338e5f05e601dc3fe88bd22ee3d8c38082d70032143203bc0671cbe3b2c09d8ec705e6009c07d800701da01dc0c6818f1e8e020203bc0671cbe3b2c09d8ec705e6009c07d80df01ba001c6f583d900ee3b6c3128ed90a6a248c03e80811d8a010414990f5282a3b4203bc36f00ce397c17980270b8201dc1148ec3287e48f416d865300124d3442f4077804e03ec03b413b800e03b409d91e3031904ee01380e31bd6060c09d8ed30c4e20fa09dc183031e3b2c01380fb01c6019c72f813b0ffa5f848b6413b8306063c765802701f6038c0338e5f000e22f476688fb1e6e1d1409297871d8a3b5417c97e105d61bec28795110b863b4476e901305721d447644027804e12bc76b4071808214f49bf4027835a04ec7698071004e1264763836f00ce397c17986db00c603b42e484c7001a03e41c68ec901320d248d0903910021bec9c490cf1da10d26263813b1da601c42e480ed001a03e41c983488843089476143499d9e08c411a8ff88527001c076818f031a0f9476641ad82763b4c038802709323b1c1b780671cbe0bcc36d80ed0b6206b446894471d9e50ac76482931dae0d242108edd219e3b4402080790ffa45dc37f919885270a4c76d802709323b1c1b786db00ce397c17981ad11a23b3c09d8ed300e216e42d98edd1daa028c97f442181da04ec769807106923b742df8ed5232216c401384991d8e0dbc36d80671cbe0bcc0d688d11d9e50aca54434985263b6c01384991d8e0dbc36d80671cbe0bcc0d688d11d9e04ec7698071001a4bfa149c02709323b1c1b786db00ce397c17981ad11a23b3c09d8ed300e203b42db85c50b7a3b5c76e8ed5072646420d6c13b1da601c40338e5f004e126476382f3000e03b46f581ad031a0f6431386291db23b6c2db85c50b7a3b5c76e8ed5001a130c8c8854b071a3b2492191770ffa475c9c480391da25a9ca7490ce835b035c09d8ed300ce397c01384991d8e1b6c0c786291db23b6c2db85c51dae3b74006854b250a246c76788491d9a06b42108ec282770a4c06b813a852712647638701004e0dbc0338e5f05e61b6c4a587ea827704ec03683490b760a4c76a4349804e1264763836f00ce397c17986db00ef1c0403b429385263b5c0338e5f01da46444a5802709323b1c1b780671cbe0bcc36d95331dba0e343808ec92332217c8bb88c70ffa143400491d68277141c01384991d8e0dbc0338e5f05e61b6c75f851f0df604ec76e800d0a6e0d242e08edb0ad63b3c97f8a8b293115ae17983db3032216c8bb90f90ffa39d400291d68277) (q (ReplayFast.packedGroup 6 0xf4215bc7670ded0a7e3b59772853b04b48fe41b98ec60c6c3ad41858aea4c7a0bcc0c101c6045c2fe83248277629c33d86771b4903b63b08769005102ee05d84f90b59037e3b4964481b31db4366840481a316dc11a88c8819f0e4ca30407d8b3658e203bc1312f2901d622084ac80cf043499c4039896e50c2013d4f51ad5004602d8d00801f1d849c34007800e0f640678ec700ea3afc00780270022243c762891331ad004600383d9019e3b1c03a8ebf00ce397c03b8ec3032e003c06c802701f63b2c092837306da004476e8ec91da6428c9bb86fb1daa456c7d99016800f033c76380751d7e019c72f80771d86065c007802701f6001c01c8ecb06da0dc40088ec91d9e3b4c14e8537300a037c3fe92991d8100e60678ec7001e01d475f802701da3b3c01c8ec912263b1414a80d0807303b476780cf1d8e01f403a8ebf00ce397c03b8ec3032e009c07d8007053a037c7609267007200fc7628341057d03b601381231dae033c763807d00ea3afc0338e5f00ee3b0c0cb800f01b2035407d837f24123b7403c87fd120e4f7a06fd4650c82501a067cecd00ea3afc0338e5f00ee3b0c0cb802701f6033c762803f001e0dec767836f1d96123c1ba8ec900fa001c1d9834301be0f649338ec1043e519206fc1b9080d033e007837b1d9e0dbc765848f06ea0b3c764407d801e019c72f807d1d8e0dbc1bd837505de3b2c7678ec91d8a3b3424782ce80fb01dc761800f01b2009c06e80671cbe03b40678ecf06e263647658ed7105e01f203bc00f004e047c76583711d9e0db476483731dba0dbc76380d900ce397c03b98bd0ff901de013811f1d960044769800f06e23b3c1b78ec7294a553a008c00f06e23b3c1b68ec906e63b741b78ec7209642c2007c075004e03ec0338e5f001e01dc008943f0b6e16e415b8edb1dba3b1c468897c80ef0b3476580671cbe0bcc03b8ec68023003c03382cd004e049406f8ed51d8605e476980751d7e038c72f81851d8e00443fe882b22ee04ec2f88511053e3b7209dd3ed0df660240b940df80ea3afc03385bf0b7a04ea008cec3030a3b1c03a8ebf00ce397c0cb82cd004e04947658011001e05e476980fb00f2037c0028ed1219e1bec40c97fe830b004401380e322da01d475f80671cbe065c1668ecb0022009c07d80e301da5f843fe880510c621f41698ec92a1a061476742d3859a3b2c008800f02f23b4c858853a80ef0b34765800f00ce397c03b8f68859b004400780751d7e009c07180671cbe03b4091811f24da3b5c7618edd0b6e0adc0cb8edb1d8e1f4c76783db1db206e499686b51611004600780d700ea3afc01380fb01ca038c06e80671cbe0f640088ec7059a047c76181970e9e2172166c00f07b2004476380d700ea3afc01380fb00ce397c76582f3288e2172008c3d901ae01d475f802701f6019c72f80111d8a0adc76b943f02463b0c76581971f425f8215bc1791da6019c72f85b70b723b6c76e870b1081004601380e302f23b4c14a82e500223b2c385853a82f301d475f802700ce16d42e185c11dae50fc09dcedd02f23b6a03bc295004e038c0338e5f05ca004417f8eca8023009c07180ed024649b476b8edd0b6a1c2c769400f802201dc763800f019f412c0338e5f229a5222007c0771d8e004403a8ebf00ce397c007818f032e3b3476183e72555003e03a8ebf019e108406780751d7e08cc76d801100ee3b1c007813b1d963be4013418585224a52067c01100ee3b1c00780751d7e009c07d80671cbe018c8bf8005007e462476283d9056d003e03a8ebf004e03ec07180671cbe001c0768deb0132025c0678003001e3b247608079053a10aca3287fd280e5544415876302e21904bbe92e080ef01d40338e5f288e004403a8ebf004e03ec0338e5f059a11fc03b880305a6212c76182251dda19dc130407780ee009c07d80671cbe01e40c2800305a90b4e2488ecc859b0b34765807700220b4c16a802700ea3afc1128ec3287e08cc76d95eb0021061601380751d7e0894761943f01f6019c72f818501010b561668ecb00ea3afc03394351cbd0b4e03a8ebf004e03ec0338e5f0132025c0678ec91d82530442e42cd80ee004403a8ebf004e03ec0338e5f023e3b0c112885d1d9a0f64247813b0132025c817413b80ea3afc013811f1d86089407d80671cbe018ca0f4077804e039407180dd0e9d004603a8ebf004e03ec0338e5f1d9e08c40088ecb023e3b0c0cb807702763b1a03bc0111d9601dc767807d80ce397c4878ec5007e009c03a8ebf023e3b0c0cb81231dae08c407d806307123b24b9a88012489004603b80671cbe004417c82f3059a3b1414a8ec68023009c07d80671cbe018c03a8ebf1d9e08c400891a1236e463403e8ec707b60b4c00a8e7480fb01dc0338e5f00fa00fc76282b7852a009c0d6c0e305c501f603b80751d7e3b3c11880671cbe018c01380fb002223243fe80e3000e03b48bf98c11d8650fc3a2807d1d89037e0338e5f00820ada008c0771d9e01d475f802701c6037c00380990136000c0088ec91daa06b476282972f423b4416682b70ffa45dc16987451d8d0b4e1ed82d4859b009c07180671cbe0bcc1718ec6856f009c07d80671cbe001c076807100f250fc15b41ad80ee01d475f8ecf00ce397c17c81ad1d8e0f6c4c541adb1da01de03a8ebf1d9e) (ReplayFast.packedGroup 6 0xdde1bd837720294566304915593564dc431651538c121a84a8487d90f4a0904533514d9cde1a34ad4512b8c121a84c4b950913e64dc43198a250eea56da891c79d0f46486a418c419082e4a8c418919882bb05540ae8036a22359bc8914eed84463bb2687c6d71a1d3a560908e94996b62ac65a4c93972e324a2b5c3c90ad5252e111894a835304bc0d4485f8082217a265c4cb2381004e0868012a1ef15c4c5450f382025f9a870c0993059436e0839804a1b308f499850b1822e5dfa7bbc0311eed428e2209562839708b40e5506f8b764e02825c58924f93b4e2a48ed29cd7048c73550478fd2575281fc7e930ed231603588c4922b16d448a445b8d56116a77fc0a31dfd40e60919314a03b1b5c80e429b85365eca817c0fd2fb140660d39192a02f00ecc0b500383565f227ffc5c727e53fe60ca978e9fdb07bcbc2491b8fc2246a3f5c20f0fd51fc610187f09fd71d7c98d4ee7812a3b9a7f1c601303907ae11f81ea9f9f045cc3245258a4a53427d1c12925193e8621e97169ef718249ba4f77803e43da103c7c3040d3dce08393969ed3068c8dc4f638872596a7a3c6d32c953cde1e3962e9bdb1fa46f64f338976131430f4f19a65e52e2786c7550eb6175ca944f07887259c2781c11327393c062a692d29df73c44a4e94a09df3044ca6448a780ba229a776c0ff31753bae0b0816500be4ee2770c2e705ca0f641b591889dbb1b1c3e085a69db70cc4bfb406d80da028414b812f00ba00dc1c591192762109c1704ed980b612f42cd85009daf171c8c54ed580da027c11f90ae9da700fc17e937e892b0904a15448b89161252768c65d21e53b161c6875127613a7634388eb108914a62948e9c9d871d942f584ef0b4d32ee1c782e8996b1bd4378835d27cd32be350950b2b6e27ca64fc20b27b1324e649802896b31a84a848a3716b22892649c7691e05323613984b089531f8c2544bd3992632ec6578ec317a63b1464f4bd3991a324c9a184f7196a1cb45e94c93992632ec33a8cae9d9f0b94a4286d50de53b36439833e9d97070c3334ec982ba3b1e279861e9d8b32ec3398cae9d874bf4b5c42f38fd211049ff82f29d83590c1e284732af53afe3b4984299771f8465d4e978a364fa265dce970f6e32ea74cc769125d3a5e3988bd29d2b17340674e85a65a033c9294e758ba6494a64bd3d90c02325a739d0350bee1afa738c7650ae213a42d64e6b8b9a17ea72fc3f5031937fe0db80909bd715d43e0875b0eb21e7c3e686609b4b03e4352877b0cca19849a8879f1256563c3ee94090eb9366e352877b2b1935ae9ba857901f2358635196ea9a1f1dd49c3875d0ec642d2674c603127e1eac9ec868d1cde4d94c0e81312882404c31686c122c24dc431583c529d24fb264bd68b0d85317e08f828898b318bc0978d8e87ef0fdc1fc838f2ff9065e7ea8f7d032e3a4a613d015082a407a254c4a90fb12f0e30093d90c36017c28084c1097618ac317824726d2551a5dcd1432d552e5e3b08f0296b719dc5ad4b6588c612a44954b2d8cea316258ec6ab18bd227e3af889e96131a8430493be960b1dac9854ad9808e135cbe680ac956706143cf93d294b7133c0a18a5a952f19742d54a739a1e19cc68b4a598b6a5122521c22504b926c60cf92d892fb067c961494b833a5e4a494c6030aea60f430f4925823e5e62491c7a92ab65c220bcc6d1030a1d9444f89f1052e01641a58178923f1fa43f2840a92371a6c489c77f0fa9243e2779824920f18b4315818928a512a63f184ab09525d043eb41e983c607a41218660807316fc01c48fb81c65772471cad911c6051c0a58b0491c72cb40a28c9c91a31fa453542d986820b62462c119141d033632488dd11c222f4424850901ae033412e48c18b821abc284987f0c91228695787d890f322fc3ff8509019a01ea0d4c1a923f240cc0c6487785f247aa434c2fd0dca01fc95084da90cb171c2be485f8a825e0c8da8ea090bb067c96c91592585216e095882290af16f4a1c484f85b616d493948418436015c10c482f80ba016410e481f84760a1c071847c903b03740738286903304d4aca48158e7a290c20b47f3826207923f8c131046e07923f5c1130e9f015c061474581ee0e1c1c094448e6b1d6c1b385d31e69009ea8080268e271a4cb7546db8ec24e5236cc03506460ca41c68b428d9b1b7c0c24689885653ca342c053011d194e51786f48bbb1d8c18d843b06cd16c65598e9705fa3ffa2b5d5c91502117409b948b07f915a627c861e8a771b3c39a451f88b61cc4610445b88b6494a288c4430431131ea47842e895f4cb423d86970fc237fa22dc7ad0f5e1cbc398845b18421c8c263872f0f5e12bc34e950708f60914665851b0c61131e7f18a96895f1dfc3c087310e5e003434b84af215e2ffa257c7e1150a1f844ba8dff1aa2126633d8b8688b700346748db51ac21a5c3f0932d072611ec6ff44558066008c0b0442188422e5c0a28c968843051c0a48b64880f31d42ef8c5c80df028c03783912b9510162e385990b010fb64d896d087b7028c2e8945c87631f043e484a886fb17ac2d74375887212aa1b7c237305d0d26121914886870f14b8c42f7a88a1612179c7e908824f12177c37310ed0bae220843903c50b8636e96a485af1da42fb42d582464382169ce711d090b3e19b82cda4ee))) (q (ReplayFast.packedGroup 6 0x187a26dd6a52e5905ee14982950e0e136c920829500a601aca8e82e502f60b140748a2f2f95136e3838293052a4914a8e96f309b606d494c44db8e0e4914a8e920f052a5aacb7994d50526014c1628feb2532495c1ff97cb0f3e187c6998bf709b63cac79784811e51136e1499245052a5354383951d241e014c16296f325320ffcbe5879f0c3e5aac92b8d330dc61e1c2918f851efe185c0258d471f0248f425a88bf10a2136a6a3c5510f0a3e0a5fbcbf71a8a1cc45fa4bf797ee1cc43b68d4697ef1db45fb4d339f223e3c7bc8f8d1f0e3cc424086171a66477c69b5299ae4a5f2a94ac58703da4df2947ca8b2f954a3630b88c0a4e3057430f526d8c2e012c26d526783da550292fc7e12e9549263089248a49b206c3059582a493183c01b524585260a54920c053058a1b3cbe5470780a645d4071947d05260a5492087072f954906920805322ea038c922947ca483014c8ba80e328fa0a4c14a87092f9548f67c38f810a523dfa1bec76906f90b8e27882c485270b8c029917501c651f414a924100a60b8c0358295001a5f1c91e8e9b2cce0a4a920c6cf058948f61e4924085c700340298e9b052a01ac171951d241e4924c0342e380a60a54035800d05c6153c922923d13921c1c74d9666a48b0a54a7f82c485c7153c171829500d64932826c09901364132171c00d0a9e0a54029806b24ce0b8ca8e8391248a497a933c2c502f62722930cbc5074e2fe2926d0ab0c5d49263769672a48b1bb43865243897a13bcbb9857ea4832724162523d80a6497a91cd33b01ee46e291bc6c7047a1afa583c7e1160d48be0dc85d3158148a602c82c4a44319d4b01412584f6049290fcfed2e46478a906c7630dbe0c643ab520983364aea263c4c7086d48162e99764a3f30284a9551bf812e49c2533c5b3021a1a2c94f4429848210a4533517d81c203d42fd50ed8dba1b7c0ae4da5a2fa43b20d6c1ad01192efe633867b16c123165df8673177507760ee86a313551fd633e867917091a7e0a982168cd30154282438f838639bc1c7448dab8619ec33c8b94871f070c3fa848d023208ec143849707160e4cbb9838f237e23143a390e50e1e601a246c119047601ac8fc828709261234334869f01f2281423498c48d3f01ac07585791b4919a603592050c1215e434f8668a3f3046411d806b23f2387407c520588be03e4a2787a32e6547e62bc91f88e8f1e7c3a38666918b0e4c1c593b72ef91fd608c806b0386231455992052412028c06786a10cc61e7c3fa49919322001a3fac7f50ead482e63c871718ed482633286670f3e1f4c3ae520581d615e4332866725fe1e7c3ae48c5823201ac05088c50af2199433392ff0f3e1b6c3aa87f58f921d8c3fa922b222947e63478664a3cf43ec95151e3807a04140ce8078a3af02641b691a0a373048c2fd51878fc6118c03a5131817e1da4ad74b798ba63c925b9c6912a0d12160e18484854f0c6436f82a68f63112489887b08e9b147c8dc874d08862dccb1448918486079a20cc449112210625b9c7c30f6d147e397874d0886147c8f1867716e64bf43358675171d2dce3358b86952b060c0dd918700621834099881b2de9147e8dc874d088610fc5bc920523722abc8fc8b730782475c3a692092416071c6ae8a950a3e263441891e6a41748148dc874d0886482a904d20523721d3422192090ce2482e5c489ad2bd948268fc91d716e6472c43f91ab083248148dc8aaf0e9a357454a91e799ca479cb4a5205a3721d3422192051b672ea43388db2a40b46e43a684430e5657b49028b890ce23572902d2fd2d91480e30093d93056057425d861aa4031dd49c351fd823249728fcc4430e9a46e4b0e51f7ad4e00dc36f9546a3d70074bfc51e78f8e1f24b8f89ed0d9e59ca8f1c74d2372110caf64ff582063fd2242d76309092dce3a6843b088646e45b951df8e422fb28ebc14323721d3422193d92bd9473e20481ba947b174c2be483188920f0c51e83d310fe44f444491ab11525a348e7848503321c6c41851b9a37210ec21f87c30d2e1f64aa2823b1141474634c9874a383433493051b98d2e46e28bcd1790de146e68dc81830f861afc81a86c3288218c42e4800d1d0946e6221843f0f864fe434b86c31d2a062c11d97ad1cf146de597919f8cf62b6a8cdc66d174d466659891958ce22b6a8c9c1651fc605828c5c72329f14626019802302d1461e0c181bb24c201440b4517dade22a2a8bcca2f057a1be28bbd71f2d353ae675c8848a2b74354b74862e964f03a4b538b26a29b1a5c9574f15812e19542de80da9d7346349514b27a2f23ae257fc0fd1e2910862108b2702962bfa7fac58b0b66469274ad03505021b0a594c23b20652c1e3ec934f1d2a55124d1c4471651051e58389a3028e05146504b07965e2b6c0a58b069fc345349ec4c998c1218b220cc44908311d36221843b087e1f0c35095090fb21d348ad4b678cf619cc5b34b6396c619dc64c4fa79eea3f743c38ff49eeb1e2c3c28fe096f719ec5aa4b7796ee19ec3398b7a9cef1e841e4969a92173ebc7ca8fa71eea242c73b5173ad560ff28aecb530cf630628a9cba90cf6367a3a6c6090f8e1f0c35098972a121f648a984790cc2174c9b8874d22ba18ca8b8c17d151545b63469158a2ab18243509154a2bb1c143c1515b848222821bdd3250c5d) (q (ReplayFast.packedGroup 6 0x5962078ca7901e14a7e53c96a6a53b29e4ab94ca794f2329a94cca792cc54a5653c963e953b29e454e526994f249a24e4ca791391283e53c8a0ea47f29e491f527994f2517a928ca792855491653c944ea48329e4a31523d94f24e9213aca7904e947b653c93a0a3bf29e497f51dd94f24c028ecca7924a103e653c80f8a15f29e4857403794f200da853ca79214d42ae53c90aaa0cb29e434b9064958f29e43f08ac6972f3a645cb8b1ea31719b433c8d4a9f8b1a449e68fc50cc945e633d867917054536304932d0e264532880c7050c65429633d8673171142769a88664a1371da4881509594f202fc821938d2bea463c10e509389060c0c1cb89cca11f1a84514508d94f2246c84b4d03816a5c3267eccfd1a05422e31197ee86570cacc09838b0fad422618193b2a10f1b5cb9c508588825ea2836c761308d41ae3368bfea0d31d8490044998cda1262833c769017e0d9a646ca79095211b4798974d19191d7636b87750eb941965839252a0c719f43388d4a9ea310ec7a850618636584c0dc505fae0e47b282ed05d08564f4a82ec7610aea1f4c3ac505ba77e54c43cf8575030a5fac332504f94f24924bd28036a09b41043d25049879a0582820ca7924f140f653c86911c3a2c1c7f84ff38eea5da27f8c69128213fbe23a877d0fad3f7e3ba87d48c2315d43b093bf0cca42f430881e29fbb1a443f086c29fb71d8c3e54f918d4218b234fc1d70d3d3e3e36b87750eae1f043ea4f8dae3a087a7c3c23704060a027c2c3e70711204621581e6861701141998291015620441854f83823e554a75ac4b509ad29e68808eb514f13e063f187ca9eff1eac9434a7f887a29fa7bcc5b50a113dd6328857c9edf19440e64f6d8ece610a7b5c4492e2a42927b3c443017e1da41b44f65819201ea7aec7e10fad2abe96f902e94f32abc7ae975f14f13d7e114825c9ebb51043398697155d3d6e19084349ea7017cb4e4f518ec60c6c9e484330f3a1e843e587cf15813d0e3d2842d2fdd2d9621c84632cde2d92798d73f09513cbe3d087a30e225abcb6a4f2b8eaa1d6c1c697ee9de30e2c8914ee189de62aa73bc4f10f6e1f049fb4e698f525944ab54dad8f564a5c30c88a6852b1b5414a86f29a8f162c4804cb580a20232533d60b2c65216604f955690671efc35f4739a31653dca7c872718111c2610b802922911c1e9ec86598a0613fc263c7651d7506b6ac6847c80d701ac02982951d3600e404681ad01ba038ca3e84c70e12490425d972c898f0a540298039035a023406e8e9b00d6136c0298039052a06b40c1868488b31d9c1b24343826205de32e81768527025404d8ef082f719642e896e882ef0d0c2639148807300e438381b502ed05c63588a6680734914a8e8053052a0b940719175058a1b8c0c7836b01d20f64b5596f3291653540bd82930a463a6c3eb87c10f860afc1b280390e7211642a88cb502e23d4c3c58f6c88b305ec14a80531d360a4c92294d52a3a5bccb5582e501d2038c3eb87e100721ce4118948b0f8245d415f87c306ca0b14371818f06d60f642918d4702e23d947b38e691ffe3cbc2dd8f6a82e308c40948171105a20cc428915710b211646d69063090241dc92b8ff09b5b185c02592c3252a137a6a3c2e501ee038cb558ee1213642547b785f9096a04a402585871a8e05c239cd05d02da014c03584db0aa21e2c846403985264914a8e82952de605ec0b69299007239dc14a924529aa522ca8e96f32d561f5c3e0805305ca038c8ba817b02da0afc3e1836505261f741629773031e03a474d806b24ae547c39c83d902da01ac26d85130aa200dc2d3812726fa05d40f6882d231a455c4248dad044a4b64842897d1eb536b67f792c31e8500e63c3803882ef0a54922951d2de605ec0b68293253100e60bd8231052a4914a8e96f302da0a4c94c8f5d248a0a54b7996ab0fba522c02982e5058a5dcc07494d502f605b474d806b24ae547c39c80391fb615447ba8fdc807339dc7ae8295248a5354a4596f32d561f5c3e0805305ca038c8ba82bf0f860d9414986210fc254f41629773031e03dc0bb918d00711ce685f87a50da628bc768814082ef014c14a924505ca038c8ba818f2a3a0f640bb817a8073233439c85510bf240f482f90650b0e00e239cc8490b4e4df40f692d920c241a47a890410e72185c6d6871b1b6139de7ae8295248a5354a45951d2de65aac3eb87c100a60b94071917502f605b415f87dd058a5dcc0c7836b01ee03a41ec806505263a6c0358f2b1ebe154494c8e770d42495c7989571231a41347bc82310f0e41ac7ef810d23b93de682d878921153d7e8339089046205c4419885908b2120483d92571fe53cae0358f2a9ebb0a54922951d00a60b940bd816d01d23a6c035850709b53cc6c44817704623d72797c52300d64be446190f902ea3cae09391789cd33cbc795908720c641248498231021e02642da8e689e5f62240bb82311ebd3cae25a882d106a2144463926d2f163db2794c7392095136e3178a8b0f46136a65ad245052a5aaca6a906d196a15443c5909c996b0a5492294d52916014c17280e322ea0b1415f87670e9a0d940c7817b02da0a4c7708a8b19693b86b5596f329164274836908f1ede413c84d85b5021e08c409480991dc1351e416885109b134ce2d9858b0bc647640574bf7a14e) (ReplayFast.packedGroup 6 0x1ecc39c52ad8886114a58ecb1d2d95430e27498aa97eb5dcc976877b0af90df6a45947c86b71d9c3d484ef250e0d6c1be4bd1a57a09fc21f84ac96cf016402e821e96c74ab410f4b3596ce2d8a390c037145e5a9228fca710e422cd2257c73117a100e6861851f135a147c0068039265a11e42574039807251da1f9c73117e900e628f90c30f520034367957d0a360fccb338fd130720b7c4e494c30072518cadd979f1ae5500e33a866b0e5e352a512c6a11449449e30697308a3f301486187a9001a1b3cb33851f0c023cdca0184eb224d500e36794c30de260d4a01525f89ee62aa28fc72f0e622ff428f86731801147e397873117fa003486187e109361a5c48d925f26ce56e4a4786970fc21ea43b2928701e2147c5428444a8e71d949cc982502ae51ca85dc7e921754ffe92486609b0f4d94adb93fe9af335e46c386791b413b0e27785eb1d863fac886855498371c6c60d5495a92a302c33e8b4ca92b19ec33c8b4aa91f19e45fd4bd18e362f42a44c03528c545de3b3917697eb1c6c5fa5487a53e4502a31c0330046452c3b39462a8fb0b941c18360a8ef1cc438d8c2d0ce6306aa3ac0e301ee17e2602c72f180900e601c86f4a8071ea4006940297d71cc45f551278d9e13f4a1546c5a8f2449c2fc46938d261b12a2bc01f09fa515ca39d7270f520034378879f280551beb988160a8db18048e854698f521b44b335463801a272451786f0a8bb13c4b1b4b7f89e2517259acb7f04a6095c59a5461ab8a0d92a2fd29f2a8d5176b93800d0de21e7c36a9270a8af003437c86f328a713f4517544f8f425ab437951fd837a47f40dd4da58da63692143c0e501ea0a1a9b3c47b26cd366633586731b3135e633986751af14f169f193c52771513627192a09aef19f46bb54498c0218caa23c6791b3d510e3048d60a8830994255543f837606fc028959ea87306ec0df8159011950d6220821ea86719cc33c8c0ea8631eac30187a4a85b607401b542b8f56429c970541f89e6157c0288620807300e42ac4e8d88f203e2238ce8d0ab111be237847101f14cde1fa83f908de4cdaa0ec74d06cd49a6c0e9268a833506430e861b09ce0572a0cc605214e057427c8620a4530d8491483649a2319b43398d10a82b18ec8c554119fc614049a15403914e187aa00c24901f1430e39190c2a62b42bc98a80f8a6ef246c92f9376a7e728a42ec873aa2f317641c380f8a1871eccc0387b30e72003428d917926863f8c86184e3031200dc98693f2a2f345e49ff8731184619b460c44db8312136a1f9c51b265a1a5cabf863107e61c429ffc68d2bbd4dde3f0985d215e4dda1bac45d06e94f16271815c960f19ec3368ba48d1f1f84583457987fe0bca2bbc7e1158e6174857456d8d1e19842b68fc90aee15e4add5179a78a45e29fbc47314fd4fce16f8710a7d3176469c53df8f021dfc07c53cdab56055c01b53c78cea19cc60896b518314f1639887b30e7219cc33a8c1925fa30429dbc6750ce635da982c51b307145e63988c2aa0c71cc460c4ccd88765d6a664cccd0ce633226a4c60b26092e0e8318b83170d1fd68bc87f51a914ea61cb93a89fef3fdc18e53a9888e2e129d2c1912ca92226444968ca74318249e9539b8af61d529cbc44326b14e569e78ce8970b1fa413b80748ef31a3481f42f384ee2624179903e893312645c2867b0ce235423bbc7770ef203e29c9d48106514e46abc83fc91ef118c21c8a2927221cea373c6cb112a225c47b887311fa1b9ca93858d0e814e46c258a809d97158476553898f5642ea9c2c3052d854e061828bd2a6ff5adc3eb537b8ec2609a9bbd85101f1437e3009304960f2c1c3ea4fe18fc23f825c1c66f1705353686f867d0cee353286fcb890cea2e0a83ac0e321bd41ce07280f505013c7635380f89e3741d478e858b0b123c6a78ed0730b223c7283acf1f20fe163483a537588d2631495d53698c0211043d587e30f96169430d53678d3a1f629a8c69d0f061f6a489c6a712253e367c6821ca69b5bf48199148a6971a6c34e846b25393c9e2ba8f26a68b07648208f2aa67358d42805331943a1ce292fc47924bd41a62ba9068a65f35343378d5ca643410caec8f66a63b110c05f9648a0cf110c833531ba6aa3cea98cd6ff2f894c5e120966aa62b09fc3635313a6da07941e696569b5b40fc563869d23b129e653c8dac97ef29e45fb51f994f247e242cca7910b1136e53c84da9e6329e4798524994f249225b2ca7916c92c1e53c8b06a4e329e4938524d94f24932876ca7921d939a653c8e68a40729e490151f794f247da453ca79114d057653c815c9e0f29e47834b2794f22c9a786ca791e1945de53c91769d0b29e47424d6b94f235aa24aca7909290bce53c82f2895329e4254465394f2194a1edca7907b5206653c8818950b29e4542530d94f2539a982ca792cf1241e53c8906924729e4491519194f24642008ca7900214c0e53c9414a60329e4bd0417f94f205fa067ca79019d4bfe53c98a29a7329e469c52f194f26292970ca792dcd28be53c8a2ea59f29e4b114d6d94f235b284bca79212d4b2e53c97a6a59329e4c0f431d94f20c7295eca792e994aee53c973ea31f29e48c7524f94f2493a957ca792e813e8653c8fa0a55b29e4ac84f7b94f23dea680ca791a014aae53c97089fef29e47fb52a194f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b3a684c651212133f601994dc90d300fc4344cfb8b864fc2677c0eb249d3376023932899a308bcbd54cad8c1235aa64ec3831d9d213e298884e90ef00fc43b485b8342216a616c10b2e79019e1148066857308a415c4c1b89926382606c5c1284d21ee085887a98171d8ca6c4be18b6a4bea12fc22904bd006e04d801a904706844114ba98ebe5b025bed8b525e10c76b37831c95af2df456b825917512f6602f850497631e9425f86192e8d2e96335867717492eae66e867319dd2e7689b8c6e8c1700cc28e860a972734243358d0a8f2f1e5cafc4b91ad7e367a5aac47708ea49125a7d30b0d4e4aea4cbc46326fd12be13b968102625fc224cc2f3225e1032147c71b0e620a3c01c8be100720a3c24c8731095e26b4abe8bdb0cf22f62257c28f0e621c8c01c8bde851f265c257912f051d2d2e10186c0895f12644cb84af007231646194997851e12bc398872309322d2c4408996969712bc398872320c619b481e8c22932f12bc39887230f66418c5e7863f15dd22069e38c2a906319cc615451f888e2dca257cb55093212bcabe87310a3e1916a198c170cea302a2afccad0ce63272257c4990e361cc428f8c2d169612bca3b84f128ba2fac322855e8a3f1264006851e8c77347441885172d6615740d594be8abf426444081430552187c3cf86f48a3f20c49a743bb86a60eea1bdc71b17610a3e24c87b306f62dec1bd8b4b09320a3ca0f855f0e621c8c28f8997169d157e27693fb27ea157c2aa910d24563b7231ac63b0cfa18d25bdc9ad300d2d3e3d593dd0d9e5fd24cbc99727ba13c43e0855f03621b1a1bdc37b0e62306c398871b16f50dee24c8b4f2afa0dea5bfc7e923a92d3e398872322b92d2e5a78b4b16ab26b424c4b4f89322d2c39192fd2c012d2e24c8d31171920c62f48cfd1a39102e20586730cf62eaa205cda10cee2e72147c40b093220c427798ab0daa243c3b2828f19a2102c24c88310bd6347a418c40b093226b41bd46c58d8a20c45a549af8cd62e42418c66f169d1b1633e86711819102e24c840b25fa1c8c398851f96a619f4608440b89322e4c2f589ae87e75d24256428f89320a3c1f98767132e17ac1bdc73129290a3e1f984990bd20a3c3f4843f0072003420586011062325c9a192bd0d7215341bd84b0881712641f985eb17250fce24c803907e633ec4d6947687e70a3c24c87b3135e601c3f192fd0c0210fc28d89130c5e4c9436241ad8b9a06b2147c28f12ea0a3c24c92fd0f660a3c24c803928ea3534b8f87672ede2dfc17383f308160a1428f933b1faa3f6417a871b185a19dc5aa4d4d8e465802147c499051e17ac698c9af1a3f55f4a3b49af8e462d42147c49900722e342f48d1f2e3e1d9c68e87a90d9e26bc3868cf31fa242ac1474d1f89321ecc0068cfd300d347699693bd24a533f62f8851b265a1a5c92992850c6133ee28d971f0d9e57c44b14c4b838204bc0df44f389e6017431041df83be33ec33287a3189533ee0ef866699e71e747974cd59a7e19cc6984b23a8861a8445046938d263352322c6450cea2c8a670d3b7288e361266dd5b72026156a5c9c7b3172533566bb8b9a99a3515c15f4c91a25e316628d860118b24f62647cc8f1921331e6638cd50cf2336a664ccf30ce63382663c6750ce63342644d4430c1254dcab6460b8c16363a5c9d4950e562e4a607d221181e19dc5a54b938d26441c33e8b9a8d2719ec33c8b9284d709ac3494c5780ba00da629c4391fed2d46b27915295c72d445718c16893312646024c518d1a325a5f5c4f728e52f1ea30836089332fac24c800d178e4cc43b3971f28ae5c9c9504bfd82260d925f5cbeb12ea12625f5c499178e1cbc01c9331115e1b3c3d5802917d6180ca1898ad1eee0f3c8a195172b6e5e7a5f5d403265d2f8e2068b64978f2f8c24c872f266222bc3678b8312362f1a5f1c72f09324cc44578d4c97af1da4c134bc78d223f14a1884292a0d24be1219312915f1b3c92f48318d32325a3fac7ab21bd1a5662b8eab0a6e41e232cc15d27b118ee5d2866f172518d63388d8089331cbc31a94630d9e12645e3872f30620aa401c863b17d61cc45eb88810c6e19ec6008b490cda18545ff883113a22f8a31dd4630d9e12645e3872f0ece60c415487a9007200343988bd70cf62d24440863718021fa481f9125125e1a3434a8699292e17dc071929c8933126439786358e622ff224cc65928c618ec39784990072003483287b31a3e356431a8c5300520e9c1838cfc8cb32f1ca31863b0e5e126433c948f0f5e2204b0d87b50552050c48b891d29863aec44988af0f921d94b4f918b18a234740ed8f6b19f51266367800d214a1fd424c98ab218613ec34686091cd2456231dd4630fc6196464484410c761ea43e587651b9240f4a0a4c898c76529232cd4a90e5e518c3d48659229a42ec3b28c888cb352a439794630f5200e43988cc921761d9432c82a9110219e466346598f5242ec3b28659304241aa664d4c90552220466454c99d761d946e454c183860294bf854a98e5e529600690a50fea12643488ded211919663d494c32c6a1964ba3805b2d01526699686971bda4aeaa4bc7a90eca42eaa47c0392d51453633985e0991319e46444cd999b219bc6684b518cf619cc5a8498d8fc2355c8a6463f8f5e0efc0a4863f131951f613b8028a8c7) (q (ReplayFast.packedGroup 6 0x10862108ad49e3b1e7c78e861e952b0ffc13e8a94a28b4514b1d972b2eaa18ba9c9c60109d65cc4945c4fd09d62e6a85bc01f02be3e3228ecd49006e1e8c28e863285930b2488b8329216e4e4c151928b0c4e0ff2a37d3d91fc6180422a946ea9bb1174b7c54db88d24dfaa6cc469095153563f19388a8ef1d9ca3b53dd86424a8260bcc170cda3082489c91327b9316e22187a9250d2cb659686790ce6316aa68c4f1298553263b387a9217552a6350892aa7d710fc9f554a592361dd49008ff11e49523e08d8368a8ef1ea48814ecd9d9a2212a3ac76706d151ce3b387a911a1281e4418a068e6b10ec18d8734a8c715d40c28319006e49248948666a8c31834ac453919816016c2ee4f99a7223e62a2fd48b2d114d56a8a828e9e3308cc78c5245a6aa4912a2ecee92be949162ac9330a22b44547c680592489498699d865f01bd41b618c8734989f313c9304f8f8dae41b436b87a50ebb3e3c0bd875ca8af1dd4bb95447b13e4fc21cac47907295116944910f06c950ce02a90e72f9d509e598856316493cee9f68f3b0eb144063cf91010fb9507e85695790c5950562e685cb0fb52d5e5ab8c1301522f12627c3a9189d30ce80e8c32a81f0ce4b6d9682a8072dac0f25353a1ea4d4a88ac82f22294fc63be877b01f12cb65968c6087870f0cc264c89af3e1a8464453dd9dba425a9e8cc1f0e4e36aa1ddc05907754f1ea40832a88d71f8c235974aa78b123c9bf4c4f874a313a9ded3bd174e19bc5ca53bd8cfa19c46c145198a2a14629dbc57527a619943cf87cd0db54d467f5828e9b671f8c07980f508da4d425d2cba51b654eae2f58864a74b03c42d5539b8bda45324b8c97120c94e569dd8782a6eb2ed433e8d90a6cf174c3ea534f8f3e1b74280861ea65f1d6c3aa877d28a944865fa84bd25d93226adb8c88a0c318348904d7d98ce35f40548ba0a08342dc16487d69e8b079c12082430fb136d658884491615206601b8819025e18b26d0cc0b00ae177216dc03f05b536664c88f449a2b454c0509041273600da260c4c10dc12a2654490609a172dcc6c086911fe211e49d5909c975f19cc68a4b818cf2342a12ccd991b6a19b46d0425384a62e0412c8baea65310d496787f297032c541298b80a64b2b6c33b8b38a62703cc19292cea61b017c02b8254a5f71c4c07c52f18dae50a485a870ea59f10bc1208434a53b4fb495a8754a42f485c56d519ba3361b0a927d5b10b5949167c680c501c24522307c1db0c1e15ec33346d98dba1b648dc4d9db13a0d826c3cd871b3a19c45d052218ec24c7c8ac87549467275c1828a328bbf427c2ef42558bd61d842d7425384aa094c6a152179672095c58a4d7f8ce219dc6bf51d58ef659ea8dcc573263d146628c86d72889101e2fc855486670ccc203519b8b9617da6c7d10d1b1e00ccb4b48f991f200cc2c151978da21d7c7864f61a4a6173468e4eb18dae3526ab48d49006d3a8e7518eb11ec1462e36b95468a0700cc281517f83763cfa2efcd4f0bbe35a21f9d2bb07e514c62988e92a2cf40a40cd8f7ca2bb4cd490e80fd1e3d41f68ae86ff0e0241f28aed0230dfa40b2298d0230a62409a8acc38d0645454e3ab8759014641028a6c05f0a05450e07f9166a26f3fec784833320294496019802302c5441e07180f30505437e1a0955ea1b317248dc50c3a42e0a0a85fc03d0076001a855c10504c1429627b85f2a1231d94c1350798ed253326c3c67b2335359609085f899d30e1c3c14ba3a0fa1c0481643f9ade60fe25cdca2f28bd2d2e33a866f0cfa2e8a599cd8727ea4f649a193651cde1a3467490131695155e3f084ed1666223c6b293fb2166155a583cb071b2e19c45cd4b3389da2cca7e8c6031fa212f4333506ba81e4c3497050639ece419c1c0921aa0c35e7ca8485711af7076401b4b239aae2c8a66cc6c92aed310e154833c95872b0c66c4c41988219cc6214cbfa38e32fa6a0cd7b0cf235027fbc0a11de702747794f918c123e426c4ce0f06d135063398d889a6b34d43398d4097ef2dd427b9899057a2fda697c0a1013a0d9a695ce0f1d25349e64d86731955341697e93952685286634b868f207a286261ecc3d0ce619e46954c3d9a4e34ba2abc5eb0fc225e435f914f03621a442ab85a897232e44b5f96cc968b038c5a24c3b987619cc61e4c818cea341263fcc7f0ce632027ecc15b08765c447ec815c8aaf44342ab4fd987960c5c21a8b6b0fe53f4630196ed29d535963f093fb27ea223c2768b330bd6609c30286bf246e1b1c8cb8d649f8b01741614bdd856657425edcbdd0ce62f6a5f8c6cf2a8d2fb65f8867317d93e0e7b38f8320cd3dde3d484430ece4a1a7b5c3672b4a0da2797cb7527a23c760af8157145d368e5ba93d102be055c4678a2e9af735ec33a8da29de3542c9f6979e9dbb1aa478e4d3f91f648f25c7c10d27492cce2f5861b0f864e7c85f86be962707eca5649af935e2e3a56bcad716662c4c69f4cef81ee33ba66ec0fd19b936963678da49db7118c9ba4ecf81fa3b6a15cc5b70571306e2e88c1a97c304345f0425f821a097a52cc10514b12a766bb8a9c9cd324fc9e24811848220426e4c43b20c1367e09090d89b0b00cc7bb4d818fc24d9a6bbc6d321850a4e04b82929ad7109c7784d598c0a5b7a6a6c42b30951cd639a87569a63018c8bf4d1f81ba) (ReplayFast.packedGroup 6 0x1d943b08cf71ae21c9466755519efe554410893d8aaa352fc2f59343199e13dc3928cf6aa9f2be41828b10aa8b31cc97e96651b8d4f9e31290f4a1af188c87a4949aa422524a72435d80b251ec9f3835d0d6d23c62c890d711e154ce07180e108f954ae08091d6aa5319dc5a455258ce22ffa572c1bf05a62b92a90c5b30b1224827ebc04100f6617c0828fd6aa3f0c541b3540f8746503a913c0f7244d53ee10f94fb0439547662f80f323b5140e00f8502aa2f576caba5513a6260794b0f50838f16420a55dcabb15f1496e2ec925aa9ff408c2e0902a946728cc5655485a90a0d925e0c3a9074e2f025fed4ff17fa186a593c4f509ca2c9c4e4531d806602fc738931ca72b4e549f7550d8ece227c7b55507a9165bcc21755038f521e7c36983f6953b5c7c01b82bd15390fde94f83f7006d2c9e0c49441164e0b92a80c4fd0df153fe3b386d505761bda5fec79f2ab2429a5e3cbfd178d53ee11b8c5ea9f319e46d74a958f4e1f7c22644db8aea2ea216fc96305be146c3d496dd2b6a136c4e4427d84fa0bcc54a54f78ebe42ea630cc61027553c62ba97d2a4bf53c436a925ea9eb0164af254f19aee05749cc54c180c200daa29c6d10db53c362e78f0c9e3b514c78e512789d213ec94f4dcd856630da54aca95224e2dfa6d8cdb10ce637325b0cc310ce6307a0a5cc6702962d8298fd6b52c613186b1493f52c09305e60b866b2c112d7621f94d896b72d6c630867b16b93d363718a670ce64c7c1588f4ca63f23141598c3aa49f493c2f94f4d856a2f224c8c00713220cd47a64af5a63e2b741598af4a393221443f887323560cfca6091c8a89b071c654544187925cba319c18b047a5cac319445588aa3562a1ac7c10f9212c2763cec724414ede0af8f530c3d3b1e0af8ec6a73719b46df44678882119ca2053459b9619d46c84d378ae657d2658c18923ed3286658867319412d2e69b86731a850566220826f02b126be5a589aea63f0ad4b5e514583061cec234914496b719cc5ad4d2dacfe34b23bbc77728511b9e18286e7309d3ad6c368eb486ab1da41aa8692a59f0c646b652cb814202741b25221a89a4b2a352c43d0d4947b618c90669bd71d842d58755263e02d48fc4d158c1e1b6205dc5750ec2610c05d89f3276e37ac3e681d906323452827d1e5202d34b6acd8d2c9e4f1eac3b086031e4e15d4ad5934527a537b63b0843d209e57349ea46a582b21a946f6504f83b64eda6b6d537209d13362b984e10dba1332255c76129aa12ac13282730ec211043f1911b259e3cc2352c1d702a60862255d58108a212aa2f3c6a52e8512ae3b084410fc6560494d84ab0962446c85e838508da179c8f6939b0062054c910856f1ad947b63b087e32236447496791eca7d356b48a453a5a14e41329b3c3db26cd43062d29620952f1da477e84410fc6426c3ce934b2236430405f90432fe204c49cd8a9709594e6eb7e86db0fa64efa9a5c7e30882118c47a88ab12564fa43eb432b939a0cac7b345e788c611b42f380b5259e3b6a2f3c4410bce087a54bc7d90fae090c1c391d9152e4522846d4e3114d3f26ace962d2b5d37b65a19429064200da0acc1592d8d19962ba8761016a50d44f8939b0b5507562ba81d50cc9179ebf881312c5a27c48a443f3931209dc3f484411f9237b484685e707e54bfe13b80bf2fe2090c3b4898925fe19744e68b8507164e926d6d34b075a36b2a71c0352ac94d2e13b8989207e2e147ee9187269533369f88ccc9f43538c7d04431adfe06341e6843086570a5c19554e98582535a967c76127e2624a2eec76108760c6c2ee80bd016e1ca404e9299063a4b3c5aa93f10ade1d62a71c32106394bc63ba92f09d973b2c9d6543f8dae47063ba98490a36610274bc45120c9372621f87e92166186a434c575037237243cf8868981f00cc0f24693a6aa303c349960086f7303c9aa96012382303c9aa86350cfa4d9434696111d2e0dea8e0cc0f29d11a6e3f0869aa3731d34222469b9b024fc43ea87d70d363a32734c7ab0c063cdc7344c0f981e25d4a71519785620cf23edc4750fb5449e8e09342952b09f40c18a95287e2dfa84ac61d303a186cbe881608d470604351505db13e465a82dc033224d3536221909484d71fa41354c1b8f3e306a394c6dd237118163028728991b10fc6464425884a35325e8c0dd17a12d8e4f08b629e2b08bc78a4d098b0e342247bc8f72b911b9e15a86e69b5b26246d6504f911a413a434d05d20b50d0e12183428a87150c43454d7a6aa1d72a4ad4d707f93e2e74e825e98671f8c8ea475d8fc61ecc01c828f300e30cc3ba86d707121f5c3ae87570f8a3e2a349c69312ea5252349c72b26aa25d434954ef8eea3d72a01c0a52d014bee0a186209b4326242b692fa98170c6c60593911b42007c01193e5245e1e84a0193c8a45f06e4917857ca9d34d54349437587fe0dd2a73c7ab1fa5303e3958c0ea9c71caca4a4cf38a3633cc8c554698e461cc45e0545fb1721422150c2a10ead1a8e3518630824b17c40438124a7ff0e4c2565379b15a3ba2938c43d2c813fc635097e89f3334049ff43f783120fda23cc93f0c063fc45b986911f32198423c85d304e93e667f88b732cc211e49bc4d33820634ca760c3c508e610ec5be8f9928be3b026bfd89f113e51a49454ad58c0249c24d7cd7f135d))) (q (ReplayFast.packedGroup 6 0x2e146e582e51a360c4c21f83c3086510761f982e51a36077c56287e3083a1f8c0e998b306364dfa20ecd3901ca33349bf43f385ca118c68d43c383b61c82172c2e51b5e1de4209866d1b7e1a3481f916c85cb0b946df81df087e1f8c5eb897885cb077c21f87e317ae4d143f182e518a10dd61d28bad055e3b320efc1df176a1b240ef8bb507860fcc6e883751b9e31e41728cf919720efc9ec8a5b26850fce0ef937503be2ed49e78840878719ec6d7437586ea36fc1e18c7320ed0f0e582837583be0dd49e7937486eb31e46e883751a360c141728cf919720efc0ef8bb51cde1a340e19047083a2cf4503889486eb1fa40ef843914de4dd20efccb9078609dc3f4844118f22b1424c86d91b9e1b34442887f10e646ac1f981df0ec25a0410c911b014a02d40e1952706ea0c0c98b93f128510fce1e18c791ba22c7c1f98d1a8d9b1b646e782e52ba633e224ccd9129f20f0c17284988af31ea4a7b43c3a68a372c562866b0ce636fc6d78f271b9619ac6df86731b5e0b9467c8dd10052346c1e189531b9d0f0e63c830519720efc30186cb19a60f5444a89051d960f0a2b5c3c1055e59341d291c885cb0b942b585791b961b349a296b50e6719cc6d746cd986e1ccc6b745798ad615e4172c2e51b5e1b343bcc6731b951b363668dbf0ef215aa366d07705cb15ac1728c37268a254c3938dce85cb1b34c0387ab0ad653dc2b58cb91ba20b9463c876729a90b962b582e51a36472c89683f28e4319ac6df46cd8286616c9ec8dae8ad74dd41728d1b176a15ac6df81c7197223cc6e78dcd27660c0c366456b924610fc479856b0ec22ed41728ab327a653c49b88031003e0f246ca87990e41365655993bf087e1d8436d87d307fa0b141be4ab38ec21e6c881492385ca346c65c88f31b9e15ac5da8cd31b2a1b362b5876105ca346c4918dbf0d9a2acc0c2857503864dc43d08759237a111c8b949238ce22ed2479c56b176a0b9468d8ac50f521b4465c88f32cce248c44f8179055255446df8729038e4222491cac509ee13a46d78923273523ce172856b18f230dc5da8d1b19720abc4798d9586064ecc0e181c7274236fa479c6d1030a21063388dbe8ad70b9468d8dd1098231e465c8557186d13065da843f0ed230dc3938dcf0f521c82172ccb9150223cc18b8313078a117426082e507e913064798439186e13041598dcf0f521d9c2b58bb50e434344364c6771b9515ae47987670f5261f485d8dbf0cd6372a260c6c90e9215ac54088f3062e0ffc59e84c107ad1b2661b845d150223cc18b856b06061d246e883c5158a221447e87271082373c36487a90e425a44aad8b059b7e25e63378d9089832b140a1814502922ed46d786012c0e187c78e84c091e71d246e88a810606117463c8c3719720e94157833910e221b444188f32c9a1e54420cb050e791b6665c87e908821ea494d8dd11b2a346c1e083f3112a220cb268c3687e70f04182984f082e070c223884083bf09dc54b87e904ee25e422087e914de373c66981df0db24dec6d7929b1ade453426982c11c49077e22087e926f636bc0ef939a86eb32e45c2839704ee1fa4220821f2086029463c90a726f629bc6d78dcf19a60cfc43888832ba2471c1eb83f31a360dd4c2d50a798f2374458f8d1b060a4f04c274841970a09dc22082190286086c08a80a510820e5c3f490a718f203145378dcf056a3b341eb50a78fd24ab4c0350778cda36ba658c601196218b281ac105258d37fe08c8dfea023304c64a82af18b93f8602792a90d6e51ec2f58e0e9f031974bd74f23896e163442b96d3015936662e59400932326446cc4eeb80425fea65bc099261d1dc63b88566989b28bcc554c1b8e9200a2381d2f90a1e41dc381902097e71954668414b829630fa5e0d01120b20cd47914749b06644ec3a487a9300d2aa6554980c8e9310e45408321078a60cca8395c908ba0ff45e0957917e61d843a487a52a8e189481f8d7297e710e47c04bc1878a60cc89d96910da2601a554caa9301658ac61f4aa9986a602c63b49f38e4658ac65b429f8f1a0a7c147495388821ea44a947218f521c8227dc4fb113e5a1239ac7670da2444c18d889f0e6a06149c8488fa44e33a23edc3a3069d155e1d2834f855e3cb493b96e2854f2f045f983a5189909563d587e109da223c2f586c70aae4fec94d82550f461afc91b930d273e0844222811325a20d3c8538c1b00de0a9a134c7e10d22180c9dc93e31fba3f8481a86bf2b7a27ccadf8aa9097a3bac13480f92b764fc43ed5551857a0aec01b50bfa17e01eaa4ac7a129294aae955818caa631e9487a813d26014f560828080a79b044cae24f8d80d2026c2dd91a0897f04bc25f88a69d5f1f042d742f185e22d5a56bc72715ad39ee10f821b02625f0a631cc632bc6326a6f5c09d014616aa6b8ceaf0caa39ea5b7c05900ba007c5b3882f1f1a5e6c8c743f396de1fa46b8876925fe573c1f94d7196122c7c34883f296df2dbc6764cf7a7921e840dc41df887a1d842ba93d52a62077c3cd879f0d6e37aa671c4f1113d2fde3b2955c96d702fc738860317ee62649e648698f5221a4368831b2ab61ca494c93c916d642b43d24ccf8fd229ba5b7c66b16de33d21f9c7e907e607560ea861096df19b43388ce3199e2dba303c2b507821b2c0e18607309e0f5444a4ccfaaa2) (q (ReplayFast.packedGroup 6 0x23f47f293ac8db31c9c364cc2f0ce630722f3c7270a3f2fa43398be488470f040c282b5059a3cb2205cf2d0ff221c2200c185056a10048e395d3065732f43398cc085eb0cac17a8c16865704ec220832b27fa18f2195cd730276147c4a98b9085eb35cc3b2872717210616211840b02760bd40c2832b090b1da454b909b1dfa09cc132879927e21b6a0c2c2f50846102c0c286c9090a18f2195c42308161da417a813b21361f8c77e879b0f3a179c6b0934b257a0caa366cbaf1a19102e09d84230d92102c17a88c50e56254c5ce46c98d92108c17a87e70f4e04ec2209283173a1c9c46246c982762a54211c2f5165a04ec22084230fce114c67086418e4e1912211d67d07e71cc432242f587e60bd4211451f8e56305a17ac13b05ea59f40a996d905ea13263938b60898f11241e142f582760bd461e81530e46335217ac13b05ea35cc0a984858e462e4217ac28f007204ec2428cc7098e33849aa9113191e0aa423c95d12a5e1914224887f05ea2222263c4850e561912242c28f027637b40a9803920d234646598723078611245d5442387e604ec58e8b2d0982102c2118b9d0eca4d5414785750da24cba211c40b0e562312205cc670ce631d21f9c4850276108c59684c107e6312446283a90992310422487b1226a102c454913d18762f74ae88b9d0552131a264c4851892108c61d88c509920aa47a68b9d165a1d9475d84e996123904350939488071f7c3b28ebb0f76100c4878b5889930ea409d8b2d09820fcc8e38885227a1fdc45487df235a44d422387d70ed61e34359800d0e4e1c7c6378309081513066f68028890b04ec54a84848933330c3398cc4890b04ec22186450fbe114c3938ce088f311e45c08d0688f319cc64044458ec6110c1b492a701724b3a211c13b1ae62a5458e441d9a222e4a205cc710ce631921f9cc450ce6311a1a1c2a926a904ee59a8ae302761c9c5a8413b95c657b45c687a90eca04ec3e5834316ee10fc21c8b5b16e21c7c2ab840b173e1dd4a2943438f5257b45c6876502761f2c23f834282772b8c3ef873102750d0e3e191b90d42108a18bc7df0f950c263b287a713da1b3c893969085cb32143398c86856f11b481942638b62223c0124141a0e623ec42c92630281077e94f83f48367511c3c1415382a6410c22193590262027c0d990671aee55420d9c1532086110c9ac813103be027c05f87a9036655442748e712bea3ba421695a1282d06ce0a9904308864d6409881df013e06147b382632d0a28bc15b84e9006e0c5c0d942639ece0e04221815326b2410c09881df030a1ea40ed9261243506ce8ff914882a7054c0d981df0f521b4494b41df83be1b44aad989f2aa247b401b41df89d234da0d9cf7702a6444c0d9931d083906ce22180bf043a054cc4f87a90da20fcc09f912882a7061405f84430ece077c13181b32aaa4e342d58deb09d2054c10e8f83057655440eb81d905ca568c07b91db1399054e0ef876703664e342748deb02a60fca0d9cd7703be09c4184971f153a077c6bb80bf08861d9c0a9821d026e075c0ec8f6b226213bc8fe81df04e20c240c280bf08861d9c0d9821d1f0655440ec81d7226213bcaba923901ee561c4e641df8ece316c0c280bf08861ea418495db03be4a0c20e858506865554b8f8a9d24920764a9b8d61043a1f4462f828902662d144e64343830a0c246cf9537068510760c295db03be1d9c019802309d21324b3b828901e63dc46a641df81be04840ef43f3830a0d0eaa88f8285cb4fa47388d7a83bf037cafa84ef0bf506163d4909a81770d0c05d8d1b030a0b940ef802885cb06146e580bb1a362b1417283f30ce619ac6d78dbf1d7e180c27384f92542076ca3f43f3830a4d12172c185268a06146e58733271a57d4ad981df830a372c05d8d1b268a19ac6f68dbe830b02ec68d81df1b220b946d7866d03090b9663992fd004d077e05d8d1b0cde06164e88dbe8177077c6a28cb9030a02ec67c844906860b946e583c31b2219bc4c68dbe85cb06141a181df1a8a02ec67c844919721aac1e193448177104c05d82e5176a19dc3388dcb1a1636fa172c1df1a8a32e40c283f308260f0c2238769017e110c05d8ac505ca36bc3d58f7f1b9619ac6df8b6b26de180cad59063253e4d4a1f9c0bb1b2219e49a2866f1b5e11e46df42558f82110c05998610c8102ee1a18255088e061465c81df1a8a0f0c6c880bb29f10f0e1e18143239621fc89e91ab1152424c97343c3817e110c821821d049a12121a1cbb50cee372c33d83c284ab09545da932d0d9109561728daf017706143b184431efe372c9a280bb0e41061665c81df1a8a104c5628c79030a373c66991c7110a44f443987f711520e9c85094ad1e5a0cfca978483060609340fe8dd1014a33e42238bb505ca36bc1a1876b0f1a009c2c986b31b2209546e543438fae1f743e087c32e1e1d641a1821a878725d46d7418598f232e40ef8d45074e06146c893450cf219bc6d78dbf0d22180c33181c30a3e26a20c2c1df1a8a31e41d384130eca061422382e51b5e0f0c5da84450cee3dfc6e543c383be35141d38185088e0b945f58dae85cb19cc3368dcb16e636fa0c2ccb903be351424188a9227a224c8e591c725ce050c1548303060a2dd46e88daf0da206149cd41df85ca4dd40ef84c105cb0fcc0ef841d075a) (ReplayFast.packedGroup 6 0x7c47d48131298910063ff880b10023a4c031855b19b6431c3a8901523ae3b3ca7f81f10cba3ea21f9c1232036045c784811d1d26075481682e50ffe202c09a83ab2052200c42581211faa161c2f986ab03fa49fa1d5ca0129260cb41988ffb07533b1480a42f583aa40b408e81210246037471884c305ea4fb43dd87052b824a5c6048ae50c4e4cc4453935485eb130c402887d0ffe202c3fe886303aa40b408e8e9302423f5408b8f090246406c07085f10bda570466d92050e6e40541b68ecf066243cc0f681f1061e11fc5388fa90826312c0f141358ffe202c08e8e93022e3c24091901b204a61ec81181350a9a5704810858d27064adca49832d06621b8c7fd8fc5202904d6812987b204607548168e3105ea00cc099813526350bd6814880310960b9408e8e9302423f5408b8f090246406c07082ff05ea1aac776927f1f5207b4a5342f5823a04848148fd515ca300431486af20550b9608e8e9302423f54127c1a32051075681481d52042048c80d8373023a3a4c03181171e1200ec04a81211faa03ec2a08ea10ffa093c81585c504522322127c0fb0246047408b8f0902423f540ea90211d2600ec2a08ea1049e1ffc40581a32036038c1728fa903e2337476780ab10b6409480a832d1e964ec402e87530e961bc416142e58ffe202c3fe81d52042048c80d8373023a3a4c03181171e1200ec04a81211faa03ec1728c2d1192407c1128f7d026e0bd42c690250cba5e040f581ed1d9e0c26215901485eb02bc056833103da519480a42e58b8616fc81190251dc63a0c2f6901d27d9093e402887d0ffe202c400901b06e63a4c0318e9f1ff652bca49916b066a3d2c2c681ed03e20eac8128fa9049e04c478295410b8a40aa0eac12320360dcc08e8e9300c6045c784803b012a04847ea80fb1c62075481185c3205214d475087fd0ffe201445e8c2d1192202c43e901f0452088c112902b1f523df41728ffb22d60cd41278e9f07550b9609b811d02420374172936307de4f9c98142e5826e037431285090966229a12cd4a31e9507562a6812320360dcc08e8e93022e3c2401d809502423f547189029034607543148f7d04b216fc8128595218e1a342f94259844a12ec07d80dd1a6252f474f812721ae53020eac11d1d2604847ea90290346048c80d837300c6045c784809501f6038481586af0b8a08a496380db03da07c4328941f1f5106767ea8e93032e06749528f4a830b1f7c9f793090fad04ee42281070d6a0ea413040d981b206140ea813b065a096401482e507b20a3c539841d0fbe2c8a172c1d504b20c2417a82e508f22fb2184c2e5030a096406c83a708921feca0283050d910b9617280d904b206141d393810ff509661f98b0901b207540c28d2d04b210742248309194509660ea80d907b20fcc09d832b0c7a1c8c5c8825908025dca12cc13b07e60cac31e87750e360962200c3212f361b44c4f87a9087a1d845a187550ade100494c8fa1006e23d4a048b55252e02d45b1965e880313ec5b7955486571e9c3ef8c928613501460b40d981b2190406c813b07e60614196879709820cac1e0840117b61f6c157964d199222142ba887320d25a4c18483030e2e4bb45d5440181b2075424c430981b2337c3398cf085eb075469a40d98072036417a80bb0e3e2d8217ac3f305ea036427442f581b2096438f8c1681b3036401c83f3030a0cb409d82f50c7a1e9c3ef8c93182e4bc420e84792bdd0bd637d80d9007200341f981d5030a41a417a83091696108c33242f581b2100406c8185056a04ec1f9832d098200e40ea872705ea2d2c3328db1074e102a17ac1d5030a0cb43ef904107660b045f6851f317e1b2206cc039001a0fcc0ea8185065a04ec65087a70fbe324c1d98c7f19460b941d384c917a6410418280d90abe0c2417a82c12001036601c8ca109922f4c0c282e5074e328c3d3813b07e61f7c6498c7f0e2e036469382a90805132665183f3030a0cb426d90691a4e1c5c2af44798aae0612211cdb10fb62d82200c3f303aa0614196813b19aa2e4421184c120d21b3426487db0bcd0b960ea82e487e7061432284012cfa323c15783f30072331a200c1850c8a10041578c8e880306140ea8c3d0c8a0cb409d84010052350423c87db191d1006647818503aa30f43228d7302760fcc663840108f25014223953d0eea1c7c6bc4401887a0f140ed8a7f086a111c181940e87e706140ea8c3d0c8a0e8c6b9813b175a54bc8e6888508f2111c439843d03b65b3c21941d583aa0fcc20042f5830a0cb47a68a670ce6318a0eac13b05ea061419684c103aa0a3c20044239b8619cc6d341d58fc6254c68a87610aea108c0ea911b217a1d543ad961923f110062008ca10802323c09d844127fa1d9420086d90ce61b6e5e6872719551b6664d87271791190663e867318f5100617a813b0882061419684010f52190433287e727fa4a0c3af802908f119960c2832d027659f42608a728c8304ec20087a9088206144a987e30f961d7c6a085570c89100620096d90276338484284c905ea061419684c10d9a155c2f3c831183113266d48dc4880304ec220840127fa1322211c2730cc910062648641030a0ad417a832d027613043b085e707821b641828401088e4b92200c185060a04ec17a832d09820ad42118397076210049d988850386)))) (q (q (ReplayFast.packedGroup 6 0x3bb47d484792042108c2c3858b0751108e24c8121204e03ec07094a3015a178c7a585b3084511e627d8e93205200ec24c8ea1100e236c3ff880b0242409c35a800901c216449719521294611e2201c4031e95147e3148f7c89f7046c0eac1d520350e660888f0902323f54a518f4b01f60384056839903da07c432884e98fe63ea226dc0dd01ca038c93c901b074a240205bd01b1ff602dc8f29492883b3ea41d4d7ed20490e6607d80e1294602b4837847885b704447499023093203ec020807b0ffa04848138259917a2452004c121204e40ac036800883ab04843c5902680db1ab481440098242409c81585b7093201b481180091e1207547ea8119023e3a4c80d803b00e240942c584c91a660e647aa407182323a4c01d811f203601c409090270b6e126407d82590bc63d5446a8e9f1016240419683310751096608f901b02323a4c04a80690242409c2db849901f6039407080dd1c62161c2c882c3153e408480a84bd1e4a0db42bf873704b2219c8d3886b1002205c77b902f016e08bc7be818f00c23ea409b92aa84b30cc41b68069061a503414680191ff64c04a67952b045e08cc7d481371ef9075604a80690242409c2db80fb045207548d08171083a3a4a0eac0710242409c2db849903aa3a4c08d901b06e20db480f901504b2235c46a919d10160b6cbc3902485b7048481380fb01c61d4416194931ff60a5c9d8816f065a10ac27d80b08587161c2c89205097a408212cc4990242409c07d8e310bc6161c2c584db204907561148121204e16dc24c80fb01ca05c446b88ef0bc6161c2c58591204a40848bd8f2482e300ec24c880104b101c60348121204e16dc24c80fb205a075480d811f1faa01c481284b90b16178c0b888d711aa0b0c465877080e340b40ea901b0236047c034807103aa406c08f8fd50452048481385b7093203ec072876f11e2408416188d711de178c34385870ca23c92161c499233a46c2038ce9300763f5404a8121204e126403387fd04b100260369023205600248128115203604447498121204e40ac24c82c300e24082161c5b7008216248f98f5480e3409425c81131faa08a408a901b00d2048481385b7093203ec0389015299e475a038c05b204a04540888121204e038c03880b706964ec45d482c2816f3a4c74f82db1ff501c625c8121204e16dc24c92728013044c7ea8229022a406c0348121204e16dc24c80fb00121ff44038801117a236c8eb80b70bc61e2480a84b30b0e4814816400982263f541148115203601a409090270b6e126407d8e3100e2178c3c48587205a136c80a91d70012467405b44db9dd24812004c1131faa044474984990012096205bc4990242409c2db850880e3044c7ea80690242409c2db849911ae234c8ce80712a36019a038c11520360394718837306da40b480a875100e23ba42bf4071822a406c1b6901506e640b40888e93024201c4813406d8242409c81585b709d201b481284c309b63c2408881151d26406c1b9836d07e640b480a88d7240a2004038c0b70b363b148108e9f00e1136e81584e900da409409090270b6e147c40688131002236c1f9901b023e046c26d8e928a3f40ac274806d204a130c06e851f1d26046c08c901b1faa0dcc1b6902d202a48143a88587221a524ca518ffb1e96608c14b8c568a3f01b48128121204e16dc290901b023e147a290c4c309320dcc1b683f3205a405446b92051002161c80b83991201147e036902501aa048481385b7093203ec26d87fd100e23ac46d91c289f707c47d444db9faa00ec24c825880db048481385b70932136c46b88d51002232c405806d2036045408f811b1e123f54749803b04b33a84814406d893204848138e3106e20dcc1b6901f205a40540368f090b16524c7fd82970a42408403084fb1d26046428f82591fa91486a7292e30ca219540f688111f51147e07280dd0976153c01b85210e0a4a5a27dc2ff202d01b680a8397093204848138e310222044c7498fd52b82436c76991e3032e3fec7a5834b00d9136e24c8121204e03ec2f1858b09b513a609090270106136e784811508010fce24c8121204e03ec2f1858721aa04848138e310f1240b454f969081070484813902b0b6e126407d809501063df4032823307e5020e090902701ca038c06e80831faa5a3c20044c99d2600ec031901b012a048481385b7093203ec071858b1a66178c7aa832d0662234c74f9015237e0344a2a8fa90856407a041d02b0452025409090270b6e126407d808307e7232406d88d30ca2178c2c3858b07e5020e12684990242037471880631d26046c26480870a9e020c81486c1128a26840cf98112dba144c3138f4b21ea0fdc80c44c98d82295a24cc121204e151481444799e96108e2019024883b046c200c78b20350fce86a902485cb07e48b494ba83ab0484091c789204d048607d8123022e04747848e9300760b94090807b15fe152c82b4121823a3a4c09081358a9640a2090c1d5205a04847ea81350452089c81582f58fa6407a09ac80310961ffc40587fd106e0b9408e8e9302423f5408b8f090246406c07d80e3026a3d2c0fc94af271e096c7678ffb065a120480a9455052e407c209940724f63ea209ac7ff10160b940ea902d023a3a4c08b8f0902423f54091901b01f604d417a83ab0b0e10041f9440383da) (q (ReplayFast.packedGroup 6 0x203407080e301ca48f478481191d2600ec0368121204e03ec9af8d47015e408481285871e4903560388f4b01c2038c072923d1e1204647498499100240bc041c1a1205101c608c811f00da000c81587f11f5208bcae0800500e20a6407080e301ca48f4784809502323a4c01d811f203604848138003205616dc24c901722ba1ffc1b8837306da202c80f902d202a35ac21383230ea20cb46a3902480e3038407180e5247a3c2404a81191d2600ec08f901b0242409c001902b0b6e126407d8e9f1ff6405c8ae83350ffe0dcc1b6880b205a40546a380af05864092036c003000a1e8c328866300da07b40909027000640ac2db800501c204f421481e3203e10b41e28235202a01c47848111022a044c749901b1faa43843588481109642ac0c7819c80e3001403681ed0852407c09e80e103c610b480a8003205608d409090270b6e03ec038901b023e046c7ea8e9300c605c4b9a4071800a01b40f6813d01c2078c2169015013210a480f8377000640ac11a8121204e03ec1cb833100e23a4c08c8fd50d6207cc24081f904c23d2c0c78051209101c60909027000640ac2db80050f421e8c24c80fb1c6201cc031803b266a3fd48d28e9f204a1644a98902080db04848138003205601b40cb8fd5023e04640928f09000640ac13680d5010613248118071204909b607d8121204e1264001902b0b6e049478481971faa0464749811f20361a0c01d88ef11da20044059017074a02aa0cbc121204e000c81585b7000a03ec07086b1045209b480f81971efa1a0c452884d04ba066481442798b225a1c971426d800640ac090902703e6097c240901b02363a4cbc1902883e7000c81582290242409c35885b71d3904960909027000640ac2db800501f6038408a811320363f543588229024a065c80f84811f15065e09c822907de0634341818f114a213412e41258242409c001902b02263f54358811101f63df40cb8a431092200409241a3825a3df20b9c1f9080504ee814813b22cd002600287a10f46038c718832d0662068a001c0050242409c0049021000605cc749985f0ffa200c40388bd105622c442588db122a408c31490291efa09e4951901f1f52618c118813d1e9607cc7ea87f10ca21974a72902483e71ad493f952103da550481241738006002481084990242409c07d811b022204640b9901b1e123f54811862920523df435a822505ca1e247a5902d00a207cc406880f231a238442592a30c92290c7d4861303da55320f9c121204e38c4971935f03da07c419683311f524054212816a8007000c08c8fd502e6408c314902903323df20b9c0092042044478480470242409c2c88915117e232c40583988007063c0049021000a04848138e9302e6408c2da81f302724c8c81483ef29a6407c0018f0883e700248108121204e3a4c0b99023122a22fc4058041096a213c07280e101c6065c91e8f090b22136a0b9c62922cd002609090270012035c2da85b32046409431490291efa13ec74991670242409c07280e301ba05cc7ea92790801068e7a1901482e73a4c09090270d6a04943fe88031056212c0b992a324fe049c9338fa8824b3a4c24c902f27aa3c2408a95c0801340a4004800503e63a4c09281a322ce06847ea83ef22c23d2a0f9c121204e046c16d901a824b002400284990242409c0708e93024a3f5435a81f31efa0fbc09c862926c6408c02f8fbd109622d4324861304f6088c136427ba5824b620f9c121204e04947ea86b5093203ec0f98279800a4a8caa48fa8824b001424c80e501c2038c91e8f09205e1ff445e882b024a3df4951826da8423ea2092c0050f421264090902701ca0fbc09c86292646408c13d827904da3de4bc3881f0fa612cc81284272a160bda004c0050f421e8c24c8121204e039407180dd1c62407c0018f0900123f5408c92791d26406c1b89029024a08b41188fa91efa18a4811813b205e1ff445e8f792f0e12cc8128f812a62161c05b413b831e0684b7f8f4b078a4d82092ce930076406c04a849901f60bfc90e4009a03e09340048e9302360154253902900123a4c08d901b09020dc411380031e12025400284990242409c07080dd0d6a04940c7819f03323d2c7be8629254a408c94f80690966517a092c0952286291451a81251275002611380031e12025400284990242409c07d8063007640a435a81a300123a843fe8803105623244258377089e3bb493f946b1f5207b47be842d26e1000e24c8121204e03ec088811502263a4c80d8fd50902089c8148f690012000c09d40098d6a068c9198ea0800b1264090902701f640a427d8e9307523c2408a811320363f5435a81a3000a0024750901f1006120411397de80130ea47848121204e045480d800905b71e243e9902c800b0b6c81083a91e12044c7ea84fb1d260024090902701ba38c4002803d007e3d2c7fd82f5204629647be8625097d0bd61d48f0902263f5408a84fb1d2640a4004849901f618a47be95c1044a482209dc1a300c6089c616813a85b740a427d8e9307523c240898fd50346048481386b5022a406c004849905b63f5c40188071096236c3c49521205a40941f980d72156120417a43a981ba039400480e307523f5493c81d4884716cc81243a989f63a4c01d90290012126409090270d6a3a840d187ff1006201c405884b11b6) (ReplayFast.packedGroup 6 0x167c6778e7282773e1c101873f03c502c60028fd500923a4c8b3902903423d2c8b0812f0472000c813800102e217a409d80b1013e080c23781e2816302c480d80051faa012474991670472000c81381710bd2000409d9251202a0db435c902b0d5640a40d08f4b02423c2407e8063031e3ea47378f15204a33f49d5413b8006409c0028fd502e21ae481585eb0d5602c480d80491d26459c81481a11e964584097823902423c2407e8063031e407c72f8d231a4a0dc409d41718002063c0028fd50006409c0908f0900923a4c8b38239205206847a580b1203645840978283051207b4101847f1f5205c480f8d23039633bc80a8d6525924bf481694371ff63a7c1774171800a3f540248e93205206847a58001031e459c11c828908d24582058c0051faa012474991670472000c8138001016217ac2f4923f2622000c81380051faa1ae481586ab00923a4c8b3902903423d2c8b0812f0472048478480fd00c6063c80f8e5f1a4634941bb813b8276198c86a8fa91e2a4092058c0051faa01247499167205206847a59161025e08e40908f0901fa000c813818f00020a0c9ae81ed0406407c6918fa919de48fc6b2901525fa0c2ca1b8ffa8093000c81380051faa05c435c902b2052063c864902101621544811978d117e214491592b11e9601247fd4191a4563f520b8c0051faa05c49158f4a82ef0e3480a4171831e050c0028fd5205206547be90e9000208e482290030242278410e94d92dfd04860028fd523060482033d37d20f22152001c003031e4a2403341219d2604847a591670107015c8fa4067800600147ea81211e96453c02b820f0fd63a4c033818f000205c411c8b69051637241414067800600147ea80011c62019c0418f4a80cf063c3f5820f229e1694a66823922cd000e033800302e3459c749406780ce40840c7816f80020c9a08fc58b30d103ee3c2902c800700147ea823900ce40840c7800101f60634952801f1e96000c81481a11d26153c04540039e1200147ea8239031e03ec9528f4b00865bfc7d481f508020634015806d003e040c2ed8001204601a4001902524d6148c0458530800700147ea8239031e4a947a580432dfe3ea40fa818d024e00cc00f80310002047c80f822d22de40541c0800308623c1c140411f84720634015838524824d743f0936681f710040028fd52622003478480672042100407d811f03da3d2c0219441000a3f5411c818f1cbe0f1c0b784bb03be40a402a81a11d2505be0068001204614bc93590251a024c0402a8e671d2650f483e8125870e174c931412181063a4a08fcf4b28820f640028fd50472063c0008e31050211fc249873f203e397cbcb83c71f5207d44f5901507023e74b8287631249044e749803b00be176c25e84bb204a408c298988f221503ee033902100be51042008f09000a3f540c7800d0072035401a84bd09764094811910b2c5a162c29787bb2442139c6a740d580be4c440ef40d199fa12ec812926b204502de051902300be38c431588a7209a02dc2c397b6815f24b48464091865a34ca033c18f0002019c291853d01223a4a033cf090b22133c2ed80051faa019c05780d101d24c4406a91da81a300147ea806d1d26018c2c88103012a063c7189311203e03ec196935f1026202c46d89210d565474252849d01a248ec1108113102d03461d680051faa1274252832d26be202480f806d1c62099495e80d102270ddc1a387ca81a3407c0818095000a3f540c7800111920344118822d20563df47d485d1026e5bfc7bd8e5f078a5c7207dc18f000a3f54988901f00da3a4c0318103012a000407d81ed25c6202445883b524320dac1c083871192034480a902d046208b48158f291efa3ea4812813702ee5bfa07dc18f000a3f54988901f00da3a4c03185910206025400080fb11aa234c46583b506d60e041c388c901a240548168231045a40ac7948f7d1f525e0481240fb92421aac86140d5a03e027c05080a3316e3ea480a85a9082a2882057c0671d26406c78480af0b222034466890129261e2419683311ff640b480a82971d8a0e3419290250e6e49f2057ce93099e063c8ce8801202e3a7c0418f4b00ba02bc48a902322ce189c7b840af9e9604bc8b340679e1216440238067003a014c0288ffb1e961b94057901b3022524ca65880d00325daa057c591008e00147ea806d015e22dc26f8617205102c60c78008815f164408180051faa063c40688d725c6178c0f681f50d560dbc7d4407184b222ca033c18f00cd01b62dc85b7205a4abc8154005831e00041278e93000a3df40c892151e95019e0009174808b164456c4005800a3d2c0cf9028801300040484005849e3a4c000808880070254191816f065a40b4055837f230900060008f09022a0752000c003205600147ea82290242409c35885b7093203ec04a80090bc6235446988d91016212c036825f04ba02b40c78001008a00ec0338ffb1d26443c80d839b016101b60388f4b000a3f5403680e103da07c427440098242409c2c88009204101c60909027000640ac0028fd50d6216dc24c80fb008607e413c902100125a1c056400980da048481380e50b0e162c7929024800b000c815800501ca0384071923d023e3c2480d80711e96035441d80af065a0cc400490151f5208bc151832303ea04ac95c40af81aa))) (q (ReplayFast.packedGroup 6 0x83c7ea82091f52088c04b81ed01061aac0019027021a0974424884d1002236c089902300d216d496381911d2614c49ea980302ce0e7c7fd83bb203506468138113204616d405b8f09041e3f5404186ab000607b40868001205214b412f41138002044c81d8e92822702dc784820f1faa08247d4822301061aac00181ed204e043412e884d11b62124400807302264f54c018ffb02ce0eecae041678b0e166c21185e28227064481340b7810607b43558197204202dc74981131faa059c813819102df03f4001902f02de200c815884b1ebd059e0b38fa90416044c7ea80b71d26065c81080832052027c07e81ed0d56000c00081950402408c29a902f0ffe200c405884b04ba5e0c113902b203e172c24a91dd04074054767901a84031534a2c4195807603f471885870b3e02b435b880f2056212cbc1416782263f5405b8e93007603f4052808303da1aac001800103863bb410d8849108e1f0c400880b205e02b4291858723361b1a089c0b71d2600ec0cb902100be07b4041800304e2080c7d481951efa04bc8b08e6f0402409c089826d043a161c2c590250146160cbf48cb102cd09b681381911d25080613880fd00c61aac00186b9218e40ac814902500923c5432a902306d6250c2e48274832b000c11581950d7240ac951882d10725fcc3288655218e40920cac12d0456000c91a90271d26000c3fe902f0323151c81440b7832206548138083032e40841008001205202940f686ab0006093436086c70f86086c05b90230a5a16d412fc24f01123df2127c225148605c442240b780be153c31480b702b6022a0cac083032e4084100800103da1aac0018553032a432487f8f7d02b63f545218849231a02dc0904201820603fc8138fd504e243220cbc19701fa03fc0c88e92832f40a40f68001049e3df40cb820104b33ea402380830d56000c2a0821d265633748178587204e409440185c710963bb47ea86b91e1639bc86a862a832f093c7be84cf03da020c3558003000238c4101820b1faa065c811852704b2161c2c8858d204e40940448e9310be40bc81587fd10061adc32e88bd10965a8c12e874301ae1c0a12cc0470006000410e820181123a4a0cbc2031faa093c7be804703da020c3558003032e161c056880f109609741148200832f080c7ea809f008e07b404186ab000600040cb80ad1012203c458884b04ba035c11482272056407c2ea8ee3092a477c81289811f81065e2c8858d204e065c812424f81060bcc02381ed00060964461880f049e4b8c0569023204e161c2c6902521aa19440cb8fa904560a720cbc5c903da0004771820320563f5442f81970bed09660f680830d56000c87c884b2546290c7d482031fa9093e25a8527008e1aac001978b2f1a14342849787204e40ac37d80d70b86409435c902d1faa4bd4196903920360cc496d9014843b40bc07e93268423170c7c942018c5240aa0f9c12f1d15077e1b580f883ab3a4c001807f205e570473391a91e11072e2c58f08834353f480d4171917a20ac2848017236505be0868003007640bc3ff88031016212c056943b1dda161c20e416ba3ce24520b1c0010b0e16443a78f0881ab474c733408381060362068ccb51d2502de02f8131016e50e40b340b780be058c52981be8107050c001861302e2409c814816f016e3df406880d51d2604240418b1902b606fc6458b89049a192446e88b51056200c951902f3006210c10040838106408c0d084bb0c3205c481380d51d260424814816f016e3df40688003000238c435a86ad1faa40ac11e96f102d63ea495190f9100640bcc018f091ff6027410790d70cb20a0a0b5c05f013e080c098929502d5068606a8e9302e2409c814816f016e3df40688613000640849dc985f0ffa20ac0d086b503a9068600197dd30bd03560b780011969034600085390a8e4084749805f011902de8148171204e15148148171204e020c811816f0c26000c314902b0d5a2c6432481a511ba3f5447582b8810705bc8148171204e184c00180010a0e14b430081df025e072c35a86ad1faa40ac87f823d010606948b08e931e1224f414181a1007601240f6815f20420344812929f01aa02da0efc601228d07567ea92a30fe23ea20e5d02902e2409c296816f0c26000c58c8649034e22d47de8e928343245402385911d6905be291902902e2409c3098003000200340b7815b25fa1d3c78481a10a2605740e588b5100640bc749854f2685072e0018e310c92192c356869321ae40aa0d0c7bb0c0215542ae84f1034e206cc03416f82e24d0c278816f2bd21eecc03416f82de4d0a0cfd85f0b1212dc83887fe82e305c49a141978aa23a4a0b8c1710002065c2e385f8832f065c2a98e930a4605c40008f01204640a43099025033e40ac2e585f8833f12e400188c100923f543f58f08833b61fc32541978be605c60b89342832b069c864417189ee04ee276933082434a8c7d440b1a2ca3df2024c535000b12e42dd9273205d000e000818f000a3f54001902700923a4c8149167034208e47a5916101620484144913b0c7218046779574824300147ea8003204e01247499167205206847a59161016200040c78239025e464c1088e3121a605c40f6813b1cde1ae481586bd1f520484784803b01fa5674b1690211e4640946c9886482e31af435c93430c02) (q (ReplayFast.packedGroup 6 0x40ac068868b0cbe4092068c0811efa020c76a836b009a4dc4abc8001008e408c00680b71faa154474985eb0e9e3c2407e809500c640ac361866104521f0c66d91a1063e171421787cf205902de2e4823924c645840d286b90d7a3a5423283f48103004c810804d000602040988fa9016e0344749804125be0752068c08101a20004041921503623f5481380b702623ea411590290d56000c9518835231a239442486490cf64b62068c081026600cc00f802b0062011c8118e310aa2432c6a486cf266102de00990210a7e40a2040c013204240a400080810a461504068408182da004c02680811f5202dc0898e9300a23af2089cfd500264084814804d01061aac001807300ee06fc401884b1dda228c78440b781023ea481480830d56000c00092a3106a43e447288030c92184c05392231d25029e0268003205e02267458f08810301940099021009a0204815823301121fc49dc816503623a4c05390270b6e02da053c04d26c2004c3f893b902ca06c474984130ca2011c81180010b9221640b4836b01061aac001805700ba3c247fd8095205e03f43fe80db10c61714a09817720590226040902902da011c81180132042013404186ab000600047ea86c101123a4c0df8077100622d4324861302c9022602897be8103027c0b68065008e408c0099021009a00042ea82432a824db43f980f9204a186c328836b013605940408fd5037e0894028808d0aa2409c2d9810d2d890206009902101061aac35c81b1204e2524749407780823a82023c04700264d0a023c04d01023c2402381f31ef9011e0b68047000201340408f09166e1da428380132042020c0018e310c621a3434c874d00ee1adc7d4816b204d0206283804d01061aac0018081204e02247be86310d1a1a6435c87f31faa044c7d44089808e020c04090270bd6004c05280a70b5a1d949984047811240942dd8001009a1d3c78480132042163402384b52052149c04186ab00064be445f88c310a222d426c87230c990226000804d0e9e3c2404090270a0e020c3558003014e3df404494ff0d723f5408998451f51044e75c8eec814f0204813902900264084293804d0106000ca768e93205e1ff445e978d20561ae412397811faa05cc12c4089809a40a400990210a4e020c355800325f2230c87c88b5254619347d4869302625412040d02900264084293804d01061aac2da816302063efc2f140138026409c04090232052433474985350026409c8668e93009a3f3c784805f000640bc3fe8803105622d4044861302d204bc09881211ef9022681480830d56000c32440138102408c814804d000600042da852d0026235c4698801014e40940898f09205e3a4c044921503623df47ea822502e1044e2cd874e802702048118113023e40a429685b50bb6020c35580131d2604242f185870aba5d1a009c081204640a429685b50bb6020c35580030002022490a81b11efa2dfc7ea8013044a04341b58171108a3adc1d081a0823f40a429685b5009a000425e9125204a029c46b811f1d26294c0d884e11faa4e740e58be0823f020c35581090322072c2f140a7a05214b40534113a04640a429685b5009a020c3558001022612f43029025273a3c24081811e822718643099023205214b42da80830d56000c32488dd11c222f446b9787204a18ac34685d12f5e3cd42c38f090206178a040c08103463a4a040c113009a020c04090270a9a1ef47448619041658f439c420b8a9a172400085f68103020478481130106069c2c3858b204a028c2e790d501f6176c000878b20360e1c07c826b23fd069e00190290a8e40bc40388db1006212c3ff880b01fa013404186ab0bc616dc2dc85b3205640b4812954101460eac7d4901b1dda01b47ea4081a05201340018fcf204e068c74981090a8e064446b8801300602047fd91a92b81068e02f80010a9e0232089c04d01061aac0018001024e04bc0988f7d1f52019404b822b02263c243a78fcf204e03548d9883511b606445298e92832301347e7902700021d3c81480830d5604242a3816681ab166c81285b30006148c2a78e930212059c46b88d310022324040836b01aa5702089c12f1efa04c47d480030226148c2a78aaf1d25044e0978f7d02623ea411581272052020c35580032366463487c884910063bb47ea90ff1d26152c81740b7809a020c355800302c6617c9088920809b013405b8f09041e52fc041404d8226408405b8f09041e3f541048fa90446020c0f686ab000601347498041020a0974424880100f604b62a09028809b02dc78482091f52085402b81ed0106000402685c90aa2022c0d38f7d0bee04b43558e310b32168c81286b7205619542de8cd0809b02dc784821500ae020c0008e31204601342f585a301161adc0d38630809b044c81084b5205201a405b8f09041e3f541048fa90446025c10a805703da020c0008e31018a0644954835328ce1adc7fd901520560134148978d117e1fb404481a283230cb435580031c62406c085825d10924674429978d20560d7435b8ffb06a2013480a981105224b12089c0b71e12083c7ea82091f52088c0f680830002044c2d082010322065e8668e928323408c3558003020a0974424884b100206447fd9803032b14d48144191a5261684718864706960d7480d901529fe4382089c0b71e12) (ReplayFast.packedGroup 6 0x161c2ca90210a82185c03d87ff1006214445a808989be1c8c32740798d5640a40098f4b1d2600f4001808900f21ff4401882b11d622d47fc8f7d0122509481040918d563a4c86386510cfe028c0098f4b007a000c0008ed70a9a408ca7f8cfb0d0640b411a9285203d0226749800101223b5cae08e670a9a0eec8118f09014e02247d440918d5640a40098f4b007a000c81085410c2e621203ec0131e9600f400185c70b924094a259022808b61ec03d40178006011400b806100fa3a4c048901b2b8250bc196820a812301f4136807d03960cb47498045002e01840098f4b015a04ac7d4809f02523df40058127204e040c02180030002087481785870b16200481284bd1a023e0414b902b202a16dc0b78fd5024a4cfc816901f046a32da03ec045002e01840098f4b015a04a47be812b1f5208fc8138043000202348e285231faa40a435a87850f1640b480d8eff070e409404883b4802f02940008ffb002e0cb489b833528b6406a00bd0270206004c7a58043015620348ce804500fa0154056812b1f52027c0948f7d002e000c000808d238a148c2a78fd52052408c35a92f50b6a142c113822920fa407c8ef902a80fb01f40e5ce93000609b448840ad808a004c7a580430006072c25e81a3015a3a4c10e902f1222161c3ff9157029e184c101807d00c2157427f420380263d2c0218003008a072c0d180ad1d2640bc3ff9157029e184c488832d043a161cadb807d00c20b1c37682032036082e19891ef2029080e3af80012e6d01f619680a5000201f4a2d9136815b0114000903b015907ce25e94b321a902b681380452052072c0d180131e96010c00180ad0b0e07cc0a78821105220dc472820320561ab43244203897a004c7a58f812fd259b47d486511fda3c447ea822d071e407a0f9d0270396011425e80ad0b0e184c33487850f1640b480d85d316f23bfc2bf95150d46443a056d027204616d402290290396068c08180131e96010c00080ad101a204c8ce88db0bc62f843568fd52056143c1ed878b20fa0e1c80d41cba052011481380131e96010c0018001204a162c0e58e9303e6148c52941f3808a000c0098f4b0086409c81490250b16072c749800124d640ec81141cb8a8e0872022d0272042011429c9028808b409c810800300263d2c81492e3101a209408186172586005c02241bf8c5206ea0d3c0a300263d2c0218003205e08742c390d51f0219440c88fa880fb3a4c7fd800320363a7c6af401180264f64000805b0b3612f42828e3101464e74a4181a7037e01f486a8b790da24834a308010837f1d9ca9b9551036328bc37941a78b363fc20b7c0131e9607e4358816e834b14b481441a38a4612f400081a3034a3b5c81341a58bb6148c00994b104d9068e29180010b2a294c13641a1812a004c7a58003000204a4119916329720dac41688591016528c7ea419180263d2c0fa812b0ffa1ffc41b880b039a004c7a581f5000208bc116902b203e17445079241040505de7d581ea82e73df40b6c0131e9652ec416880b0b1e528a0b5d4bb1ef9047e0098f4b03de04ac0019029023e4b0c7498121204105a600091910b8e004c7a5883b24f605a480d923f070a309a0b4c0131e9604ac111883b039a1944000919102c640b4001810b04ba40a4863902100263d2c095800301b64b0c3578821205622f431482112045058e00183870726406c05b901e824312f402a85532969047e0098f4b044626c481380db020a5e0c42d902b204218a486390230ca214d44a540db8446004c7a5812b1efa036c74981051f46216c41d9021039a044e32890c681b7093400981bb1efa3d2c09580032192408496180d1a5ba208205bc10b2495029e2e085c70d56028c0098f4b000600040528043014e3f5411b885920520dac05b80c9046a08cc80f8f7d0716033c9208137202a406c19880d1015607b40f1841308de484c7498535217e1ff443188bd25e64782068d0152052004c4068809233a218cbc69021097a431c809859527c61cdcbb9940d1d223fea05bd029012a171c0518013000202dc07e81011d26406c0bf923f181a408425e90c7202616549f197730cd102de2e080692342036c8ce86512f1a431c81040a7812a170403480131e96000c000822901fe07e4963825d06d621248c8918d047e52e47be408980263d2c35581f52052020e0098f4b025617040018cd10ca2431c8108081af1a5a84961404d801a00043c587852036092c816404780263d2c0018247047a090c7be8fd51f5207bc5214041b0be4844a904013809a004c81080811efa04bc020902702c64d0ca768e93034e0222020c01300824d0c0408f7d025e004c8109029009a53b47498541014d0106023902301023df40978013204240a402680830d56000c7188803116a010405b93430c4e53b474985410c9a003414788a70e463fac7338c02816f011c8118013009a131430d918880831ffc42880472046004c810804d0106000429185510bd63a4c3a787bd00823c2405b84b309861454812858d2212136205bc0472046003404187bd0bd615440408f7d025e004c810804d1c6202dc3d187a1114e3fec73386f50d261b9461a40b7808e408c2a88e930002013404185eb0e9e3c2407e800d00c6200c42588010ffa02047be86ab000602dc7ea8eed1f5255e476a836b0c52))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7a580191f5207bc7ea80d11e1207b418f90152052174479a90210c2e028c310857301121e8494c8745009e02f402c901b1ff63a7c1978bba81130c7c0008437279210d48ef838508be53d43e1977320363fec15390e513e500660688f0901460004044902b0ba2197412180f9003207b4aa081e70062007c019813d0186030476893b50b3a0c4c21d91df070a27a491440198226409c81480d11e12022481585d10cba3cd4810853900263d2c30b804b0486000405180f90006029c7be8129258620844148863117a22ecbc5902321aa3a0c2c384d70032033444882051faa1ad45c740cd8e6e0dac209831f06224052053c089205619742e880d11e12028c00980012f0204dc0f58205014e4d8c1e29336814f0344784808920565e041028fd5041a19740f581370ba23cd481082430002028c07c8113204e40a402780a70b0e16740668ed1063e3e848ef9152819b14e40098f4b0c2e012c25984c309ae408c45b88d717c1029e0688f092052044c813808920565e041028fd50d6a19742e88f35204214e40098f4b0c2e000cbd78ee30966033481140898226409c0688f092052000c3568089024a08147ea8229021a097442488e1028240840d180a68283043435680030452097442488e10a72029a092c08901a23c242b08113204e047c81486ad0cfe004c7a5937d0b364084310861717321afc3f28ba10e622d32044c0d11e1215840899027023e40a435685b700263d2c00181ed26fa161c2cd90210096185c29c81250bc6235c45b88e1011104960899027205207b42b0811f00263d2c35685b7000604347ea820b1efa19c478c411f9d26042403c411381a23c242b080011c62171c2cc81132056047c0f6937d0186543c74980790046041c082857f20363f543b1934906ae434caa5411f823e197c00080d11e12044c815859920520494b75823726fa3f3c7ea8e9310be4082092c11f00264f8c00080d11e12044c81585990b8e40a42b08f4b232204949be80c32a1e3f3cae28e9300f2007c01190210d26041c0f1857f0c2e2e8480d843b0ec6565ca3c4125823e00040688f09022640ac2cc85c72052028c2b082052a6e3f5411481250afe0504749810500f1050639b836b009e5ca401b832d062a0a349069015061a53840b141258d5e004c7a58003096612f426190212046185c29380cc823f00040688f09022640ac2cc85c72052004c7a580032eea3cd486a857d040a408481184b31faa185c29388c082271664051865d04863e04202803300461b748a480c527e22b02068d02900263d2c00180a501a23f540fc8203002e40ac2e381131f52197486390210c2e047c7be812925d6161c8ad411f8cba05dcbc0411381a23f54101902b00263d2c0fc8017205204ac11180db048e035c412897d023e408442390c710723dba06bc84902d1034681480a300263d2c00180d11d2603f406b90230a6a40bc0928fa903ea216c0c8801702264082092c0d11d26000c81480d7204614d48178803116a1ffc42887fd117a15840e5902b00263d2c32e8211218e408430b84b50496544206bc56101a2072c815823d00020f6c2e88e932052028c00984c301ae3ea432e8e83024a005c0f690ad03ca079cbc0801f027a0c7c0de8c5302810496741823d014618a49f881bd169e367a06bc4c301fa004c7a581f510b6069c0d1902081a340a40098f4b0006000471880d709860484810861703421544865812502de081c7be82151f520344a504215a21a1b5c0518237231e08543bb831f2e39068606b81212042173c05280131e96000481380170b2207b40fa8fa9041621647be81a120563b8c741865d1d5e3fbc44841a1820616dc0d04215a7da028c018801f027e04f43168eb11d050486000903a81af004c06b90210242084206bd0232052035c10e8f7d00263d2c10a821104b3438c815421da052004c7a58003000206ac04580552042188455540d7a04640a40098f4b0006148c10881212042185c06b8f7d03560874815978d117e230c8ab88b52942192c7d480392dfd08760d58d9f21d61884597828f0e463fac59540d7a04612d40098f4b0c2e000c10e8f932a22035ca5c882d106a2144472824ba4da1c64325421d8c2e010c45f88c310a222d426b86750c9108567fc90fb2f1908460098f4b03fe005a105d78121e24f6c874420783560022101c5610396004c7a580432052000c00080ff045207e435792f7002e09742c38121109240848ce978d20461544092416f80263d2c8148e31000204942ca90210c2e165c2c385cf0ac2000c0b7902b193226ac2fd86ab0396080ca4d8fd4840704dc11f90d30d7a06ac10382eb1d29072e74980fd00f105be32880131e96000c314865d1efa3ea41158efa824b173c2fb40ada052004c7a585991cda43549f198790a9a15448108feb1d26185c083901b07763fec73386e5183101e6814902500263d2c749803d000601e4813854700f6200c45a80a78d5a004c7a580030c2a1922048ce932052409c2a380131e96000c01e807b0ffa23ac35685b70d0101e68148e930002171c03c85f90b8e004c7a5803d0006000471885870b3216542cb8f092042150403d821d0ffa07b40fc81f5113a20ac7ea8fa91ff22164aa58f7d06d611fcbbe9371203e104c11a845680f340a40098f4b1d2600f400186ab00f2) (q (ReplayFast.packedGroup 6 0x34622182d70d6e17d2066c2270022409404d80030002043435a9815258e236c064c1ed02ce4e7200ac54f0c5245fa005c0a7203e0dfc11390290022409404d80131e96000c267861700ee3a4c00a8065001601a47be9023018e3c2405680c90b12409c310855114a903260089025096e004c7a5804b0006135c45988b91162209c2b2814f0ca207b40f795791f51031e2c692ea802b0044812809b2052029c80f822706fe01dc74980131e9600540568f0901fe1634c398816815b148c70740158022409404d9029014e407c113837f00ee3a4c0098f4b0c2e133c00a810d01fe042c8138f092036013c95480ab116622f429490230aa243747fd86f90c4229f2055c011204a12dc0098f4b0c2e012c93684d70dca161c1dd8ffa802b0044812809b044e0dfc03b8e93096e004c7a586170096000c8d08817274e209445b91a7108a135c2c3858d1e12013c9be972903da0cb405b92c320360054a338b5f202901de0318541020a454403b40a7a05240ac1268011204a004c7a580010492029c2e59251202a02ac810804b0c2e12dc0568e930382018c2a0810500ee1ff43ff88011162214426b858d1e1202748ef902d196e550c11182250ca23ea47be81eb026e11bc99140ad80263d2c81480ab2042185c8158011204a000c00080ad205a43bc8ef8f09013e163497580c582563ea2056c0131e9602ac810804b2056092400080a70b96494480a824d002240941bc80ad23ba027c04e8fa9042e257c78489270b1a4602056c787203502ae05381972052152c08280131e9600f481582490002029c2e59251202a40a475087ff101602b478481f901563b3c196901b070a4d6a056c7ff22ae1ff44318801020a004c7a5803d00c6092400085cb24a240542238011204a000c04e92931f9e477c6cc91dd065a07b4816898106d6406c5af8cb7061e503400a82232599029e8138001205601e4784809d23be03ea044d0290026148c2968f3f037e408a041ce0f1e1101e60098f4b03f2005a038c00d00021e2c3c2901b22f240b2036c0f3204e3a4c0848063000201c480f823100f201b491f9735202901e6200902680e3409c1c980fa803352dc41a88c725f1004600980d11e1201e40278011003240842cd854f03e5006603881ed0022130c2e7807900323ea4044902b045e004c7a5812b01a23c2481480032586208441588371ff207347be86510afa1664813885d014d01c60688f0900f2013c044902b00323ea481480131e96000c00080c30b32166c81390210a721ab430b864900263d2c095800311be23748ab882b25863fe40f780c4802303447848079009e40a40098f4b0002408c00880c30b0e16642cd902700e24082008c089205640a481180131e9600647d4812b01a23c2400181ed010200448104079811240ac00c8fa901a23c24814856100023a4c03c811f020e409c80d85c70b3202b41dd90230a6a031c0f6986f0105031e0098f4b00063f3c34990210c2e0674bc640c59efa029e9408fd48113029c0688f09018a02fc0098f4b2052166c81086170096166481385390b3a161c04480191f5204ac00180c71ff60324961882911761b9426f40c980263d2c0f78fd5047a004c7a581ef1faa3fec81490210c2e188400086f926d61b946d58d0d051e071c2fe8d96818f029c0688f09018a02fc2cc902723521002062c01301a23c24053859b0c4240840008f4b00323ea409585870b32409c06280c103da035c7ea859d1c6252ac35d80d8818b004c7a590290c2e012c29c8003009e01647498ffb30be1ffc428915709be2a94a9140a78ba2004c7a580191f5204ac0688f092052000c00080a72042033406380c52e5207b40118e932586216c2be88210192194497440cd80263d2c05390210096174400c8fa90256025c0688f092052000c000832d019a008c02780590afa59b47498ffb0ca21cdc031854112963f541ed836b062a4054148830d10ce20043f7985f00f612d481380ad20450336053902102f617440098f4b00323ea409580d11e1240a400180011c62030c0f692c3104220dc06b8fd5019a16046c297b10ca20734064822b045a208c7be901f1d264bbc90940d780263d2c81480191f5204ac00192c3104a088c42e902701ae091c06d40cd8e6e110c0f68fa90026000471885111fb60f6c18a9015260e1f4480f40a781a20044784408980320344784902900263d2c00080cd0112185c05340cd8032034478480131e96000402580a7a042166ca418f512f6d022620980131e9600647d4812b01a23c240018001014e3f54066883b10022094044814f204207b4c43408980020f6c04485d100263d2c00c8fa902560344784902900064b0c0f681131d26617c81385990d7217e2089c0a3009e21549be83130ae24a6488240cd80020f6c04486510826004c7a580191f5204ac0688f09014607440e7822d03da407c8ef8385205a406c85881228113104c2e880191f520344784902900263d2c00180011e6a40840258617014e3f541ed8089221a10142c09023204e161c038c0712ef1029e09581ef293e49ea044c73700263d2c81480d11e12174479a90210c2e012c20980191f5204ac051800300020dac18f90150112053c4108863260e0334187901f051a0a4419691df1ff65dcc89c408981a23c2400081ed0112030c01197ae8113) (ReplayFast.packedGroup 6 0xd4c09b95791f323e7c330404386d6005400590270d62043411480030002010c80d8073231a21248af4073802652ec7a5404786d6005403c8f090036408402d80011c620dfc1bc901f202a519c1a285a509160eda021c0131e9604a40058015204e1ac4086822900060e841308849231a52da00dc019002a01e4784800b204e1ac400890250006010469540198016005481386b1021a004481285bd00263d2c29180192042012c25b85890bc6235c45b97772051006600d90230a46005403c8f090016409c35882290022409404d80131e9600042a790291d26018c02180d50031006e291801500f23c2400590270d6204341148011204a000c00084b9003640848148f791186467442588d701924b6200dc011204a12e40058015204e1ac408685bd0b12178c46b919d1ef100660f6939c802b40a400a90210022409425b80131e96185c005801b1f5201cc04d85bd0452006403b8e93008e08fc310853f001640a43578011000600044608d5320461ef46ad828f20ba4cc2039c011204a026c00a9021001616f4114801900ee3a4c0098f4b0c2e12dc00185230aa22304811401b825607bc32a897d293a3fb200cc0cb002a0064749801b1d26408412680131e96000c81481c10c2e15043108b168037004c7a580152042012c00580030a4601ec40188b520521abca1140198022409400a9021096e002c0098f4b00060064291855120464a34814401980323df4005867f0022004c7a5801b02563ea411f80ad26e607aa00dc0191efa01cc80d90dd1ff6034c06580152042002c1148011204a004c7a58003000201f480a837706f20a4480f902d00364a14735884b013e0274355981b04b901f600c8f7d00e6406c1b580152042002c0098f4b0006028403e902d06fe407c122890d2046022404090288113004c7a581ed03f26254784407d8022409400585bd00263d2c0bf8e6b047e1aac7d481ef17e501ce000837106da0dcc80f9015205a028494240198022409400a902100263d2c00594bb00e63a4c0b68f091c1e004c7a58129002240942de80030a46154400c902280e743e4401918d1092032c1b580131e960054810804b001608a4001800100e601ec8f1852b0a4617242fd86ab014e098200ac00b0452004c7a58003002a01f47be94bb231a43e4424880301120dac065825b08fe4334749808d23c50226005807d1efa004c7a581290112148c00890250b7a08a404d800322c652f4082901b14c63a4a03ec015219a3a4c0558fa9013e08fc03e9028815b027c000836b01f21734816837f06f20c2480f407d820a018c0089025001616f4114809b00060004357807d03be40d2055ce93020a004c7a58063002a0044812800b0b7a08a404d80030caa487c7f6883d106e4964422836b04b6029e23f808d873a4cec80d4089a0520054005822900263d2c3578197008700f475091b524fd00560098f4b03da07e47e78f0880170934008902500263d2c8159029001616ec2d99023204e010c00a8e93007a3a843fe882b0c5205aa00ac24d20560044812800b0b76408c2d990270026154400a90210c52011e0098f4b2052185c1268011204a000c7be81bb02523cfc0638f08808740a4009854b1d26005429f9020802b06fc864400ba05240ac126800b0a963a4c00a902700f202247844015a052002c2a58e93002a43348104015a052002c2a58e93205600448128527204602b4784862902e5002e005902d014e407c113902920560044812809b00263d2c00080151d2600f40828ea101ae1ffc401837106ee202c425901b23f2010c02382431e121ad47d48345204e07bc42d929320410056005902d014e407c814902b049a004481280131e96000405580c3011a0dc41bb901b23f20b6412182471ff63ea40dd812b03de005486490210dca12dc4be926d117620a200ac0131e9640ac005902d0002029c80f80ab018602341bb91f904863ea40f7812b048e3df41139029049a000c81380790d6a2174784824f2042005481140c3a05601a481180650a3d02ae81585d9205209340098f4b000638c408680ff0216409c784901b013a013c0bf92a90486091c9a081bb219a3f847fd86f91e7e4084a3c86e527f6185c595408da056002c81685d9014e407c11390290022409404d80131e96000c00091a1102e232445b880b108a010c784809d009e02ac0f681ef01863ea42c3824301f20e1c80d848104c21aac35a808d204e43142a990232ef24082055c2270022409404d88171016232442280431e12468445b8003258e02dc96c86ab2036409c735855301564082021c22700263d2c00181f900f24e3c05b825b065a406c23f90388017029c80f822720520044812809b00263d2c1bf800b20420334784804301fe01e4068819701af018c06b40d180263d2c0668f0901fe029c80f837f044e40a48158011204a026c0688e9300c614d48d090231f46147a068c5230026002c8109029205609340008055011606ec3148533204503360059021205240ac12680011c62033429180db1d26022481385cb25263f3c2d080d081b700042a38535204e408c2d08200819b029c80f837f044e40a400890250136004c7a580cd1d26018c01e810501af454475040cd80164084053901f06fe40a4815824d002600047188015204601a406690270b964a4c7e785a10aa6))) (q (ReplayFast.packedGroup 6 0x3c24ae08213268e0eec93a941a802b004c7a590290c2e000c0048e930022409425b800f007a148c2a18ffb00163f54000885122ae135c2c3858d1e1257140f68205018a4b0a007c0091d26003c810812d001e4084002800b1faa004481280131e96000c00090290c42185c58b80150b0e163478480170b124b4c81340178b0e1ef41388d5b279a0dea00ac0030026003c3108f4b204240a430b8b17001206f40be8eb30022409400a902b0b7a12dc749803d00163f5426b88b3117622c4403856510ae40bc3288fa9298e3c2200ac00f20420024749800500263d2c00186290c4606f4814861f0c2e150458b400f80123a4c0028001002a409c86780171efa006c784813500263d2c094800d00123a4c0058fd50022000c000902f0ffa20ac8d981752546618c11983d91f52407c81591df23ba010c00c95c1001e301a00dc5a128b1005e00290cf0b9200340098f4b00123a4c01e800b1faa0044812809b0006000411c8629026a498c815836b0b7a005c80f82350fba05fc80d95c1020e34c200bc0050b920034004800b1faa00440009285141e490438789812b821b5c6034015800a002c7ea80151efa08e4026401580060024749854900263d2c01e810900f61ff441588010bb60034002800b1faa0004a5c92a304663ea481585d500da2162004c005024240a40049027002240940098f4b0006408402584b70a72162430b84d7116622e445888b520961cdc147864a8013433481480050aa2002c7ea801100263d2c00190210c2e002400a8f7d035643a479f862126ca3c24569957903ea3ea200ad029204200142a8800124ba3fec04180131e9604a40328011204a12dc025800b1faa026c00b87ed105a005200bc011204a12dc2c680131e96185c025801b09ba04a40058fd500060ab40a880171041006e0098f4b00163f544598017905600567fc8258801300140058fd5001209c48624009800a1544004400580163f54008902500263d2c00190230b76005400d81ed002e00140d590c9204240a431086171f2622fc3dd9157165e4b0c01c8127242500168118e93032a004c7a5803d002e006c0f68011204a408c25c806900163f5404d80031c620014bc388791e12231c8ab8205100e3ea403f96e50256041c3f6814d20360aac9a38ffb00b24aa200bc01700163f5400a90230a46087429840178036002c7ea81ed002e3c248138015008a04240204045802240948119787118e201c00d800b1faa07b400b8f09002a004c7a580032dca01069408e9280370054811800b1faa004481280131e96000c0209027003643a47498531007a0424022401b8082409c0058fd5002a08e48118011204a000471886ab003606ac0338f090206162cc3585230439006e02090270022409481185bb1d2614c400d4041802a408c0058fd5002240940098f4b0006010435586b9205240ac023804f03563a4c02485351e125e1c7e788c3204222d4a11404f802240940098f4b00065bfc9ec93651f521954210404780163f5402086b90002005411c804714520a02023c183002901060058fd5002a004481290230972004c7a58003000243a4749803d2052012429a8f092f0e21e47e788c310a2408445a97790c2e161c32595c506f5006e0058fd5002240940098f4b000600f4084804100f6408440388db0bc6161c2c58f031e11005600a8f7d00224094811801b2f0e14cc81440198002027c8ef800b1faa004471887370031006e0098f4b0252004481284b90b76002c7ea8003000238c445f88c3119643e42b39889296e4a8cc31873707b240ac7d4901f013e477c00cc9810d1250242158497278d00560098f4b1efa004481290230b76000c2c380152042163478480191d2614ac02592f91186231c87c88071eca52e200cc0131e9604a400890250b76002c7ea8003009e4df477c81ed1f5240a41158527258605c441040159efa005481385872046002c7ea800100323c2400d8e930aa618c4021c6b92d75006e00890250006012481440199efa00548138011204a408c2dd800b1faa004c7a580031c623f3c1028fa90456006480d90cd1d2600f408390290a6a01ec0b887fc80333f3c02d92a9268d00562c380131e9604a40089025204612e4034800b1faa026c00180010b161624784902100b63c0ca418ef903da3ea41158015021e406c1a28353205240547fd90fd05224b5200ac22b00263d2c094902300163f540089025002a20b48c688391f1a07341b58655205608f491e85d9205a0dcc1bc901b068a405200ac22b00263d2c00194b88017005403c8f090032002c0318d2a8017002c00a90270d62043400890250b7a08a404d80131e96000c02191a1102e4b1c8d381ed03de3ea403e801500364084813810d0022409400585bd0452026c0098f4b000612ec02390091ef9011e000801500f23c2400d902100b60304196809d026e55e49b8803716fa104c215828d23c24052021c01500f23c2400d902100b6006404e800b0cfe004c0008e3106d6010c7be807300fa01dc8168373008e406a03ec015204e408c0d28011204a12e48ce80151ef2409a03bc4bb256a175c38280f90c4e1e94c3a81870e0e4a6414c83ce80e7005403c8f090036408402d809d0016409c358810d045219fc00880131e96000c000884904ba09840f681ef074203047d4901b068a) (q (ReplayFast.packedGroup 6 0x308a004c3b3189e0b0455498070e72401c2088409001200349bb400981b23184734931e8007243c9aa80030012304c4d6800e801300343d480092cba530c29d86cf12c60e44272800b0c120024001890f26aa534448c400ba5c220fa004c00b121e4d540048003002226b448c4011aa2a1ea400886090d4200541d98013002e563200ac02517720052008c76b312e1a843e087dd0de6004436a96f30049005600a82ff05f63a3a00bc7e32f6a0e4423496b6802b3a9417e900a80230ecc64e930b091e399a005c003121e4d54006951500125c7c3a68fe730621d9c27a84f109ca2724367837d001600446ce8d851231004e73385b104c60e1c25093c480230d14012801280171d9cb8f874d30621b3c1be93552a2a00441b38f6b0702002c009cc13001f19e460f400b9cce002c3b5800f0fc6476c20884090d3e3b02007c7d7132e11cc99e400b9cce098c2508996801300340058009001e153c2788013035e2a2c37987c128660362009c009001e154c005951500060c9c07180e5081a104416f87830e75003e0048003001e1044005890f26aa000c7f386f9135a5ca43e48009036e06d410f848c801f002c4d686f50012003c0d78a8b0aa2006a007c00b0df226b44878fe72e52000c9aa87c90f821bd436a87a1001254540099175257e005c24f800f002a051c00c400f803e0ca4a9a800e803326445df4017881a005c1da83852665005e23484ac80271b54369935501c6039408e811b02320c942bf97291cf605940a38ea313223172007d31328fa544c9b2982e8013002c0048085001e1be4379854f22e228ba007c009010a002c48793552a2a000c3b397290026258c05d80170dea194c3cf86d302fa6234bd1857f0aa23c6c00740178006002c00989630ece1f243e08009010a54542a784e5290e021c00b8f312d6648c48dd84b08027002c48787672e520024043808526aa545400187a924ca004c2a9854f09ca1ba400c870d05be0e4441f86090b06011c1d88044808f5b849ef40198016002404280130a9e154c3b392652a2a445c4879729010e000c00c80472b260b7476e40478ece4d541748cbb2f6a03dc1d89243008b313c80390531e2e41542c5901080332c9c17340138dea530c36a80128013002c00480190dea1be4a6186d50f825aacb7987d680330024944800b121e4d54a8a80030aa613d4193811b0232004488b80190f8250d43638c4f20aa401c81b83331e2d00663798ebb052a004ea8182e680231d34a3a4009a512002c48793552a2a000c4b18009017600448ba83270dea3f9c4d6805100260064c088af31872307c5e28bd50eda05245e0911f132100661d98015ad020362009c147000e0bc47a440118176038c072811d02361e0cc0880111826153cadb8f1a801701ac4b180530026021c00a86ef0016028407380e901d6627c4b381b30e9a3bcc07487e30e76265c3dc400b802a1bbc37684e50a9e004c043800b00d6258c00189c92aa20a5c00c875700860ecc00b9593072a3b72021cb4f2b19006600c801509e2004c2a9801a80834cb406c401b96fe036200cc06b002a004c27784e5001655444e482990a9e258c00180191752542c5bc4019802e3cf43e99592802f0ecc14784090176313c004870120a100560098087001601ac4b180530f523fac00b8a2f189a00548bb86f10f821f2431d82bf21ea0a6400c8ce90f0617e40798555003622ac1c990d70c4e0ff4450401b9db63cc492b84ac8033175c2e68554802f014c035802d0142259c3a68767142a3bccbe583df0f4245044c287b8802b3fac0098087001601ac4b180530f5228bc62691770de21f0431d87d5057e1a9c86b84068027002c029917501ba28bc00986f1135a1f0408e92b10d8e0362009c00b00a645d406e8a2f22ee039407080e3256201ac4b180030a9e13bc27884e513920a6414b962d002a4a243d4969117ea1e0c68e873b0e1210340088012802b13c4005805322ea0374272962d13920a5c14c84ef0a9e28bc8bb80e501c2038c958928900d6258c00187a908225a445fa87831a3a004438480138176238c1f68f5880171ea4005854f0dda5182008c0090dfe2e8a005c06b1fd6002c0be8033006200ac56a89632d66347406c400f8e3e304a005c06b001651047f5803312c6014c001928922ea039408e93a30ece16bc2bf9289051e02ec0048f1b18260b4466b400b8c1a00cc015803100d6014c001800b0a2e003c0c4929f120e0ff41248011010e3a32008cfeb2512443c208803129ba122422c93a2801f000c007817d0819003e005851724ae183401580030c5a1aa4204840d27461f8c21f92bd010e4aec256400b8062014c2aa811d22ea05f494740059fee4a7a001ce7727f20362000c003000240aa001c01520420014007854d204e004481280130b163c2402d858700163f5477c8fa900123a4c0848655012100060058fd50026161c00a9021000a003c2a69027002240942c58f0900b6000c0048e9302123be47d4800d0b66000411e85d501f218a41b580b08027000c0048e93001e148c0098f4b007a001400a90210a9a409c084807b100e236c00890250b6640a40058fd50bc61ab4815823d00e10056814800f0a46004c7a580091d2600f4002800b1faa004481280031c6212dc30b819f204e17242a18ffb002a1ffc817807f03aa) (ReplayFast.packedGroup 6 0x343a6800517ae0f241e287a1011a1d9c7b6928b0dee4f3404483ff093e441c0a64089801a2d72002c74d0c021f0404493430fd21aec31584bb000902263e0874d01124a7c96584a502d102263d587c122060f1c017920301861f041e483c50f4202343a687ab050a0224089820f02d603cc0c5823d0476448c1fd851d2909044e1e3802f24060a1406187c1078a02343a686011ab23ccc0b381131df205ae1448c5f01c60532044c3c7005e480c14287c1078a02343a686010f560222061c3c9078e1d342518169018600da044cf6b20c61fac0448f3302cd05a6b90881c81870f1c01784a324060a1406183c92686139c9458bc2811b180404683c707924f647f181690146340401b84c330563dc20b4c08d0f420f1c1e48fe30ec61d3430087ab0eaa1d6c0508037268612ec7ed87cd0c55046e3ab8a3d0eb502e600e87630e9a610c05c90b72bfe095408d8cac82cf569caf0965e81173cfca47808a811b02349ec41518da2009a057c0372cd20582046c08d2a8e1b443b1874d0c021eac0578d2f1f2e4132046c1572686000e30681890c5a1a5c001403383120f24018808d1cf1000e0a8801f0062000c01982e302c900ce019815100060594276869302ce28740b141678d263ce4b02403382a20624bd1854d0c1a206c00181650f56059c0c497a30c1a00cc1e4803108d20ff4baa97fd220e3e9a019c60d031200cc00f802b0062599c1fb848f2929059e0c480310c1a206c1e48167143a02320b3c7ab050a599c0c4860d103600c4bd183c907fa5254baa8fa682c7094c90b415182a2000c0b28163003e00cc82d83c917e214020b1c01f006213dc1624151800600cc0a8914d0f560624bd1946f02c618341e4958507fa05a40c483c90f565e8c306946f2b0a007c047873927f23ce40b34169892247a49fc828482cf059c0698725185619dc5a9416795ae2d1a0b1c60d07925614a2041518f52000c0c483c902ca13dc6d28bb0800700cc015803102ba054400181630f521bb4b3341638062007c16280038312483c0158031003e4934001980682a318341e485031472416a0a7d79f2df9053689183648283031c27880d8826f30cc84b80430efa3b7203ac26500e904d670387ca825b0594944922b1cf504ae36b860b0c024f648c5981d1dd64a5c94c83ce824b5cec0924129827255a2093d1df095904965158620811302241029072824759d42bf40ab943a002e58880ab00162c3208fc4f726a102ae08f8b11051e1d7c368828f0e5e1c6c05591c1161d047e01c8b10823b220c1a195d080171cac00540ab801628743988b20801724dc08f800b15ce19d43378aed04d22baa005c93720ca047c09087df00220474577893715da19dc3358acd15d60cac54a860315c22b740058f2707822bc436583d5112a2414055412195e60474635411f95d2047c06c411d823a25d408e8ae9023f40f43368aea823b03645768c730cea2b9a027d89f009d022611b8088801f0be400740b7844e02da08dc7632a3d04662788bfc822708ec319410f8e9235d2086c7ab147d035e3f480d682175224a714109919e497a081c92f1121040605093dc81ff13c49c940fb8fd24c5207bc76320d9039e368934e81b71f8c64640d781c22f42069c0d31802036433a860117f658f499840d5a25e0362053cff323de515a042c08517f619bc33a8bff207a3002042d331010a300406c866b09ee4ee45ff4085814e4cc44a980852a4a2d22053c0a71802034e4ca9064814f1aac0698c092662054c053828e81a754a460040d18c021fa49ec86c31fc640fc885862c819b4f6406c40cba5fa0362064c15310d1031e9a180d8802b585c00a86da80271dd4bae8012802b0a3c06c80150bc1031630193e513e224a410493d28187180476340c1a1ee518a058c0b1056a0e9c19f80c103fe0f5a060d13d115207f4a5640b1856a21c44398883115a2c4c1eb404b856a1b2c1e08305238e4ecc230888510fe012c43988fd2356549c796873d0e824b9c08081f50b1a0dfc2df822d234502b6c5682e081574e144a39702809f013c39a40a780122ea43d486d10ebe4d449aa958b00f235548f7969117ea3e3c2778c0481232fa450e87311a2d023620883f88113081469f40859c3a02147ee827f1d0902163488a2930421f8407b80f5010a59840d69414810b03d4348982104ee39d484e408381e22a1200bc4f126a100562788fea8023005c0088b0318e6005406c40818fc63ff2023c0470d35005e57d801715fa19d44ba8b0080ff2edc5d38563172901f6a138b3e80f70174c004079ae021bca03bd14b23de5462039cb252faa2b6a038caa91c41002e57a800a80db1f2c3ce842e80d31814a164067926a38b2032c75f14d5016679f8e7a80271f8c3d4877508d6004c7ef404f8da206e415d82bd314215ec01b404d87fe09f2024c7e92711011e2f7913e808b1d7ca528fea8037063409c90608033015c098820902c100061688000802f24e433990651601005649c906480271d7ca2b908b210d00463938ade801f041ca06803f2449002e57b8b03055e2bba004c009300e1ce45e78039081200e414782c107661cc43918bdf054e401c0058aef0c7e33cc631400b8e461cc414782c1200e002c44082c1200e002c8978c630cda19e461193cf1821002e1608693168219ec3388c6327ea)))) (q (q (ReplayFast.packedGroup 6 0x1401280ad0c024edca84805702ae02bc45391ed01b9015e897897500b901463a6802f225e25d4011876329aa59a43d58005004a02b4300805100ae4edca8480e9006e055c02ed3192b4e5ee202bc0230ec600bca6a912f0f56001401280ad12ea1d34300805d00ae187a02ec15f02ae006402680ae80af01443a6802f225e25d4011876329aa59a43d58005004a02b401680b901ce4ce4aa3813d079e554418c92a680a300bc3d586011ece054cad592d6805f008c02b918b00a2001401687ab004a02b43a6802f140a1b5c3ba920d006e1d8c9c38133025600dc3d5805d15a9015e3a68023005e28143d58005004a02b4300915500fa4d0c9ec805702b901f601291550e9a008c0178a0500a200143d580ad011e1d8c01681512a8e5fd403e80370272188494e87cb291a1a9c3e687550afa13dc998407d8f56008c3a6860100ae1882017c005004a008c3d5808f0ec600b43a68601268600bc8aa80570f960544aa383cf00461d8c0169547253a04e4a4687cd0eae4cc41a0951480af43d436f80f6805f4d0c1cb8051005e1eac0028023004a02b4047876312ea00b43a687753092112c8c593870dae48341818341068a00dc094813d252e015c02ed41903e6518202bc40f050a022c0c9895f01562b443fd8ace80a300940478023005a001430087ab0042007c1e787a523160542017c7ab2152008a012c02306363fcc3b18975005a00143a686010f5600949bd8b090bba1ca487a95fd063a3cec790941925421f440179448804b008c012802d011e3fcc8898026805f0c6cabc93c908660f3423b818c804b1eac3008023181643d4012950924d25e7a012c023063600b43a686010c3a186c99491212c1a1e8425e81b88047023c00ec28f000a18043d5801d225e008c6448d572b56418c87a8a88804700748978975005a00143008025081e008caed9517005e177c47c809d0c3a458487f80439f123aac0cd9080805f1da405f85ab271a139c2c2402380460074017804312ea00b430087ab22fa17cc8219397139a3d9c0ab88a72292139c216945c808725d40168601005e0b5486c862a805f00744ba9631225e00143008769017e363c2d54025805a51dc39c4023803a44bc4ba802d0e9a1eac01780eb127e297cb3489db15462b2c4f0957528ee426cb06909f157e29dc2688d08803b25d4498801d004625d401294192c0900960168601004200c401a83cb0c3a3f643fa8ef0804725d48aa9628803b25d4016874d004a1f8c5eb85f3000a18043a680250fc62f5c01680a1225623e40448021003e0f3c9a687ab12ea007420685df1f8641fc7ab807f022601f200ec7a50fc64f1c011801d00421d3402f805d00ae0144a86835f0dc20ebc9228042814300940028be2811300142068088813f0c74607843281131d3401287e317ae25d401680050c021eac5b293c722563d1447c8089013e1d9c84a40898bbe17cc258989b1f8641fc05080891e3d027e3a68b2924762f1a012c975005a0014207828502c60284002840f12ea0a140b180f3004a027c01686010f561da422a80bd029a058401b81e92732188487a94811db250720a6c4552dfe25d40b182850c021eac0188131027a4e6431087a50dc205340ee8f410d425e7c3829101202607247d3414d9122079c1209100817b115404f8975253202f40f09628817b1eac30087a50fea28bc013402592ea00b43008021003e008c050876909f2009405e85af2bfa347c9274113828a513464140f392ea5424b1440a18be6177c7f4402d800a028462c802c809b47ec1b4402d92ea0134391802d0142001497e96312c0a4f64a218157031a3e42026c02d268613c497e804d1b1a19d438d8dc2805b02840028f39245900ae016802b015d0286050934281d300d406ec7630dbe03a2050d3d902aa1eac3a680dd1fb61d8c27186011d9244bc97e80a121da196418c920d02361f3c5be915481431d8c002809f0142028c67b9153038a1f34bdc40e98632046a06ed12f25fa32bc4ba89ae818700dc94c983a800b023c046800525fa25d465780392c6100160029330813b5e7c03e907e800b1d9c9a180050e9a1804aa38a390dda34bc07f408f811e1f043db408f8e9a1eac18b400380060582044c1f100fd00169a18fe3078e0f24002809d006e4a2c2719330809b190c6e340059fc600141e483c7078a02343a68601011247449ec8b33156e058490180dd01d2013418040898c023f8c1e383c901e600dc25d862f07ca0fc404683c50112138c2f9982b0186044ca71808f1d3e1a5406941138c023f8c1e383c901e600dc25d862f07ca0fc404683c50112138c2f9982b0186538c52786951cce034a079c0c3011a0f141e383c901123f8c002874d23d603cc4ed89e481e703a406e808d0e9a18040c1881b142a0ee43f194da81870f24006928a81131d34300876900d2233c4968f6a800b3f8c00240258e9a18043b480bd0ad201747b5400592ea0f1c0068025240655840028025078e003490195db011a18043d5808907920f1c3d087d50fb21e0c977851c811302243b383c7078a02348918025001a480caed823d247a49e40fb4089804a00343a6800517ae0f140469843050a41d41438ab5224649e45e34025801a2d7489d8089078e0f2400680370e9a00145eb83e3093e439ca7194d7004a30c433a8c128113) (q (ReplayFast.packedGroup 6 0x26402789bf0062292c08e887106860cf2027ca0300420a3c04980571496022408e889501ee21a451d804f0cde2902044c021012e02648898a1b013a4d5202bc723004100c604a809901d10086010808b00ae00c43388088806319dc02b402180ae023c01080310cee272a018c02100ae023c33d89751385008602b80210062095c4d28057207a19c44ce402180420aa415782b10cb627bc75d871f0835008602b809100ae19dc0108015207a030a048c3a7012a02649e18873115a121c438888303f60f5a02bc08f00ae008404a809912aa02444b78959015e257405c8951055e0cdc438888307ae0524499975301b102e6010808b12ca023c4aa83a312a102be010895901162594047895512a20efc04a809907460abc167409192ea0084048897312ee02bc9fa89690e4a1c744bd88af08350246010866b12ed023e02b808f01b2024401080c30172031c4b9866d12dd031e338867b14f5030e4f3867112b102e604980570d1e19fc3ef80910f4e008405c80c308763a6422986350e4e1b12061c9610ce2289a05cc0570042022c04b809b2a5a02e444c814311d218742ff865712e629040fd814508322504ba98a0a8123031c33b80570fbe40f406380c3012210ec06c8bd72a71031e06180570042258481e87df087625dc06c8bd7015d030e010841322a902f681e80d8815b287c0278a6c813b0aa49d940578042260c04e86770cf619f45588a8d1a0a29d2010c02100ae0276550866f14ea19b45468c7325fa297455e4057a07a008455880bd0042015c50b809d27ee28c2050c15b01b10276045802114a227ec05089d51562025c04c952d01724ecc4498143055222a4990809c8143008455880bd0042025c04c89fb014228c49d982af13650286010832d1562130404e4057804227ec0108ab10126015c4ea80a11462036433a866b14ea2a8405f93e126de076c0af815701850286010808b14a2131c04e40578042022c52880950132028406e88848043022c073802100ae0cac056953b152502b6010832b0cd619bc53440578042076c03f80290c1e10f43d380930fbe1f2c3a380d90c06015ca184035813221bc9e14031812a0264056402180fe1e9c049809701321f7c0109675006200d451b93ef2776132c0668fb9018e54cc9bc80cf1f2a51c4773809701321d0c7ff905f1f6e3ebc3588a47074e272a063c47b018d03363a89040818f024c07c83d9012e02647738fb1247a044408a83e907ce242a01ac02100fe00c401a8ee72cea1a8479a80c6806b59d43ef87a7012e025485a90410ea61d44a9e82492fca49440bd80b51dca3bd431187152a7e3bba018c0210fbe01fc3d3803120821d449f7953d0d125f92018c0310fbe1e9c06c8c9f0f9500c601080cd01b200c432e834902624f62018d6750f4e024c04a8099146e4fbc9dd82410e8611f4a6f93e903b23c3c1f08ee9024656ac8358782804301fc08980cd025201fc3ef8093012e026c04c8fb5208244641c58021006200d4095818523ee0362095c09b012e02647da807f0252446414b8fa5054a42d47d687df2082044c3d387d321723f34a55905f1f363eec1768fcb0d5e2692094c07f02261f7c3d3809701360264a9e81291f6a3f1c85a904122b242e488f8fad052e52ac82f8fa51f363eec1768481132504a603f8113019b082406641138fbe1e9c04d809501323c4c1499041022628dca9e94f32172447c7954113812a026c04c8f1305264464018814e81ef286ca9689dc81e719bc53d40e78126419206ec873278502b69e196db2959022e79c80dd1306022c33d8a8c811703744c1811313aa03dc564808b01ce2af43d480f3012e026c04a809911a227ec518984f112e21cc47e80ad067a33643a0411381ce2af43d480f3147e022a073c0f301ee2b24045811313aa039c0868a8c82274ebc4848875022626ca079c0f7159203744c1808b0fd21f244fd867b0cfa2a3453a8bd7212227540798abc8227025404c919681ef27ec06e89830226275404a8099025203dc21c8a312a5a225c43995270cf62af454680ad1886227a094c7610cfa29d207bc0f721a2022a07bc7ab01ed044e04594e701ef2a34073c0dd0cf6260a06ec0e7011603745648fd30f36539c54686790cda29d455092ff277d03764fd80dd02262af49d78909113654b407b411381ce532404540e781ba27540738ac9136627ec04a8099055e044c436833c8227025c8d5984f01ef118c51840f3812a02649d793d72a4d039e07389b281d3549cafd887081cf022c2bc872715790376996808a81432eb44d9408b8116028479c80bd8cd62a8205cd3cb2a5902be33b867512d502860458f39014219dc4c140ad812a0264a938abd0cfa13dc53a40a193f652a4518952d112e23f443980950132028455e9527275e27545648485013902864a9809d8cea29d2045cf3915610226520903d148d01fe00c80d880fb110c2228b671ad90176a1f87630011015e9db929880a31ecc004402f87fe4512016c011239602aa012c4bb2c19008e33a8b24803300b4002874d0f5625d40118763004a02b4017912f29aa014402b96ff003253ec05c80bf068a039cc248a250235006602b874d005e44bc4ba80230ec65354b3487ab000a0094056860102be055c00c80af114e0c64a0e40578e9a00bc897897500461d8ca6a96690f56) (ReplayFast.packedGroup 6 0x2c54024814300e6221443f888310e646ac046800b0872022c6678af900ba500c040408d8f52007458a87e927d600441e0841300022cfc00e8b1515f2553c796984f2e060cf41cb844703ea2e1456d4073855200440168011011a1ea41548001003a2c5421c8ccf011e1bbc37583d12ba20ef4585845d1502043cb4c90df052e2e14be5812123e201cc732408f803a234458a408d80921ea400e8b150ece42ec086814680930aa4008956f003a2c54024843f0ece1ea400e90d11629022e00e9473162901263d482a9003a2c5457c8049001610e4667805d217609dc3778081014a4d0cb8d4081803a2c5413b8871067e0e5c040404995f221c40008b3f05523cb41d28af2800301248db800116761d7c045804900022cec27b817916624654024c0011676007458a804912a62c92024c00116761d7c024408b80922c9202bc953264900060008adb00ae02340008adb20d2022a000c01d162a0004c19808d8e2e02ea000c00101761c7c579400180022be404680ab003a2c543f1894f0dae1dd47ef87d7088e023c95d925b0ba2343a047c01104e615ac0904001881a007458a87e3129e1d8c0008fdf2062036a000c01d162a1f8c3b19843165e2c2c4a780bb0cf22c9454b826504e64fc4000408d803a2c543f184630e2e2a4405d408b8ce22cc2024c01d162a19f433a867915b62ce40248b2e805b471c055400182421034000948b05420b9a00ec02d167e00440458b3b011a007457c8abb074e02c42058adb163e002a00ec01d16621da4336866b165e2ce43a68f7e811b0074675408b81162c9400e8b310cda31cc597408b803a011e3378b30805b0074675801d16624654045802d088e0074598804716761c5c05d866b29de60da023c08b005a36d400e8b31011a1d844a784f70cd6011c59c402d81560074598801107862be41d384830cda22a4597913d005a471c0a182a916ea2aea045c01d1662022c046c66d165d022e00e8b31011619ac59c408b8f56022c21e8761250d022e8cc801d803a002c81e8d572649007600e8b3b207a2ce400880bd0116050c8e5887f2356008c209801109ee031459f95090032070cc278af8811740f459c93e509ee008a00ed03d1672008c00880bd011602ac301903d264a358435093bf29d62cfc303801d15f1022e3d5903d264a27dc6538c930fa25d9a02ecadb00af19f4592404f8cfa2b6a01bc679165d00d664a8b6d015230fa018cbd702ca02fcb8d4021804200e40478737004200d4391871b08361b5c01889d3006e4d5403c80a6806f00c4010871b08361c8c01a808f1fe6273a018c02100621c6c20d808f08fe1ecc01b805d266100de0108031009e025404c93c310e200dc08e8986809f262c01bc731004100d601080350e62263a01ac0351116023c0108031006e1ebc1ee82cb203a1c6c20d403793b2026404b93b3055200849aa80ac806b022c01a886f0062025404c93c3136d00d601b88932a5a00d489e808f009e26f402b95d1011a27fa02bc8932a5a00dc01082a926aa026c159898e809f224c4378021012a0264a9380910686026a01bc035227a21bc04a80990116013c04e803705520f5c0a193e5067a024a01bc09d009e022c010803510de025404c93550d2600dc02b95270127270433789c6806f10f4047809327ca076c307815f02ae4a647ad8036813b013c0458021006a21bc04a8099013a4d540619527138219bc4e38675207a272a04ed13d10de0aa414d95d12c0e02444dd404f811600d4027809d09ee0b0204ec035227a013c15492fb07ad013e04e83bf00424d540278021015b1c8c508409d811600c40108035227a11fc3d983d302862dd4004408b803200d202bca6d0cde2a6201ac893011e024c05780350116298404e8a2300ae0324541408b815e022c33680bd00ae2a62045c66d006a224c04780930f521b4405681532ab6022a056c6e3011e277c532952d0159022e06480c1011500d606780c70552034c01a80cc81a721bc01880950132270c19b83a31331033e4378031012a030c06789c313362662067c0c310de00c404a8099019a549c4cd8986819b27044db866d138e224c047952d0cf626f46f68954818f4d540104035812a00d401840c390de00c404a80992786273a057c67901b240f4079408f851e0082018c0210e461cc44d380210e621cbc38d841b130e0a3c01880970132030ca8a82a92766008414786d700f25454069810b131e55f408d922f23dd00c60188021013202bc047878f0f221ebc3d6841b0d4256343f194a90fb23f7c3b589ff088e2054509408f804200c4391808f012e026439887b5134e261c39793550f52030c06982a9002e4ecc4cc898f0c6e10e486889a48187008405cc75f051d02be8478030813b54b44f1409b93de54b4516408b9126022c04e952d013502764498a232a5a022a04dc66d144d023e48b8893006200840278723011e026ca3b87e3065a274c21f8ab913de54b45168463063601b204dc903013602643a0897f0f261e543b588e71126025c04d80990fc61f543eb867f088e118c32b841f312e289a048c09501320cf2047c0210e46023c4e789bb26aa245c89e82a92ba226da047c0210e46245c437809501320cec19e83a505524d544d3408b93c619b44f3408982ca1eacbfa404f80720082018c021007227745018021012a))) (q (q (ReplayFast.packedGroup 6 0x11401b807900ed00c600587e308c61f5c49587a9087200dc08180651ec5007e8f7811a80373b84602400b8fc60adc00f94e900721c8c00d800b006e00c4137804f008e050c02492fd1635011e027813b0c4100c601b800b0036007c018802908822ab40238219229204fc06c90c129a9011e01b800b0882006c00f803100522ab4023804b02b6013e00d80d88097002c9b496b08093339c84c8ca4808f002c00d815701b100c600f80390016110401b87b30fc61d7494d8761217a446c52484ab026e10340718273223a02d40ac821f026206a46818463125601b43529187006218bc3a8877523b2133495a85a6808b1f642ec87d6803f01fc00dc00b1b5a002ca74801f0036494a00fc7e308da486403a401b8fc609dc2208057131203c44fa400b809e006c005849b0195002e00d800b0e761df49f980370d2626bc02482c08037002c02e8037009e1f8c023804b0ef61df400f8451008a17ac00d40458e4618d200dd23701f5002e01b80450936002c6d9804f1ec2347434b96b31066398c00d405d806e27e40224057870e4ffa027c00b0f66009a005c0470936007c023846b006e012c3ba804f0872118c49591110d3a002a027c01f008e114401b87231236526431a404ba4a6011a024c43f08d2360406b80f9142a0d5477e401f887e00dc3f18723003e18d2023c037008b1c8c5d240378d4252a43f1828f008e03843088037051e01146cd804729d209cc070888d08821d8c95e80b3009a01f2023cd9b111a425a022c723006e1f8c14794a9207a1f6423686112c0100de05e93552bfe00dca3b87e327c64ee43779389300100de9aa80370f521f8c53586ef277100de3f1912f02125d648954031887a3e82010c22706e202dc4258020805b0364547906480170794af3800a8043008492c40258f16391a00ec725002f005c00e802d008a00c40a08024806300c421d8767006e3fdc064828e80630114018815302822e1c33d80191aa100c60188045004a4d54154804b00720124443891d0e621ed40238c208093574465f4045943a01249aa835b051e1cc438d8045184900b600b801d00fe1c8c01640478c6e006460a4037a8ee4cc414787230e364c146dd401f97ae2c1a00eca1d1ac6005c0238aa30ece1ea400e8443250e054cb18401d8232361a00bca1d006e005c00f8aa31ac6013c02e808100ae0074abe8f5d08ee11d48578ac7277902063688feb1dc213c448c405d80ba007600e80ba80e70b34850405d954655f43ba877f0f02015c99687e108ee1f4c8578a852779015e6dc80292c4d013e50e8008803f00dc50e801f00931cc4042401f8766002401c828f26aa4d440858ba9081213bc4328b79003d005e50e80310092002400b9355002e31b46898d3d074e58942058dc10da2338c5fb8918802f0aa400b8c6d1a2634f48e383a7110a102c4398dc121420c0c6149457009d005e00b87311779005e00b873117cd012e22d8140802f0aa45f791c7110a1fdc439840b06720cfc18180a5053e176c2c980171a7634a43af8a86802f471c89e88a9295a54bc3598039002e2b0c7618ce4809328740188d6318aa348467f83a700920aa4a9780391995012650e8d6326aa4cc201bc031143a00dc6b1933100922e1c33d8d51023e2e0a024d3310f521f8c22080b90f9500de01b8049051e1cc438d8013184901263d48c6d185201240258d130aae3704009804f8e3e02ea025caa7183623da024cc2918da0e945518ced003a0dd405d801308d655f46e08d83069e02a46898ba716ca00a42bb840c806f00dc023cc290e4e36f201bc723051e1c6c6dd87e30eea4074c1c87d70a32118c85a4031943a32a43988bca805b2a6c83240259a9619d46ae40238986028c2a685952026008c02f80251e8e29e4a8a40238b2a5d1a00fc01f2106416200fc7850f0e415200ec71f1851004681e8dc68017079c0f2801f013d00060008b390046000400e8b1500ae2cec3938af2800300b4592804f000200b4592801d162a1fa40058047255a00dc30180111fa2186a008c01115f2000459f81c303b602acaa7984f112e21ccafb8af2801700c400581431676007458a802d164a000459f8011129e011c301856d0e2601240e181db01561b9c57c92bd13462e12024ce6f008f00b46754031805a2cbc33c8b24801700b4592800b003200da005c01d162a110413b82190386000459f8b3b005a2c940088af90dce002c8068cea805b0084016801d162a000459f8011129a00c40238af900ba2cec0248b1f0095017600e8b15292e00c2024c011003a2c54000802d0062011c57c8b3f15762c7c1eb80ab2a9e221443f83c110e646ac79693a9082d011e13b84410fd23d9c3b490b3017e428c82183ad095e368475f8fc8806340f48cc402d803a2c5402e8031028600b43b48049028e011c3d5808f0015012605f9680808f00441e0801d162a1fa402e843f005a42cc018814300022cfc0248b3b0552051c899861e805b0aa4008807311fe221c016807311fe221c018801d162a01741548011008e051c086834d150257445854047964a00c40a1801d162a09dc806804680630aa4008803112b601ca018c01d162a017421f87e917ae2cbc8cf843f0fd209dc018904280e7012459d8001167e0aa4a2884cf164a13549a18b2e80bb0124160404b809602aa024c2a9003a) (ReplayFast.packedGroup 6 0x381417d8c350dca620c7044007801e00e43e387c5004236240034021b102003a003c00f1c1e003c0128035036a06bc01f805d0f8e087c02080070042019a003c0391c02381419a80068083012c00787a90f4e1eac3cd8c7718ce052c2698e0900aa4a443174035807e0174012800f00721ea43e387a70f561f143428f3f00b20da40a3803500ad00fe0128dff001d00f601c8e4b1c7a120470d403b801e021c01281af00721f1c3df87a7239e62440934035801e1eac0da8164804b019401c8e35004a003c3d487990f4e01cc2a8806f00e600341c8806d215d003ec2a80790f521e9c007980680431ea43d387ab00ed003e01c80211bb6003c71d854900961bec3c28e3f0e1638dc2ac8549007200ec70f8ed30b6a491a010c6fb001e00843c3878b1cba1c2c72785370096156401a803b80c23a6a01ac2ff0072622c3d487c70f4e1f14715803f1cc239547438df906d20cd4a348aa88043003c3c58de4801f01cc00798570ab5003e039852300e2153404880930042379c00780351cad003e01c8e3d1c5a1ea43e387ab0f8a12f47438595202601d45ec83691bf61a4c007403580e600846f380391c7a01c4716803f0a9a01f4728402180e6153401c808d006a0104010805b020a022c709402180e200ec039854d30b21ea43d58041138a00d404680910126148c0068021007e023c03e8803109639fc0f681170f5658b4107818f1c2e21dcbc18e491b32394a010c10703da045c031854d0126148c00687ab1c4e16ec03e803d1c0258b4107818f1c22436c01088031c46212c6cc97831c5d00ee0208035011a01c4039854d0106016c0428e271bde00ec03e40858f8a00e43e383690f521eac4e285230f4e00fc04787ff101601f46fa833522d607b474486930296382a03ec7a90f4e01f47b9405b80e200e43d487a71c6e387c17e803f00fa3982020c035011a01c4039854d0122024c29180390b0e17942d08083008238dc70f82fd04a1010604182ff0082389c6f7803b01dd010601f808f0ffa1ffc458880b292637d47b985bb09721bec37e85672ec237f201ac08d00e6148c0388039006a161c2ca85a11c5238e40428df6806b023403880730a9a02440498523001a00e43d487ab006a045cc2c8e8700b607b47268e291c72141401f808f09661ff440188bd10961dcc72c85cd0bf203e43558275044249fc70c40358f521eac4e2808d00e201cc2a680910126148c01c87c70f4e1f141b480951d121a4c04b8e1f1be238146be80350082052a04bc0710d261f1401c87c706d21ea43d38097155237ba04bc2ff00e21a4c3d38b56801f1cdc3d487a70f56003c19a814b24163ecc7014095810600e40f680751c5238e46fb82fb26ae47948b540758f521f1c3d584bd00ea2f6404b408d80e201cc2a6809101261ea43e387ab011a378c25e8e870b2a01d45ec8095012f3d4c8c7821e81271e641c8870d30a9023604980391bb601c46ec82fb00e61534046800d0f7e025c08b9859252617e407c81ed065a1aac13a8dd70d8621ec1248dde812f024c039854d1bc201c46ec80391bb6148c3d487a71ba602540f6916b101a467403e97da812b376401c8ddb1ba60cd43e287c706d21ea43d589c50f4e3a24349814b1ba9024e039854d1bc212e42dd808d00e2376401c8ddb0122148c2c385a11ba6524c4068809233a22c4a0597db0ace37a437d873707221e0a048c7a90f321e9c037408f85f25dc2046c79b0b9618aa045c039020e020c3f589351c09021617c904f2925020e01c810701fa37c2038c0710f521e9cc0380730a36156a040c701017501f637d980680eb1ea43d584bd0b2a1412038c06100721ea43e387ab0f8a0b04a71938b0a0a1684026406f8e22601a020c2b5176500e601c807930a900e63d3804100720facc2a87a90f36206c39c4039b0aa010403a87a90f321f1c3df87a70f561f143cd800d007201c41d78bcf0e724f4428d9491305200040a4813502ca5674233806f02fe037c096847080e31ea43d382c100e101e63d487990f4e255c39c404180ea2924c2a8041075a0ebc3df8912808301d43d487a7058201745548e21091e1eac02040758f56010403a80790f8a1f1cc2a87990f360e1493783630e1e01cc3e995d680f31e9c20487a90f560b04710807780362aa203ac79d0f4e01d41c283832e1501d68ed98550f521e9c004933b24de53f419687390df61e9c3d5879b0a46146cc1484111bba37cc70a8e471c8a16d42928a590a1e390c70688bf0312202cb16938f1d0101ce3d387a90e7101b63df925530a501963d580d880bb1eac00d405795523802025ca1d0095013e00c801a80970214398804f1a9e19d4337804a809f015c5c5933117d603646ad866d009d012e0258d6280af19dc6b48671009f40f46b1404ba07a35a2024c3cb1eb5006e00d80d8808f41944dc8f4e808b1cbc00b40379b02627c34d80e30d2e1f84c4f91d5010500c6005805080370a3c4b88a1880270efc039400b801651dc147803100161b44009801a806300c40228e97006d011624d8037806e26bc01b800b26aa00c42208edf22964e8c0228a29069203644178b9a808b011401b803100164d549d1844101424452022c03700164d5401893a31dbe11043d487b3081a12a4b7e80d9105e1804b2340318fc6002c9aa89f9006200a4368875f08c6)) (q (ReplayFast.packedGroup 6 0x12a006ca2b081a3aac038908080172874002897500c50026000801900f6001e50e800c8003001c0048005143a000c8978da3001600042bc85f300c6003a000ca1d00020014001840f12ea17cc008400b9b4628748978001000a002400189750016103c2f98da30023018c008400b943a00144ba800b0032000c2288f2f00c617cc8978009001d00467c490810336066475590ff1fd1003e0008125081a010a005c01918d1002650e8003001231cc0038019225e002c00a92a5002600a2004c00f00121f24a80400f800600243e481c5025e06c2004ca1d268613dc00181c509fa04bc5178009001a4a92004c00322c2038411f8181011200645044005800600146488007943a00e2002ca1d16f5000e00480031e72001430093f9241e1edc9ec87c10f86513cb939343303a00ac51c80fe8007000c017800e8007002400286010022001c9a1801700124d0c00793d90006055c4c4928a802f13dc27584f1007a018c00b801b0d9e00d401f942b057e015c0188067009e0abc8024017803a01b2003c009000a18040038d7e8023002430084fd149a00e2007c00f0022057c01c40118012003c27e8620801f4f640048601001e04cc51c800f001a00ca007c00d001205845f58009268613ac5cd806100b100368978038801328740079343001200e49ec8157004a057c300800d00224d840108027006e138c8fb966d002d00de01393d9001200e40ab802500224d84300960f002f014c00b4027a7b200e40ab800d0c024bf40348035004d00869b08021006e014a008c009007200349ec8157004a057c30080110c5612ec8fb803b2b6e014c026403ba7b200e40ab8009001a057c30080110c5612ec950802525fa0194335804d006a4fb2008c039001a4f640ab804100760042020c441000a18040708243048e282431792fd09ce01a401a96f08077002401c93d902ae11040af806f2fe211a43f194d5095a16941ac40378cd60192012c441000a4d0ca3680d104ee27d402e929300de086a004c0090071007e3368044802b00243af800a8013002400a80d5002a007c076800a803f601c02380151836182c00f8c592821007e06c801580d60022009c0e104ce074c506400b801601d2004c0470011002e0208047087a00dc01494d5003e0124c2486d724021dd4005920700e6130c08097131ee9002e0238029003e0054023800b060600a400f803b056a19ac02a8013004900ee0238029003e19ac01d4049887a00dca6a8049008e00a4335801e809301b438f8050803f10f4b90805b003e005c02493b700be4a82020c047087a00dc938886100ea00a4190964303ae0f14020805b0c0256ac0294075887a00dc06c4047803201fc21e804680e703d407280eb1e1901ae6db8f390071012e9c4840e807b13c48524023a19200343de800100463ab4025907b0b9212ec95993d90c0201d41698629025e1b0c01e87c1201e3aec00c806a8047432400687bd000201c40398ea70b9212ec95993d91fc6180403a82d30c5204bc40c8023006a013475496ff1ae101d63008fe327b21ae435e8c97006a2062029c66b0cde014a025c537009501ce299804a80e3152c025406f8ca2452200bc667002d017e2bd801680bb1a3400b405b83b6005a001c05f0005006e367801a807300e44ba805a8073016c81e803880b7016c06c805d0c0601bcb1e800a80df016c06c92fd0e4a012a008c6a1002d002e0058010805b002c016400180160002036c00b017501ae0058aa880cf002c519406580165512031c00b0bbd0186005896c80bb002cb14405b8016581202cc00b14ed015e00589fc80ab002c6a140538016362a028c00b1861013e00589b48077002c63a40318016275a012c00b19e9007e301801680370f1401840158cd60052005c7310015003e002800880170094005828f0e6e267c00d800f25fa007a005c01b0032002c01d404d8cc2005a010d4eb002d00460108975002100866e396d70c864bf439c40119b561aac0088020803f046427893550ebe1b449dc914b09e6007a022d03d002d001e00396468083001c9d2403f800e0b2201ec007114d00de0039286806b001c79b4031800e1e92012c04f006100863368016803b1c740254017943a011400b8d83003a25d400b8918803b19d46dc4017802e00840128beb00390096003801d006e03643f0844d18da32a468980170e4a36f44a98d3d006a00946764037807a1f8406c4025806e009201ac3a708920c1ca978d67055200d46de403d800e2e5c00ec045143a2a8c832801c80771b8c02840398036361a01ad3552a2a370200ec0d9135e00746398ba4804b37042ab8c28804336f43968c28801f1cbc02540078f521e9cc0380071cfa01ca003c00f0f8a1f1c01280210f520b04029938b0f3600e402691af0c5a003c01287c50f8e00843d482c100a64e2c14b9445036a00e402691af022224b492b806b000e1e748ef83fd00750086010805d004a003c01c87a90f8e1e9c3d587c5007e010471e8e2d006a0bec60f8bd5155205241b0800107123e140db83ff007a2fe2020c935004100fe0108007001e154449a80391c7a1e2c72d40359c661e643d38e510e220202010c00f0f8e1eac010812d0f8a00e43e3803506d201743d487a700ad00d60109289001d0086003805d004a003c01c87a90f4e1e6c0d781b51c02) (ReplayFast.packedGroup 1 0xa1d0002036400f802c8003287400080050e7100069ec8c732686002450e80070002001400186ef0016003401e8023123e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43463 : (runProg 6 (evenMask 217) (s43463,get4 s43463 0) p43463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7501,(R u1 Z3 1)⟩,⟨(R Z673 u30 30),Z4316,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1427,(R Z5131 u84 84),Z1427,Z1427⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6114,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩⟩,⟨⟨Z166,Z3564,(R (R Z7759 u28 28) u108 108),Z166⟩,⟨Z805,Z4564,Z805,Z805⟩,⟨Z1614,(R Z5333 u90 90),Z1614,Z1614⟩,⟨(R (R Z2422 u43 43) u63 63),Z6779,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z3801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z991 u28 28),(R Z4792 u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R u52 Z2623 52),Z6948,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u107 Z526 107),Z4108,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u71 Z1158 71),Z4989,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1921,Z5726,Z1921,Z1921⟩,⟨(R u127 Z2869 127),Z7241,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨Z705,Z4380,Z705,Z705⟩,⟨Z1475,(R Z5165 u84 84),Z1475,Z1475⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6362 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3610,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),Z4643,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1650,(R Z5380 u90 90),Z1650,Z1650⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6830,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,Z4847,Z1067,Z1067⟩,⟨Z1814,Z5590,Z1814,Z1814⟩,⟨(R u52 Z2675 52),(R (R Z6997 u28 28) u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z561,(R Z4161 u84 84),Z561,Z561⟩,⟨(R u56 Z1191 56),Z5019,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1963,Z5769,Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,Z7638,(R u1 Z39 1)⟩,⟨(R u71 Z745 71),Z4439,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1542 126),Z5212,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2259,(R Z6534 u28 28),Z2259,Z2259⟩⟩,⟨⟨Z294,Z3645,Z294,Z294⟩,⟨(R (R Z912 u84 84) u90 90),Z4695,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6885,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z436,Z4019,Z436,Z436⟩,⟨Z1103,(R Z4904 u84 84),Z1103,Z1103⟩,⟨Z1833,Z5634,Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7072 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z598 u108 108),Z4211,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u57 Z1242 57),(R Z5067 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,Z7707,(R u65 Z71 65)⟩,⟨Z783,Z4515,Z783,Z783⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R (R Z2342 u110 110) u125 125),Z6715,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3727,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z961,(R Z4754 u84 84),Z961,Z961⟩,⟨Z1739,Z5469,Z1739,Z1739⟩,⟨Z2556,Z6905,Z2556,Z2556⟩⟩,⟨⟨(R Z487 u90 90),Z4067,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨Z1871,Z5682,Z1871,Z1871⟩,⟨(R u126 Z2806 126),Z7146,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z644,(R Z4272 u90 90),Z644,Z644⟩,⟨Z1368,(R Z5097 u84 84),Z1368,Z1368⟩,⟨(R u56 Z2047 56),Z6002,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7443,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7513,(R u1 Z7 1)⟩,⟨Z683,Z4332,Z683,Z683⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5136 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6138,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3572,(R Z7778 u108 108),(R Z188 u84 84)⟩,⟨Z809,Z4576,Z809,Z809⟩,⟨Z1633,(R Z5352 u90 90),Z1633,Z1633⟩,⟨(R (R Z2426 u43 43) u63 63),Z6795,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z3809,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z4806,Z1041,Z1041⟩,⟨(R Z1787 u43 43),Z5543,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,(R Z6961 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4128 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u71 Z1167 71),Z4995,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1925,Z5734,Z1925,Z1925⟩,⟨(R u56 Z2888 56),(R Z7252 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z7593 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R u7 Z714 7),Z4392,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R Z5170 u84 84),Z1485,Z1485⟩,⟨(R u107 Z2233 107),Z6378,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z267,Z3615,Z267,Z267⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨Z1654,(R Z5395 u90 90),Z1654,Z1654⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6842 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3903 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1074,Z4861,Z1074,Z1074⟩,⟨(R u52 Z1821 52),Z5600,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2680 52),Z7038,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z575,(R Z4168 u84 84),Z575,Z575⟩,⟨(R u56 Z1200 56),Z5036,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z1972 u110 110),Z5775,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,Z7666,(R u1 Z43 1)⟩,⟨(R u71 Z751 71),Z4444,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨(R Z2264 u43 43),Z6574,(R Z2264 u43 43),(R Z2264 u43 43)⟩⟩,⟨⟨(R u7 Z304 7),Z3661,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4715,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1703 65),Z5444,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩⟩,⟨⟨Z456,Z4034,Z456,Z456⟩,⟨Z1107,(R Z4909 u84 84),Z1107,Z1107⟩,⟨(R u52 Z1837 52),Z5653,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2752,(R Z7085 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z615,Z4224,Z615,Z615⟩,⟨(R u121 Z1277 121),(R (R Z5078 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2010 71),Z5843,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3208 126),(R Z7366 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,Z7718,(R u7 (R u1 Z101 1) 7)⟩,⟨Z791,Z4527,Z791,Z791⟩,⟨(R u127 Z1586 127),Z5285,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2347 u125 125),Z6722,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3739,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z968 u84 84),(R Z4758 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1744,Z5483,Z1744,Z1744⟩,⟨Z2592,Z6921,Z2592,Z2592⟩⟩,⟨⟨(R Z491 u90 90),Z4075,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1128,(R Z4946 u90 90),Z1128,Z1128⟩,⟨Z1895,Z5691,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z7158,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z650,(R Z4284 u90 90),Z650,Z650⟩,⟨Z1373,(R Z5108 u84 84),Z1373,Z1373⟩,⟨Z2061,Z6026,Z2061,Z2061⟩,⟨(R u126 Z3306 126),(R Z7448 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,(R Z7530 u28 28),(R u1 Z13 1)⟩,⟨Z690,Z4347,Z690,Z690⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5142 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R Z192 u84 84),Z3589,Z7803,(R Z192 u84 84)⟩,⟨(R u1 Z817 1),Z4622,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z5366 u90 90),Z1638,Z1638⟩,⟨(R u127 Z2430 127),Z6807,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3830,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,Z4824,Z1049,Z1049⟩,⟨(R Z1791 u43 43),Z5559,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6973,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z547,(R Z4136 u84 84),Z547,Z547⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7289 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7613,(R u65 Z31 65)⟩,⟨(R u7 Z722 7),Z4415,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1496 u125 125),(R Z5176 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6410 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩⟩,⟨⟨Z271,Z3620,Z271,Z271⟩,⟨Z877,Z4667,Z877,Z877⟩,⟨Z1658,(R Z5401 u90 90),Z1658,Z1658⟩,⟨Z2463,Z6849,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z418 65),Z3966,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7052,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z583,(R Z4182 u84 84),Z583,Z583⟩,⟨(R Z1229 u84 84),Z5042,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7690 u28 28),(R u65 Z63 65)⟩,⟨Z769,Z4463,Z769,Z769⟩,⟨Z1564,Z5247,Z1564,Z1564⟩,⟨Z2295,(R Z6638 u108 108),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z309 7),Z3670,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z926,Z4738,Z926,Z926⟩,⟨Z1724,Z5454,Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z6893,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z464,(R Z4051 u84 84),Z464,Z464⟩,⟨Z1112,(R Z4914 u84 84),Z1112,Z1112⟩,⟨Z1851,Z5664,Z1851,Z1851⟩,⟨Z2761,Z7123,Z2761,Z2761⟩⟩,⟨⟨Z625,Z4235,Z625,Z625⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5083 u84 84) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3247 127),Z7399,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3530,(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,Z4536,Z797,Z797⟩,⟨Z1591,Z5293,Z1591,Z1591⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6754 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3754,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 Z974 52),(R Z4764 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1752,Z5489,Z1752,Z1752⟩,⟨(R Z2607 u116 116),Z6926,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z514,Z4084,Z514,Z514⟩,⟨(R u7 Z1137 7),Z4969,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,Z5703,Z1902,Z1902⟩,⟨Z2838,Z7173,Z2838,Z2838⟩⟩,⟨⟨Z654,(R Z4292 u90 90),Z654,Z654⟩,⟨Z1381,(R Z5120 u84 84),Z1381,Z1381⟩,⟨Z2074,Z6058,Z2074,Z2074⟩,⟨Z3322,Z7467,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z7577,(R u1 Z17 1)⟩,⟨(R Z701 u110 110),Z4364,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5151 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2171,Z6326,Z2171,Z2171⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3595,(R Z7823 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z4627,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1643,(R Z5375 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2434 107),Z6818,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,Z4842,Z1056,Z1056⟩,⟨Z1797,Z5572,Z1797,Z1797⟩,⟨(R u52 Z2668 52),(R Z6992 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z553,(R Z4151 u84 84),Z553,Z553⟩,⟨Z1183,Z5014,Z1183,Z1183⟩,⟨Z1954,Z5763,Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z7298,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z7634,Z35⟩,⟨(R u71 Z736 71),Z4424,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1530 126),(R Z5188 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2255,Z6510,Z2255,Z2255⟩⟩,⟨⟨Z290,Z3637,Z290,Z290⟩,⟨Z887,Z4679,Z887,Z887⟩,⟨(R u1 Z1672 1),(R Z5410 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6868,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4887,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1829,Z5625,Z1829,Z1829⟩,⟨Z2735,Z7059,Z2735,Z2735⟩⟩,⟨⟨(R Z594 u108 108),(R Z4192 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5059 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7340,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R Z7696 u28 28),(R u65 Z67 65)⟩,⟨Z777,Z4487,Z777,Z777⟩,⟨(R Z1578 u63 63),Z5258,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2332,Z6670,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z316 7),Z3692,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z942,Z4746,Z942,Z942⟩,⟨Z1735,Z5465,Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6897 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z477,(R Z4059 u90 90),Z477,Z477⟩,⟨Z1118,(R Z4921 u90 90),Z1118,Z1118⟩,⟨(R Z1867 u116 116),Z5668,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2769 u125 125),(R (R Z7133 u28 28) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z632,(R Z4255 u90 90),Z632,Z632⟩,⟨Z1341,(R Z5091 u84 84),Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7434 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3547,(R Z7749 u28 28),Z162⟩,⟨Z801,Z4558,Z801,Z801⟩,⟨(R u127 Z1597 127),Z5305,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6768,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z3776,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z982,Z4782,Z982,Z982⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6934,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z519 u43 43),Z4096,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,Z5712,Z1911,Z1911⟩,⟨Z2864,Z7201,Z2864,Z2864⟩⟩,⟨⟨Z663,(R Z4300 u90 90),Z663,Z663⟩,⟨(R Z1391 u123 123),(R Z5125 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2080 u120 120),Z6082,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3339,Z7490,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z7503,(R u1 Z4 1)⟩,⟨Z679,Z4319,Z679,Z679⟩,⟨Z1430,(R Z5132 u84 84),Z1430,Z1430⟩,⟨(R u121 Z2115 121),Z6122,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨Z180,Z3566,(R Z7762 u28 28),Z180⟩,⟨Z806,Z4567,Z806,Z806⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6780,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,(R Z4793 u90 90),Z1023,Z1023⟩,⟨Z1762,Z5530,Z1762,Z1762⟩,⟨Z2632,Z6950,Z2632,Z2632⟩⟩,⟨⟨(R u107 Z529 107),Z4115,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u71 Z1161 71),Z4991,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z7243,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3413,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z707 7),Z4383,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,(R Z5166 u84 84),Z1476,Z1476⟩,⟨(R u107 Z2226 107),Z6366,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3611,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1651,(R Z5390 u90 90),Z1651,Z1651⟩,⟨(R u107 Z2440 107),Z6834,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1070,Z4854,Z1070,Z1070⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7000 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨Z564,(R Z4162 u84 84),Z564,Z564⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨Z1966,Z5770,Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z7309,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R Z7643 u28 28),(R u1 Z40 1)⟩,⟨(R u71 Z746 71),Z4440,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),Z5215,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2260,(R Z6538 u28 28),Z2260,Z2260⟩⟩,⟨⟨Z295,Z3647,Z295,Z295⟩,⟨(R Z913 u84 84),Z4703,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1698 65),Z5433,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6886,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,⟨Z1104,(R (R Z4905 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u52 Z1834 52),Z5636,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2748,Z7073,Z2748,Z2748⟩⟩,⟨⟨Z599,Z4215,Z599,Z599⟩,⟨(R u57 Z1248 57),(R Z5068 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R Z7357 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,Z7711,(R u7 (R u1 Z89 1) 7)⟩,⟨Z785,Z4516,Z785,Z785⟩,⟨(R u127 Z1583 127),Z5271,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6716,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3729,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z964 u84 84),(R Z4755 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1740,Z5471,Z1740,Z1740⟩,⟨Z2560,Z6918,Z2560,Z2560⟩⟩,⟨⟨Z488,Z4068,Z488,Z488⟩,⟨Z1125,(R Z4942 u90 90),Z1125,Z1125⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨(R u126 Z2807 126),Z7147,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,(R Z4275 u90 90),Z646,Z646⟩,⟨Z1369,(R Z5103 u84 84),Z1369,Z1369⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7444 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7521,(R u1 Z9 1)⟩,⟨Z684,Z4339,Z684,Z684⟩,⟨(R Z1443 u90 90),(R Z5138 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6142,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩⟩,⟨⟨Z189,Z3574,(R Z7787 u108 108),Z189⟩,⟨Z810,Z4582,Z810,Z810⟩,⟨Z1634,(R Z5356 u90 90),Z1634,Z1634⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6796 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,Z4811,Z1044,Z1044⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨Z2658,Z6964,Z2658,Z2658⟩⟩,⟨⟨(R u107 Z538 107),(R Z4131 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u71 Z1169 71),Z5000,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z7253 u28 28) u108 108),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R Z7594 u28 28),(R u65 Z28 65)⟩,⟨(R u7 Z716 7),Z4396,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5172 u84 84),Z1487,Z1487⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6382,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩⟩,⟨⟨Z268,Z3616,Z268,Z268⟩,⟨Z866,Z4656,Z866,Z866⟩,⟨Z1655,(R Z5397 u90 90),Z1655,Z1655⟩,⟨Z2454,(R Z6843 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z392 1),Z3918,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1075,Z4862,Z1075,Z1075⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R u52 Z2681 52),Z7042,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z577,(R Z4171 u84 84),Z577,Z577⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨(R Z1974 u110 110),Z5777,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7325,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z7672,(R u1 Z44 1)⟩,⟨Z754,Z4447,Z754,Z754⟩,⟨Z1555,Z5240,Z1555,Z1555⟩,⟨(R Z2266 u43 43),(R Z6586 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩⟩,⟨⟨(R u7 Z305 7),Z3663,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨Z1108,(R Z4910 u84 84),Z1108,Z1108⟩,⟨(R u52 Z1838 52),Z5655,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2755,(R Z7097 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z620,Z4227,Z620,Z620⟩,⟨(R u121 Z1279 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2012 71),Z5845,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7384 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R Z7723 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z794,Z4528,Z794,Z794⟩,⟨(R u127 Z1588 127),Z5288,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6732,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z3750,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z969,(R Z4760 u84 84),Z969,Z969⟩,⟨Z1746,Z5484,Z1746,Z1746⟩,⟨Z2593,(R Z6922 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R Z492 u90 90),Z4079,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1129,(R Z4947 u90 90),Z1129,Z1129⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨Z2825,Z7162,Z2825,Z2825⟩⟩,⟨⟨Z651,(R Z4286 u90 90),Z651,Z651⟩,⟨Z1375,(R Z5115 u84 84),Z1375,Z1375⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨Z3318,(R (R Z7449 u28 28) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7567,(R u1 Z14 1)⟩,⟨Z692,Z4355,Z692,Z692⟩,⟨Z1447,(R Z5146 u84 84),Z1447,Z1447⟩,⟨Z2136,Z6306,Z2136,Z2136⟩⟩,⟨⟨Z194,Z3591,Z7811,Z194⟩,⟨(R u1 Z823 1),Z4623,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z5369 u90 90),Z1640,Z1640⟩,⟨Z2431,(R Z6808 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 Z362 71),Z3833,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,Z4832,Z1051,Z1051⟩,⟨(R u107 Z1793 107),Z5564,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6976,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z548,(R Z4139 u84 84),Z548,Z548⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z1939 46),Z5748,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2945 57),Z7294,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7617,(R u65 Z32 65)⟩,⟨(R u7 Z723 7),Z4416,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u125 125),(R Z5178 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6434 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩⟩,⟨⟨Z287,Z3632,Z287,Z287⟩,⟨Z879,Z4668,Z879,Z879⟩,⟨Z1659,(R Z5403 u90 90),Z1659,Z1659⟩,⟨(R u46 Z2469 46),Z6850,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z421 65),Z3975,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨(R u52 Z1826 52),Z5612,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7055,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨Z584,(R Z4183 u84 84),Z584,Z584⟩,⟨(R (R Z1230 u84 84) u120 120),Z5045,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7334,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7691 u28 28),(R u65 Z64 65)⟩,⟨Z770,Z4464,Z770,Z770⟩,⟨Z1565,Z5248,Z1565,Z1565⟩,⟨(R u46 Z2304 46),Z6642,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u7 Z312 7),Z3689,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z935,Z4741,Z935,Z935⟩,⟨Z1726,Z5456,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z467,(R Z4052 u84 84),Z467,Z467⟩,⟨Z1114,(R Z4915 u84 84),Z1114,Z1114⟩,⟨Z1857,Z5665,Z1857,Z1857⟩,⟨Z2764,Z7127,Z2764,Z2764⟩⟩,⟨⟨Z628,Z4239,Z628,Z628⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5084 u84 84) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z5954,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3257 127),(R Z7401 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3531,(R Z7742 u28 28),Z141⟩,⟨Z798,Z4540,Z798,Z798⟩,⟨(R u127 Z1592 127),Z5294,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6755,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z976,(R Z4766 u84 84),Z976,Z976⟩,⟨Z1753,Z5490,Z1753,Z1753⟩,⟨(R Z2608 u116 116),(R Z6928 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4091,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u7 Z1139 7),Z4971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1903,Z5709,Z1903,Z1903⟩,⟨(R Z2851 u63 63),Z7174,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4295 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1384,(R Z5121 u84 84),Z1384,Z1384⟩,⟨(R Z2077 u120 120),(R Z6062 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3323,(R Z7470 u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨(R Z702 u110 110),Z4371,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5152 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6334 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3596,(R Z7829 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z4628,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1644,(R Z5376 u90 90),Z1644,Z1644⟩,⟨(R u127 Z2435 127),Z6820,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,Z4843,Z1058,Z1058⟩,⟨(R u107 Z1799 107),Z5579,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6993 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨Z555,(R Z4152 u84 84),Z555,Z555⟩,⟨Z1184,Z5015,Z1184,Z1184⟩,⟨Z1957,Z5764,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z7301,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,Z7635,(R u1 Z36 1)⟩,⟨(R u71 Z739 71),Z4427,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1535 126),(R Z5198 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2256,Z6514,Z2256,Z2256⟩⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨Z897,Z4686,Z897,Z897⟩,⟨(R u65 Z1689 65),(R Z5413 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,(R Z6874 u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u65 Z428 65),Z3997,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4892,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1830 52),Z5628,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7064 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z595 u108 108),Z4195,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5063 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7347,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7701 u108 108),(R u65 Z68 65)⟩,⟨Z779,Z4492,Z779,Z779⟩,⟨(R Z1579 u63 63),Z5261,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,(R Z6674 u108 108),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z317 7),Z3696,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z943,Z4749,Z943,Z943⟩,⟨Z1736,Z5466,Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z479,(R Z4060 u90 90),Z479,Z479⟩,⟨Z1119,Z4927,Z1119,Z1119⟩,⟨(R (R Z1868 u108 108) u116 116),Z5670,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2770 u125 125),Z7140,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z635,(R Z4260 u90 90),Z635,Z635⟩,⟨Z1358,(R Z5092 u84 84),Z1358,Z1358⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7437,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3548,(R (R Z7750 u28 28) u108 108),Z163⟩,⟨Z802,Z4559,Z802,Z802⟩,⟨(R u127 Z1598 127),(R Z5317 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6769 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨(R u52 Z983 52),(R Z4788 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1757,Z5521,Z1757,Z1757⟩,⟨Z2613,(R Z6936 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5713,Z1914,Z1914⟩,⟨(R u127 Z2865 127),Z7203,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4307 u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1392 u123 123),(R Z5127 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2081 u120 120),(R Z6086 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7507,(R u1 Z5 1)⟩,⟨Z680,Z4324,Z680,Z680⟩,⟨Z1439,(R Z5133 u84 84),Z1439,Z1439⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨Z182,Z3568,Z7771,Z182⟩,⟨Z807,Z4568,Z807,Z807⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6783 u28 28),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z3805,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,(R Z4794 u90 90),Z1032,Z1032⟩,⟨Z1763,Z5532,Z1763,Z1763⟩,⟨Z2651,Z6959,Z2651,Z2651⟩⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,⟨(R u71 Z1163 71),Z4992,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7244 u108 108),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨(R u7 Z710 7),Z4384,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,(R Z5167 u84 84),Z1481,Z1481⟩,⟨(R u107 Z2228 107),Z6370,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨(R u65 Z856 65),Z4650,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1652,(R Z5391 u90 90),Z1652,Z1652⟩,⟨(R u127 Z2441 127),Z6838,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1072,Z4857,Z1072,Z1072⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7005 u108 108),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨Z573,(R Z4163 u84 84),Z573,Z573⟩,⟨(R u56 Z1195 56),Z5030,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7314,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨(R u71 Z748 71),Z4441,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1547 u90 90),Z5225,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2261,(R Z6542 u28 28),Z2261,Z2261⟩⟩,⟨⟨Z296,Z3649,Z296,Z296⟩,⟨(R (R Z914 u84 84) u90 90),Z4704,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),Z5436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u110 110),Z6887,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z452,Z4021,Z452,Z452⟩,⟨Z1105,(R Z4907 u84 84),Z1105,Z1105⟩,⟨(R u52 Z1835 52),Z5645,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2749,Z7083,Z2749,Z2749⟩⟩,⟨⟨Z603,Z4216,Z603,Z603⟩,⟨(R u121 Z1274 121),(R Z5071 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1997 7),Z5839,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,Z7712,(R u7 (R u1 Z99 1) 7)⟩,⟨Z787,Z4523,Z787,Z787⟩,⟨Z1584,Z5272,Z1584,Z1584⟩,⟨(R (R Z2345 u110 110) u125 125),Z6718,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3732,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z966 u84 84),(R Z4756 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1741,Z5481,Z1741,Z1741⟩,⟨(R u52 Z2576 52),Z6919,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R Z489 u90 90),Z4071,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1126,(R Z4944 u90 90),Z1126,Z1126⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z7151,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z647,(R Z4276 u90 90),Z647,Z647⟩,⟨Z1370,(R Z5105 u84 84),Z1370,Z1370⟩,⟨Z2057,Z6010,Z2057,Z2057⟩,⟨(R u126 Z3302 126),(R Z7446 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R Z7522 u28 28),(R u1 Z11 1)⟩,⟨Z686,Z4340,Z686,Z686⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5140 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3575,Z7790,(R Z190 u84 84)⟩,⟨Z811,Z4583,Z811,Z811⟩,⟨Z1635,(R Z5359 u90 90),Z1635,Z1635⟩,⟨(R u107 Z2428 107),Z6797,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z4820,Z1046,Z1046⟩,⟨(R Z1789 u43 43),Z5545,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6971,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z540,(R Z4132 u84 84),Z540,Z540⟩,⟨(R u71 Z1171 71),Z5002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7264,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨(R u7 Z719 7),Z4399,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,(R Z5173 u84 84),Z1490,Z1490⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6386 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩⟩,⟨⟨Z269,Z3617,Z269,Z269⟩,⟨Z873,Z4660,Z873,Z873⟩,⟨Z1656,(R Z5398 u90 90),Z1656,Z1656⟩,⟨Z2459,(R (R Z6844 u28 28) u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z398 1),Z3934,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨Z1823,Z5609,Z1823,Z1823⟩,⟨(R u52 Z2682 52),(R Z7043 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z578,(R Z4172 u84 84),Z578,Z578⟩,⟨Z1210,Z5038,Z1210,Z1210⟩,⟨(R Z1975 u110 110),Z5779,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),Z7326,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3475,(R Z7674 u108 108),(R u1 Z45 1)⟩,⟨Z758,Z4451,Z758,Z758⟩,⟨Z1556,Z5241,Z1556,Z1556⟩,⟨(R Z2267 u43 43),Z6630,(R Z2267 u43 43),(R Z2267 u43 43)⟩⟩,⟨⟨(R u7 Z306 7),Z3665,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z922,(R Z4733 u84 84),Z922,Z922⟩,⟨Z1706,Z5447,Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z6891 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z461,Z4041,Z461,Z461⟩,⟨Z1109,(R Z4911 u84 84),Z1109,Z1109⟩,⟨Z1845,Z5656,Z1845,Z1845⟩,⟨Z2757,Z7107,Z2757,Z2757⟩⟩,⟨⟨Z621,Z4228,Z621,Z621⟩,⟨(R u121 Z1280 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2013 71),Z5848,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3245 127),Z7385,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3527,(R Z7729 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z795,Z4531,Z795,Z795⟩,⟨(R u127 Z1589 127),Z5290,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6733,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3752,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z971,(R Z4761 u84 84),Z971,Z971⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨Z2596,Z6923,Z2596,Z2596⟩⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,⟨(R u7 Z1132 7),(R Z4950 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨(R u56 Z2826 56),Z7166,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z652,(R Z4288 u90 90),Z652,Z652⟩,⟨Z1378,(R Z5117 u84 84),Z1378,Z1378⟩,⟨Z2069,Z6038,Z2069,Z2069⟩,⟨Z3319,(R Z7450 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R Z7568 u28 28),(R u1 Z15 1)⟩,⟨Z695,Z4356,Z695,Z695⟩,⟨Z1461,(R Z5149 u84 84),Z1461,Z1461⟩,⟨(R u46 Z2149 46),(R Z6310 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3593,(R Z7814 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1641,(R Z5371 u90 90),Z1641,Z1641⟩,⟨(R u107 Z2432 107),Z6809,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,Z4836,Z1053,Z1053⟩,⟨Z1794,Z5566,Z1794,Z1794⟩,⟨(R Z2665 u123 123),(R Z6978 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z550,(R Z4144 u84 84),Z550,Z550⟩,⟨Z1177,Z5010,Z1177,Z1177⟩,⟨Z1951,Z5761,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z7622,(R u65 Z33 65)⟩,⟨(R u7 Z725 7),Z4421,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1498 u125 125),(R Z5181 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2253,(R Z6494 u28 28),Z2253,Z2253⟩⟩,⟨⟨Z288,Z3633,Z288,Z288⟩,⟨Z882,Z4675,Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5404 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6864,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z422 65),Z3976,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨Z1827,Z5613,Z1827,Z1827⟩,⟨(R u52 Z2686 52),Z7056,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z586,(R Z4184 u84 84),Z586,Z586⟩,⟨(R (R Z1231 u84 84) u120 120),Z5049,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7337,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R Z7692 u28 28),(R u65 Z65 65)⟩,⟨Z771,Z4473,Z771,Z771⟩,⟨Z1574,Z5250,Z1574,Z1574⟩,⟨Z2310,Z6654,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z314 7),Z3690,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z938,Z4743,Z938,Z938⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z470,Z4055,Z470,Z470⟩,⟨Z1115,(R Z4916 u84 84),Z1115,Z1115⟩,⟨(R (R Z1865 u108 108) u116 116),Z5666,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2766 u125 125),(R Z7128 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z629,Z4247,Z629,Z629⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5086 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2021 71),Z5958,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7413 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z153,Z3534,(R Z7743 u28 28),Z153⟩,⟨Z799,Z4547,Z799,Z799⟩,⟨(R u127 Z1594 127),Z5296,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6764,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3757,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u52 Z977 52),(R Z4768 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1754,Z5492,Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z6931,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4092,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u7 Z1141 7),Z4972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1905,Z5710,Z1905,Z1905⟩,⟨(R u127 Z2862 127),Z7176,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z657,(R Z4298 u90 90),Z657,Z657⟩,⟨(R Z1389 u123 123),(R Z5122 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2078,Z6074,Z2078,Z2078⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7581,(R u65 Z20 65)⟩,⟨(R Z703 u110 110),Z4372,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5153 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6354,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3606,(R Z7845 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),Z4631,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,(R Z5377 u90 90),Z1646,Z1646⟩,⟨(R u127 Z2437 127),Z6822,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3864,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1060,Z4844,Z1060,Z1060⟩,⟨(R u107 Z1805 107),Z5587,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z6995 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z557,(R Z4159 u84 84),Z557,Z557⟩,⟨Z1187,Z5016,Z1187,Z1187⟩,⟨Z1960,Z5766,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7303 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,Z7636,(R u1 Z37 1)⟩,⟨(R u71 Z740 71),Z4428,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1536 126),(R Z5201 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2257,(R Z6518 u108 108),Z2257,Z2257⟩⟩,⟨⟨Z292,Z3642,Z292,Z292⟩,⟨Z909,Z4687,Z909,Z909⟩,⟨(R u65 Z1692 65),Z5421,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,(R Z6878 u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z430 65),Z4004,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4896,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),Z7069,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z596 u108 108),Z4199,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1235,(R Z5065 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7353 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7704,(R u65 Z69 65)⟩,⟨Z780,Z4507,Z780,Z780⟩,⟨Z1580,Z5266,Z1580,Z1580⟩,⟨Z2336,Z6686,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z318 71),Z3725,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z954,(R Z4751 u84 84),Z954,Z954⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨(R u121 Z2550 121),Z6900,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z481,Z4063,Z481,Z481⟩,⟨Z1121,Z4930,Z1121,Z1121⟩,⟨(R (R Z1869 u108 108) u116 116),Z5680,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2771 u125 125),(R Z7141 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z638,(R Z4263 u90 90),Z638,Z638⟩,⟨(R Z1363 u28 28),(R Z5095 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2042 56),(R Z5990 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7439,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3550,(R Z7753 u28 28),Z164⟩,⟨Z803,Z4560,Z803,Z803⟩,⟨Z1600,(R Z5320 u90 90),Z1600,Z1600⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6770,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3780,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u52 Z986 52),(R Z4789 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1758,Z5522,Z1758,Z1758⟩,⟨(R u52 Z2619 52),Z6937,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u107 Z523 107),Z4100,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨(R u127 Z2866 127),(R Z7217 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4308 u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1393 u123 123),(R Z5128 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2082 u120 120),Z6098,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R Z7512 u28 28),(R u1 Z6 1)⟩,⟨Z681,Z4328,Z681,Z681⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5134 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨Z185,Z3570,Z7775,Z185⟩,⟨Z808,Z4571,Z808,Z808⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u63 63),Z6793,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1038,(R Z4797 u90 90),Z1038,Z1038⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2652,Z6960,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4127 u84 84) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u71 Z1165 71),Z4994,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7247,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7592 u28 28),(R u65 Z25 65)⟩,⟨(R u7 Z713 7),Z4391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R Z5168 u84 84),Z1484,Z1484⟩,⟨(R u107 Z2230 107),Z6374,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z265,Z3614,Z265,Z265⟩,⟨Z859,Z4652,Z859,Z859⟩,⟨Z1653,(R Z5393 u90 90),Z1653,Z1653⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6841 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z387,Z3898,Z387,Z387⟩,⟨Z1073,Z4860,Z1073,Z1073⟩,⟨Z1820,Z5598,Z1820,Z1820⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7037,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z574,(R Z4167 u84 84),Z574,Z574⟩,⟨(R u56 Z1197 56),Z5034,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1971 u110 110),Z5774,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7320,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,(R (R Z7648 u28 28) u108 108),(R u1 Z42 1)⟩,⟨(R u71 Z749 71),Z4443,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z5228,Z1553,Z1553⟩,⟨Z2262,(R Z6550 u28 28),Z2262,Z2262⟩⟩,⟨⟨Z297,Z3651,Z297,Z297⟩,⟨(R Z915 u90 90),Z4714,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1701 65),Z5443,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6888,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z453,Z4028,Z453,Z453⟩,⟨Z1106,(R Z4908 u84 84),Z1106,Z1106⟩,⟨Z1836,Z5648,Z1836,Z1836⟩,⟨Z2751,Z7084,Z2751,Z2751⟩⟩,⟨⟨Z609,Z4223,Z609,Z609⟩,⟨(R u121 Z1276 121),(R (R Z5076 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),Z5841,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),Z7364,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,(R Z7714 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z788,Z4524,Z788,Z788⟩,⟨Z1585,Z5275,Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),Z6720,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3735,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z967 u84 84),(R Z4757 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1743,Z5482,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),Z6920,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z490 u90 90),Z4072,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1127,(R Z4945 u90 90),Z1127,Z1127⟩,⟨Z1894,Z5689,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z7157,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z649,(R Z4283 u90 90),Z649,Z649⟩,⟨Z1372,(R Z5107 u84 84),Z1372,Z1372⟩,⟨Z2058,(R Z6014 u108 108),Z2058,Z2058⟩,⟨(R u126 Z3303 126),(R Z7447 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R (R Z7527 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z689,Z4344,Z689,Z689⟩,⟨(R Z1445 u84 84),(R Z5141 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2126 121),Z6234,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3579,(R Z7793 u108 108),(R Z191 u84 84)⟩,⟨(R u1 Z814 1),Z4584,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R Z5363 u90 90),Z1637,Z1637⟩,⟨Z2429,Z6805,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z344 7),Z3829,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1047,Z4821,Z1047,Z1047⟩,⟨(R Z1790 u43 43),Z5549,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6972 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z546,(R Z4135 u84 84),Z546,Z546⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z1933 46),Z5741,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2939 57),Z7271,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,Z7612,(R u65 Z30 65)⟩,⟨(R u7 Z720 7),Z4403,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1495 u125 125),(R Z5174 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6390,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩⟩,⟨⟨Z270,Z3619,Z270,Z270⟩,⟨Z875,Z4666,Z875,Z875⟩,⟨Z1657,(R Z5399 u90 90),Z1657,Z1657⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,Z4866,Z1077,Z1077⟩,⟨(R u52 Z1824 52),Z5610,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7044,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z580,(R Z4176 u84 84),Z580,Z580⟩,⟨Z1222,Z5040,Z1222,Z1222⟩,⟨(R Z1976 u110 110),Z5781,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3022 57),Z7332,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7684 u108 108),(R u65 Z62 65)⟩,⟨Z761,Z4452,Z761,Z761⟩,⟨Z1558,Z5245,Z1558,Z1558⟩,⟨Z2268,Z6634,Z2268,Z2268⟩⟩,⟨⟨(R u7 Z308 7),Z3668,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z924,Z4736,Z924,Z924⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,⟨Z1110,(R Z4913 u84 84),Z1110,Z1110⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨Z2758,(R Z7114 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z624,Z4231,Z624,Z624⟩,⟨(R Z1282 u90 90),(R (R Z5082 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3246 127),Z7398,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3528,(R Z7734 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z796,Z4535,Z796,Z796⟩,⟨Z1590,Z5292,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6738 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3753,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z973,(R Z4762 u84 84),Z973,Z973⟩,⟨Z1750,Z5488,Z1750,Z1750⟩,⟨Z2605,Z6925,Z2605,Z2605⟩⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,⟨(R u7 Z1135 7),Z4964,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1900,Z5700,Z1900,Z1900⟩,⟨(R u56 Z2832 56),(R Z7169 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z653,(R Z4291 u90 90),Z653,Z653⟩,⟨Z1379,(R Z5119 u84 84),Z1379,Z1379⟩,⟨Z2071,Z6046,Z2071,Z2071⟩,⟨Z3321,Z7453,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7571,(R u1 Z16 1)⟩,⟨(R Z700 u110 110),Z4363,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5150 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2151,Z6322,Z2151,Z2151⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3594,Z7822,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z4626,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1642,(R Z5374 u90 90),Z1642,Z1642⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6817,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,Z4839,Z1054,Z1054⟩,⟨(R u107 Z1796 107),Z5570,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6982 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨Z551,(R Z4148 u84 84),Z551,Z551⟩,⟨Z1182,Z5013,Z1182,Z1182⟩,⟨Z1953,Z5762,Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7297 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R Z7633 u28 28),(R u65 Z34 65)⟩,⟨(R u71 Z733 71),Z4422,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1499 u125 125),(R Z5185 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z6506,Z2254,Z2254⟩⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨Z885,Z4676,Z885,Z885⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z6865 u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u65 Z424 65),(R Z3980 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1097 u30 30),Z4885,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u52 Z1828 52),Z5615,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2719,(R Z7058 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z589,(R Z4191 u90 90),Z589,Z589⟩,⟨(R Z1232 u120 120),Z5052,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1986 7),Z5819,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7338,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R Z7693 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z774,Z4485,Z774,Z774⟩,⟨(R Z1577 u63 63),Z5251,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2321 u61 61),(R Z6658 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z3691,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z940,Z4745,Z940,Z940⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z6896,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,⟨Z1116,(R Z4919 u84 84),Z1116,Z1116⟩,⟨(R Z1866 u108 108),Z5667,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2767 u125 125),(R Z7132 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z631,Z4248,Z631,Z631⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5090 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7418,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3546,(R Z7747 u28 28),Z158⟩,⟨Z800,Z4548,Z800,Z800⟩,⟨(R u127 Z1595 127),Z5301,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6767,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3763,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u52 Z980 52),Z4778,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1755,Z5497,Z1755,Z1755⟩,⟨Z2611,Z6933,Z2611,Z2611⟩⟩,⟨⟨(R Z518 u43 43),Z4095,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1908,Z5711,Z1908,Z1908⟩,⟨Z2863,(R Z7192 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u46 Z661 46),(R Z4299 u90 90),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1390 u123 123),(R Z5123 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2079 u120 120),Z6078,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3335,Z7489,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨(R Z704 u110 110),Z4379,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1473 u61 61),(R Z5155 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2187 u110 110),Z6358,(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3609,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),Z4636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,(R Z5378 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2438 107),(R Z6829 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,Z4845,Z1064,Z1064⟩,⟨(R u107 Z1808 107),Z5588,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6996 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨Z559,(R Z4160 u84 84),Z559,Z559⟩,⟨(R u56 Z1189 56),Z5017,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1962,Z5768,Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z7307,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3447,Z7637,(R u1 Z38 1)⟩,⟨(R u71 Z742 71),Z4432,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),(R Z5206 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2258,Z6530,Z2258,Z2258⟩⟩,⟨⟨Z293,Z3644,Z293,Z293⟩,⟨(R (R Z911 u84 84) u90 90),Z4688,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6884,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u65 Z431 65),Z4012,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4899,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1832 52),Z5632,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7070,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z597 u108 108),Z4203,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u57 Z1239 57),(R Z5066 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),Z5830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z7355 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7705,(R u65 Z70 65)⟩,⟨Z782,Z4508,Z782,Z782⟩,⟨Z1581,Z5269,Z1581,Z1581⟩,⟨Z2339,Z6713,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z319 71),Z3726,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,(R (R Z4752 u84 84) u90 90),Z958,Z958⟩,⟨Z1738,Z5468,Z1738,Z1738⟩,⟨(R u121 Z2551 121),Z6901,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,⟨Z1123,Z4931,Z1123,Z1123⟩,⟨(R (R Z1870 u108 108) u116 116),Z5681,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2803 126),Z7144,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z641,(R Z4271 u90 90),Z641,Z641⟩,⟨(R Z1364 u28 28),(R Z5096 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2044 56),Z5994,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7440 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3563,(R Z7754 u28 28),Z165⟩,⟨Z804,Z4562,Z804,Z804⟩,⟨Z1606,(R Z5330 u90 90),Z1606,Z1606⟩,⟨Z2401,Z6772,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z336 7),Z3783,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u52 Z989 52),(R Z4791 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1760,Z5524,Z1760,Z1760⟩,⟨(R u52 Z2620 52),Z6947,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,⟨(R u7 Z1149 7),Z4986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,Z5725,Z1920,Z1920⟩,⟨(R u127 Z2868 127),Z7240,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u46 Z670 46),Z4315,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1426,(R Z5130 u84 84),Z1426,Z1426⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨Z3352,Z7500,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43463 ok43463)
