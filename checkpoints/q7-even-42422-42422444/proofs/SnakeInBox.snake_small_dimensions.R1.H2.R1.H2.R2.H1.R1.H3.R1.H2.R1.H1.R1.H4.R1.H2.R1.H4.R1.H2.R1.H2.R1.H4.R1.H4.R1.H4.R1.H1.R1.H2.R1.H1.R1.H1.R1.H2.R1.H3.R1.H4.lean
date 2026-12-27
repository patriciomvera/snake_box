import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976068271767559) (lf 936823495592640520) (lf 90117)) (node (lf 3288703019) (lf 8633850937998068514856) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 1008905279289163828) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 8855446078252865290324) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112161730035853) (lf 6641602569237720039448) (lf 7453367392674450538516) (lf 112161730035853)) (node (lf 12148048020) (lf 8265060171711282511912) (lf 12148048020) (lf 12148048020)) (node (lf 1558297154224209946) (lf 954863185017077814) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 1130493675550572552) (lf 3359035) (lf 3359035))) (node (node (lf 14563877001) (lf 8486421091800106762264) (lf 7969930278730879074340) (lf 14563877001)) (node (lf 15235342531) (lf 837764095402262572) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118569510) (lf 1035930175722520634) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408231) (lf 1130534359360454692) (lf 3408231) (lf 3408231))) (node (node (lf 88859811084653856798556166) (lf 8855247889082935050268) (lf 7969930297422576746566) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 8486322028001467220020) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 963886874261880904) (lf 132507192090855) (lf 132507192090855)) (node (lf 1080956277062172679) (lf 7969624018563054534664) (lf 1080956277062172679) (lf 1080956277062172679)))) (node (node (node (lf 1089541) (lf 119853479051275) (lf 7453151215494289850380) (lf 1089541)) (node (lf 4228259887) (lf 810740300359565352) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217428) (lf 837769591081353270) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293449) (lf 8855419057754612645974) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 8043591147639215128600) (lf 792724797103849494) (lf 12013707411)) (node (lf 3691421737) (lf 8486466136592473571368) (lf 3691421737) (lf 3691421737)) (node (lf 14832803997) (lf 8634085132875273601078) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 1130494775330652172) (lf 3211591) (lf 3211591))) (node (node (lf 1286297) (lf 8265123213309972791320) (lf 7305793449980110340134) (lf 1286297)) (node (lf 116561454579844) (lf 1035922479140896812) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273498697) (lf 1080969471201968192) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 138000118562858) (lf 3424627) (lf 3424627))) (node (node (lf 3288670247) (lf 8486367050803601473564) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 7896071253637961613364) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789224625) (lf 123152013983816) (lf 132506789224625) (lf 132506789224625)) (node (lf 954862082686615563) (lf 891787497707847688) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 13221798021) (lf 1080992560946429963) (lf 909804095509053452) (lf 13221798021)) (node (lf 91882494649641645491191824) (lf 7822257249148155150376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441748167) (lf 8265006136212335362102) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195163) (lf 1008926171754922074) (lf 3195163) (lf 3195163))) (node (node (lf 99516071190661) (lf 8486322012608304431128) (lf 972886377069330454) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 1080956277062664232) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556769360) (lf 8043645209526441345082) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424597) (lf 137999715434518) (lf 3424597) (lf 3424597))) (node (node (lf 11208532131) (lf 1035911485635477528) (lf 1071947978162028582) (lf 11208532131)) (node (lf 44535120453701) (lf 8855392013067104190508) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 8265105220901695832128) (lf 7449960523) (lf 7449960523)) (node (lf 702645106632753163) (lf 138004682096702) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 92919941079177) (lf 8855392004271011168284) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 1080962874132201524) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8265105227498765598796) (lf 2056403) (lf 2056403)) (node (lf 864793387331960843) (lf 7231871349203642138632) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 11275411588) (lf 6346436649659320827928) (lf 8781541968785162420236) (lf 11275411588)) (node (lf 12550840499) (lf 8633941009990616088616) (lf 12550840499) (lf 12550840499)) (node (lf 53332287234073) (lf 7822338321638029361206) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244331) (lf 8855491120846208843872) (lf 3244331) (lf 3244331))) (node (node (lf 10256777044238889312274) (lf 864774698050256920) (lf 747687702258040868) (lf 10256777044238889312274)) (node (lf 11732696719620923899950) (lf 8633886968994110799916) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15772442787) (lf 8855355991966666555450) (lf 15772442787) (lf 15772442787)) (node (lf 3244383) (lf 16844832794) (lf 3244383) (lf 3244383))) (node (node (lf 55528894275589) (lf 8855193845887406506012) (lf 108857959956542) (lf 55528894275589)) (node (lf 57730333810761) (lf 1053936877919043628) (lf 57730333810761) (lf 57730333810761)) (node (lf 925797) (lf 1053947873035321408) (lf 925797) (lf 925797)) (node (lf 837755296490422283) (lf 1130522267685158992) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 58827831894059) (lf 85770363502620) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 8634031088580233429044) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8855473095452583051340) (lf 16577781975) (lf 16577781975)) (node (lf 1035933474257109003) (lf 74773099429896) (lf 1035933474257109003) (lf 1035933474257109003))))) (node (node (node (node (lf 548875) (lf 981901273039798283) (lf 8781623031379431981064) (lf 548875)) (node (lf 3020201997) (lf 6862999535715749363752) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522515988) (lf 1008905281033994292) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 1080980466318475348) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 8043555118842196099096) (lf 7969885233938512265236) (lf 647215)) (node (lf 4228309015) (lf 918826691416653864) (lf 4228309015) (lf 4228309015)) (node (lf 1126020867820241098) (lf 8486466144289054965814) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522875) (lf 137997836599304) (lf 3522875) (lf 3522875))) (node (node (lf 10404369013426299748362) (lf 8265096191712208519192) (lf 765703202426667046) (lf 10404369013426299748362)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 8634112156672061128762) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539303) (lf 1130512369261789222) (lf 3539303) (lf 3539303))) (node (node (lf 100616656707747) (lf 7822239228152575868956) (lf 8560262136579375169606) (lf 100616656707747)) (node (lf 1053962173263995074) (lf 7084387492795500675124) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16108085478) (lf 116556688949320) (lf 16108085478) (lf 16108085478)) (node (lf 819749693805658123) (lf 6493920521460625080328) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 4630585349) (lf 119855223881739) (lf 8559955859918876213260) (lf 4630585349)) (node (lf 7449468971) (lf 7527091329569755938856) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 8043618185729653817398) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 8855446079352376918102) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 8633886957998994522136) (lf 1044926379994693654) (lf 29139004497941)) (node (lf 3691323417) (lf 8265123222106065813544) (lf 3691323417) (lf 3691323417)) (node (lf 53332690034767) (lf 1053942375477182518) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 1130511268005314572) (lf 3342663) (lf 3342663))) (node (node (lf 1843353) (lf 8855419023669752184856) (lf 7674737338654227218470) (lf 1843353)) (node (lf 56630687883331) (lf 7896125292435443646508) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227529) (lf 8043699256020504772672) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 1130512369932877872) (lf 3252619) (lf 3252619))) (node (node (lf 7046766631) (lf 981870486714122268) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 8486367063997741006900) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506722107568) (lf 128649974808648) (lf 132506722107568) (lf 132506722107568)) (node (lf 1080962874132037643) (lf 936823494652674056) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 581639) (lf 6641530511643681980440) (lf 1071933684510310412) (lf 581639)) (node (lf 132504104607917) (lf 837761896379007016) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254427492550) (lf 8855301946572114755638) (lf 135254427492550) (lf 135254427492550)) (node (lf 3440925) (lf 119855223963738) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670533) (lf 7084387477402337886232) (lf 127550328913942) (lf 117108525670533)) (node (lf 11584834533905444192282) (lf 1053934680238014504) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272273) (lf 8633941019886220738618) (lf 15101272273) (lf 15101272273)) (node (lf 3359063) (lf 16844832790) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 6346436651858344083484) (lf 7969876242132420296752) (lf 11476983971)) (node (lf 48933703852103) (lf 8486466138791496826924) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 8855401031261475225664) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 837753097467133963) (lf 138001863393348) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 128104447402121) (lf 8486466129995403804700) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395977) (lf 8043699249423435006004) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 963882478899740748) (lf 1728691) (lf 1728691)) (node (lf 963872580610506763) (lf 747672311242735624) (lf 963872580610506763) (lf 963872580610506763)))) (node (node (node (lf 221195) (lf 7084306412609045069848) (lf 891794094777614356) (lf 221195)) (node (lf 12282388643) (lf 954855485617012776) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 918834386253217846) (lf 15101272279) (lf 15101272279)) (node (lf 3244337) (lf 126452293746788) (lf 3244337) (lf 3244337))) (node (node (lf 1253401) (lf 864774699795087384) (lf 747687704405524516) (lf 1253401)) (node (lf 175926223028272) (lf 7527091331768779194412) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 8043744288718243676218) (lf 7047258181) (lf 7047258181)) (node (lf 3408225) (lf 138002668584986) (lf 3408225) (lf 3408225))) (node (node (lf 99517413499043) (lf 8486276978811053899804) (lf 7969885260326791331908) (lf 99517413499043)) (node (lf 99135754527527676485877828) (lf 8855473077860397006892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 827437) (lf 8855473088855513284672) (lf 827437) (lf 827437)) (node (lf 954848888546885643) (lf 138003205570648) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 90068884532267569981440010) (lf 1080949680932519964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 8265105214304626065460) (lf 5704933395) (lf 5704933395)) (node (lf 16510681304) (lf 8043744303011894837332) (lf 16510681304) (lf 16510681304)) (node (lf 119852807815179) (lf 7674728314962298044424) (lf 119852807815179) (lf 119852807815179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556688949259) (lf 666609712409772044) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 7822230227550390878248) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237843) (lf 98964503035956) (lf 121510599237843) (lf 121510599237843)) (node (lf 3293443) (lf 1035944470984310868) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 8855211858086892765208) (lf 972858889681436692) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 954855486690852904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 8265123229802647207990) (lf 15101305051) (lf 15101305051)) (node (lf 3309887) (lf 1130517864806744072) (lf 3309887) (lf 3309887))) (node (node (lf 156132597514252) (lf 8855392002071987912728) (lf 7969786164642314584102) (lf 156132597514252)) (node (lf 55531042054213) (lf 864785693166534700) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 918839882200711232) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539307) (lf 1130531060959739942) (lf 3539307) (lf 3539307))) (node (node (lf 1035927981128999074) (lf 8486322014807327686684) (lf 936859779476357194) (lf 1035927981128999074)) (node (lf 44535388921869) (lf 7896044232040197341236) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 1035945568885194824) (lf 7584210993) (lf 7584210993)) (node (lf 918828887084204043) (lf 7674512142180183867400) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 10000343173) (lf 1080987063388209163) (lf 909804095509020684) (lf 10000343173)) (node (lf 1450033) (lf 8264961092519480180776) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8633913996089433210934) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 1080981565830103126) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 7084369463003828371480) (lf 118753161887766) (lf 46732801122309)) (node (lf 4362412057) (lf 981877086199955496) (lf 4362412057) (lf 4362412057)) (node (lf 52232909938767) (lf 8855473083357955145782) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440973) (lf 1130534357749841932) (lf 3440973) (lf 3440973))) (node (node (lf 15101075613) (lf 8634085116382599184408) (lf 909818390502785062) (lf 15101075613)) (node (lf 98531217821735768226848774) (lf 8633995055385167888428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960348811304) (lf 8043735284817523802176) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3416479) (lf 1130534360165761072) (lf 3416479) (lf 3416479))) (node (node (lf 2751766537) (lf 1080949679992668188) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 918833285130944564) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 126452293746760) (lf 811059) (lf 811059)) (node (lf 918834384642424843) (lf 7231862342004387381256) (lf 918834384642424843) (lf 918834384642424843)))) (node (node (node (lf 40134926082057) (lf 7895909108658213191704) (lf 7453250294686092181516) (lf 40134926082057)) (node (lf 131954281685164) (lf 864783492264230952) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603593) (lf 963870381587365942) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 1053962168028708954) (lf 3162407) (lf 3162407))) (node (node (lf 7822122132367603810436) (lf 8855274908481676066840) (lf 882796790993436698) (lf 7822122132367603810436)) (node (lf 35738356244527) (lf 810742495758942252) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 963872580610621498) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 138002668584982) (lf 3490135) (lf 3490135))) (node (node (lf 15235113123) (lf 756690504137375772) (lf 936845485825196080) (lf 15235113123)) (node (lf 48933166964745) (lf 8634058105779951190060) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764498763978) (lf 8486484164185122619456) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 963853888912556043) (lf 138001997611078) (lf 963853888912556043) (lf 963853888912556043))) (node (node (lf 128104984289417) (lf 8486484144393913319452) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750363153) (lf 8633995059783214399540) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 981896877409255500) (lf 8523800663) (lf 8523800663)) (node (lf 1080966172666970123) (lf 7305703361494888349704) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 42334217805837) (lf 7895963151853741735960) (lf 7231862348601457147924) (lf 42334217805837)) (node (lf 1482805) (lf 92365688209448) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 918834387998048310) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473717) (lf 8855491124144743727206) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 1008889885857742872) (lf 8560081973902582349860) (lf 48929945346057)) (node (lf 5033730115) (lf 8264961094718503436332) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8265123232001670463546) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 138004682096666) (lf 3539297) (lf 3539297))) (node (node (lf 99517413499013) (lf 810733699665920028) (lf 7969930296323065118788) (lf 99517413499013)) (node (lf 58829979639883) (lf 7084369478396991160372) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 1080969472141819968) (lf 62129856929895) (lf 62129856929895)) (node (lf 85768618082315) (lf 5460866824533992112136) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 102266125508770) (lf 774711499716657192) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916739) (lf 8855401024664405458996) (lf 14295916739) (lf 14295916739)) (node (lf 1900760) (lf 8855401042256591503444) (lf 1900760) (lf 1900760)) (node (lf 126450682888203) (lf 8781532959386884407304) (lf 126450682888203) (lf 126450682888203))))) (node (node (node (node (lf 1335443) (lf 1053959967663112203) (lf 6493920523659648335884) (lf 1335443)) (node (lf 95119165653132) (lf 810740298614734888) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510599237781) (lf 8855491096656953032756) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 8265123247394833252438) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 810731500642664472) (lf 747687700647411734) (lf 1204243)) (node (lf 135252212596902) (lf 954855488435683368) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305045) (lf 8855419040162426601526) (lf 15101305045) (lf 15101305045)) (node (lf 3506497) (lf 1130534357481406472) (lf 3506497) (lf 3506497))) (node (node (lf 14832345237) (lf 963853889852588056) (lf 891803990382592038) (lf 14832345237)) (node (lf 117111747289221) (lf 864785694911365164) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1008911876090298432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309935) (lf 1130511270018580522) (lf 3309935) (lf 3309935))) (node (node (lf 26940786663461) (lf 7822284264148849655836) (lf 1044949469739335760) (lf 26940786663461)) (node (lf 114912724082885) (lf 8855274923874838855732) (lf 114912724082885) (lf 114912724082885)) (node (lf 7583965233) (lf 119853479051336) (lf 7583965233) (lf 7583965233)) (node (lf 94566456066059) (lf 747672307484508168) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 11074117765) (lf 131948912345099) (lf 765688905285713932) (lf 11074117765)) (node (lf 62126769446953) (lf 8855256902879259574312) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 7527136373262611120182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 1080981566769725526) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 7896026202248525037592) (lf 909834881834975254) (lf 117108525670547)) (node (lf 1405158271735889944) (lf 8855446054063609479208) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 1843297) (lf 1080963974583681078) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 137998641905684) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 1053925882802765848) (lf 972868785286086694) (lf 2617548835)) (node (lf 15436669122) (lf 8043735273822407524396) (lf 15436669122) (lf 15436669122)) (node (lf 16175145129) (lf 8634031095177303195712) (lf 16175145129) (lf 16175145129)) (node (lf 3441023) (lf 138002668585022) (lf 3441023) (lf 3441023))) (node (node (lf 57727649128457) (lf 8265096193911231774748) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 1008905279020531764) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 8486457149184428113996) (lf 2023651) (lf 2023651)) (node (lf 1035927976698888203) (lf 738665111987978248) (lf 1035927976698888203) (lf 1035927976698888203)))) (node (node (node (lf 79791760605869319544422404) (lf 8486204919017992585240) (lf 7969876222341210996748) (lf 79791760605869319544422404)) (node (lf 3691421747) (lf 8043645199630836695080) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 1035927976699035702) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 1080987063388242016) (lf 3309863) (lf 3309863))) (node (node (lf 7822230220957885309060) (lf 7822284261949826400280) (lf 118753161887770) (lf 7822230220957885309060)) (node (lf 69823216705591) (lf 8043591158634331406380) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1053944574500208698) (lf 15772475619) (lf 15772475619)) (node (lf 3440987) (lf 137999715434522) (lf 3440987) (lf 3440987))) (node (node (lf 29140078370853) (lf 8043537106642709839900) (lf 972885277557686334) (lf 29140078370853)) (node (lf 44535120437257) (lf 8634085127377715462188) (lf 44535120437257) (lf 44535120437257)) (node (lf 925803) (lf 8486511185782886891584) (lf 925803) (lf 925803)) (node (lf 1080947480969019403) (lf 1130522267282505802) (lf 1080947480969019403) (lf 1080947480969019403))) (node (node (lf 1044928033423917192) (lf 1008892086894460956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131956429430988) (lf 8043735278220454035508) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986667575) (lf 1053954470105088076) (lf 7986667575) (lf 7986667575)) (node (lf 963875879145439243) (lf 882780298319216648) (lf 963875879145439243) (lf 963875879145439243)))) (node (node (node (lf 112711552835717) (lf 8486258962213521129496) (lf 765693306822017044) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 92367433039912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 954863183272247350) (lf 1794139) (lf 1794139)) (node (lf 3178809) (lf 1130480481410842632) (lf 3178809) (lf 3178809))) (node (node (lf 5972893705) (lf 83571340017688) (lf 7969876235535350530084) (lf 5972893705)) (node (lf 14161584323) (lf 8855256905078282829868) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 981886981804605498) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 1130511269615927332) (lf 3457381) (lf 3457381))) (node (node (lf 810742502202318980) (lf 8043591149838238384156) (lf 8560262135479863541828) (lf 810742502202318980)) (node (lf 99740291233317385788735498) (lf 7896026217641687826484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 112156897542216) (lf 69826438324327) (lf 69826438324327)) (node (lf 774711497837576203) (lf 7231754255613330292744) (lf 774711497837576203) (lf 774711497837576203))) (node (node (lf 128655344099490) (lf 8043555127638289121320) (lf 128655344099490) (lf 128655344099490)) (node (lf 14430134419) (lf 8486484157588052852788) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 8855419056655101018196) (lf 2056413) (lf 2056413)) (node (lf 1008918473160097803) (lf 8560181037701221892104) (lf 1008918473160097803) (lf 1008918473160097803)))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767563) (lf 8560226073697495678984) (lf 155653)) (node (lf 24741897609229) (lf 8855211866882985787432) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 8486511179185817124916) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563509310) (lf 1008922873220038740) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 918828892453707908) (lf 6715389545532692463640) (lf 7674728321559367811092) (lf 918828892453707908)) (node (lf 1499191) (lf 918826689671823400) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 8043744286519220420662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391803) (lf 1130494775062216712) (lf 3391803) (lf 3391803))) (node (node (lf 118757524668552) (lf 8855355973274968883224) (lf 936838888755429412) (lf 118757524668552)) (node (lf 14161633475) (lf 8633913990591875072044) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1053944574500438074) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424615) (lf 1130496976098770982) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120682653817520134) (lf 810733703289798684) (lf 936857580453101638) (lf 88859811120682653817520134)) (node (lf 119860459299010) (lf 8633895980591412068404) (lf 119860459299010) (lf 119860459299010)) (node (lf 131957436268774) (lf 1008922871206674504) (lf 131957436268774) (lf 131957436268774)) (node (lf 1080956277062172683) (lf 666607513118081032) (lf 1080956277062172683) (lf 1080956277062172683)))) (node (node (node (lf 872488965) (lf 1035947767908483083) (lf 7674512144379207122956) (lf 872488965)) (node (lf 7449485359) (lf 6863008542915004121128) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 7527109351664846848054) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326217) (lf 981902374967394390) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 8264952076524132401176) (lf 91263626166294) (lf 14161191059)) (node (lf 3691421721) (lf 8634040089182418419752) (lf 3691421721) (lf 3691421721)) (node (lf 14832738461) (lf 8855446061760190873654) (lf 14832738461) (lf 14832738461)) (node (lf 3227975) (lf 1130496974353940492) (lf 3227975) (lf 3227975))) (node (node (lf 1581213) (lf 981868288362102808) (lf 7674728331454972461094) (lf 1581213)) (node (lf 116561924366468) (lf 1053936877918814252) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731273498665) (lf 105561572573248) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473779) (lf 1130531061228175402) (lf 3473779) (lf 3473779))) (node (node (lf 26940786663433) (lf 8855301932278463594524) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 8043645206227906461748) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957392) (lf 1080987063388209224) (lf 132507124957392) (lf 132507124957392)) (node (lf 963869282075574283) (lf 936823494652641288) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 73735) (lf 128651317035019) (lf 936825693675929612) (lf 73735)) (node (lf 91882494649641645491159056) (lf 7896044225443127574568) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 864791190724673590) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 1035947767908565082) (lf 3244315) (lf 3244315))) (node (node (lf 117108257235077) (lf 8633895965198249279512) (lf 1044943972181000214) (lf 117108257235077)) (node (lf 1414164371814629402) (lf 92367433269288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709890961617) (lf 8265006138411358617658) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473749) (lf 137999849668630) (lf 3473749) (lf 3473749))) (node (node (lf 11476967587) (lf 8855491081263790243864) (lf 972874282441359408) (lf 11476967587)) (node (lf 48933166964805) (lf 954857687458938924) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960491) (lf 963875880085143616) (lf 7449960491) (lf 7449960491)) (node (lf 756688302966505483) (lf 1130512371275055172) (lf 756688302966505483) (lf 756688302966505483))) (node (node (lf 128104447402149) (lf 954848891365916700) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 98964502806580) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 963882477154910284) (lf 2056371) (lf 2056371)) (node (lf 102259413696523) (lf 7305658325498614562824) (lf 102259413696523) (lf 102259413696523)))) (node (node (node (lf 92369178402948) (lf 6641584554839210524696) (lf 8560199054298754662412) (lf 92369178402948)) (node (lf 12148170915) (lf 8855301938875533361192) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 7896125297933001785398) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309867) (lf 1080987064327864416) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546404981246148614) (lf 8486367048604578218008) (lf 7305658340891777351716) (lf 84023517546404981246148614)) (node (lf 11732696719070832541742) (lf 8855247897879028072492) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6778806341) (lf 954865382295502906) (lf 6778806341) (lf 6778806341)) (node (lf 3277151) (lf 138001863180314) (lf 3277151) (lf 3277151))) (node (node (lf 88255274378863047984037892) (lf 756690507761254428) (lf 972891874627551294) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 1080958476085919788) (lf 48933703852041) (lf 48933703852041)) (node (lf 925773) (lf 1080969471202197568) (lf 925773) (lf 925773)) (node (lf 864776894657298443) (lf 138002668699728) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 90067113590792198824411146) (lf 8634112140179386712092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 8855392017465150701620) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8855491109851092566092) (lf 16577781943) (lf 16577781943)) (node (lf 1053947873035026443) (lf 1044909887320473608) (lf 1053947873035026443) (lf 1053947873035026443))))) (node (node (node (node (lf 286739) (lf 116554944118795) (lf 1044909887320735752) (lf 286739)) (node (lf 97318390292645) (lf 7084360464600666636328) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 1035926877187637300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 116556689080404) (lf 3227907) (lf 3227907))) (node (node (lf 9961593105863934033926) (lf 8264916047727113371672) (lf 8560181044298291658772) (lf 9961593105863934033926)) (node (lf 3691307031) (lf 7896161319033439420456) (lf 3691307031) (lf 3691307031)) (node (lf 137453719216338) (lf 8634040096878999814198) (lf 137453719216338) (lf 137453719216338)) (node (lf 3162431) (lf 1130511267736879112) (lf 3162431) (lf 3162431))) (node (node (lf 1286173) (lf 954846690597830680) (lf 792724798043455526) (lf 1286173)) (node (lf 46734143692867) (lf 7896071249239915102252) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608413863) (lf 1035930177333149754) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178857) (lf 1130514568285077542) (lf 3178857) (lf 3178857))) (node (node (lf 127005875314855) (lf 7896026204447548293148) (lf 8781623065464292442182) (lf 127005875314855)) (node (lf 128657491845314) (lf 837768491569725492) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040935654) (lf 981902372551442504) (lf 16040935654) (lf 16040935654)) (node (lf 837764092583575559) (lf 666607515802435592) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 2483134469) (lf 123152013983755) (lf 8781316788803793485836) (lf 2483134469)) (node (lf 4228243495) (lf 7822239234749645635624) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721043) (lf 8264979114614571089974) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162383) (lf 1008923972731666518) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 8855247886883911794712) (lf 107756703432726) (lf 46731190542357)) (node (lf 4362510377) (lf 981877084455125032) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701915) (lf 1080963973644058678) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408201) (lf 1130512367516958732) (lf 3408201) (lf 3408201))) (node (node (lf 1843393) (lf 981868290106933272) (lf 7969885243834116915238) (lf 1843393)) (node (lf 98530627489893313900199942) (lf 8265060173910305767468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 918839883811356736) (lf 57731139051561) (lf 57731139051561)) (node (lf 3449251) (lf 1130514568956166192) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 1008892084880998428) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769868) (lf 8633941016587685855284) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974947) (lf 131948912345160) (lf 974947) (lf 974947)) (node (lf 98964502642699) (lf 972852292208508936) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 1122313) (lf 6715317487938654404632) (lf 7453232280287582666764) (lf 1122313)) (node (lf 132504104607913) (lf 8633913988392851816488) (lf 132504104607913) (lf 132504104607913)) (node (lf 135254360342726) (lf 864791192469504054) (lf 135254360342726) (lf 135254360342726)) (node (lf 3490077) (lf 8855473103149164445786) (lf 3490077) (lf 3490077))) (node (node (lf 117110136348821) (lf 8043618169236979400728) (lf 130849266450454) (lf 117110136348821)) (node (lf 16778748082) (lf 1080956278002286632) (lf 16778748082) (lf 16778748082)) (node (lf 123709823844560) (lf 864793391492759610) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408215) (lf 138001863180310) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 6641584557038233780252) (lf 7674737344151785357360) (lf 12013854883)) (node (lf 57729796874311) (lf 8855401020266358947884) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 963875881829974080) (lf 131407411962059) (lf 131407411962059)) (node (lf 864774695634010123) (lf 1130534361507938372) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 97318121808009) (lf 8855401011470265925660) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 8265060178308352278580) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126035161941164210) (lf 8265123241897275113548) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 981886979388424203) (lf 8560036922513145774088) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 352267) (lf 756688305114120216) (lf 936830091722407956) (lf 352267)) (node (lf 12282388627) (lf 963862685005971496) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509721) (lf 8486421108292781178934) (lf 123709622509721) (lf 123709622509721)) (node (lf 3309873) (lf 1080992560946430052) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 918817891968155672) (lf 8560036937906308562980) (lf 13745439023113)) (node (lf 1581232) (lf 7822239236948668891180) (lf 1581232) (lf 1581232)) (node (lf 57731139018789) (lf 8265105217603160948794) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 138003205521434) (lf 3440993) (lf 3440993))) (node (node (lf 99517413531813) (lf 8633850931400998748188) (lf 891820484667686980) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 8855491092258906521644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 630829) (lf 1035933475868033088) (lf 630829) (lf 630829)) (node (lf 963856087935844363) (lf 1130534362850115672) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 129204227498147) (lf 6641602578033813061672) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107619411) (lf 963869283015376948) (lf 6107619411) (lf 6107619411)) (node (lf 2015464) (lf 8265105231896812109908) (lf 2015464) (lf 2015464)) (node (lf 123151745351691) (lf 7969876220142187741192) (lf 123151745351691) (lf 123151745351691))))) (node (node (node (node (lf 1204357) (lf 981902372551442443) (lf 6051198665889813790732) (lf 1204357)) (node (lf 792728653582860428) (lf 7896017203845363302440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 8634112153373526245428) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 8855491114249139077204) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 6715425574329711493144) (lf 1071938082557378580) (lf 3288473609)) (node (lf 12282380454) (lf 8486457129393218813992) (lf 12282380454) (lf 12282380454)) (node (lf 14832853205) (lf 981884781036519478) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 1130522262853320712) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 954846692342661144) (lf 792724800190939174) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 8486367059599694495788) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 954868679756546112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178861) (lf 1130534359494672422) (lf 3178861) (lf 3178861))) (node (node (lf 126456052383911) (lf 8855256896282189807644) (lf 972891875030270032) (lf 126456052383911)) (node (lf 42336231399437) (lf 8264979113515059462196) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 1080981565829988424) (lf 62129856913489) (lf 62129856913489)) (node (lf 954857684640038923) (lf 7969660047360073564168) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 11074084997) (lf 123153758814219) (lf 936825693675896844) (lf 11074084997)) (node (lf 35737416605737) (lf 819747497869492264) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 8855274924974350483510) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 117656200708182) (lf 3293455) (lf 3293455))) (node (node (lf 99516071190675) (lf 819738699897421848) (lf 6308741142) (lf 99516071190675)) (node (lf 11511056562061215858712) (lf 1008898682219397160) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 69825364451415) (lf 1035927978309894198) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457357) (lf 137998641578004) (lf 3457357) (lf 3457357))) (node (node (lf 15101075609) (lf 8855446045267516456984) (lf 7969930279830390702118) (lf 15101075609)) (node (lf 98531217821735768159698950) (lf 8855355984270085161004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145191) (lf 8265096213702441074752) (lf 16175145191) (lf 16175145191)) (node (lf 3359103) (lf 138001863180350) (lf 3359103) (lf 3359103))) (node (node (lf 7046766629) (lf 85770363273244) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 954862082686779444) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 1080992560946430024) (lf 679987) (lf 679987)) (node (lf 981884780365135883) (lf 7305649318299359805448) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 79790579942186610048679940) (lf 8043483061248158040088) (lf 7674611223571009454092) (lf 79790579942186610048679940)) (node (lf 131954281685160) (lf 7527136365566029725736) (lf 131954281685160) (lf 131954281685160)) (node (lf 48934106603545) (lf 981884780365283382) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211559) (lf 1080983765792981082) (lf 3211559) (lf 3211559))) (node (node (lf 7822230220957885309074) (lf 837753102030815256) (lf 972868784883023898) (lf 7822230220957885309074)) (node (lf 69823350956091) (lf 7527082324569524437036) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024067) (lf 981886979388538938) (lf 6913024067) (lf 6913024067)) (node (lf 3342681) (lf 16845094934) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 7527028272577902870556) (lf 1044931877553291312) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 8855419034664868462636) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126030764498763946) (lf 8855419045659984740416) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 981868287690473483) (lf 1130531063107223622) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 792726454291169416) (lf 1008892085149630492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 8855355988668131672116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 1008918473428697164) (lf 8523800631) (lf 8523800631)) (node (lf 102263037575179) (lf 7674638242969750470664) (lf 102263037575179) (lf 102263037575179)))) (node (node (node (lf 80999653353768227677749252) (lf 8043537104443686584344) (lf 7969732111551181389844) (lf 80999653353768227677749252)) (node (lf 3557187621) (lf 1035920280117641256) (lf 3557187621) (lf 3557187621)) (node (lf 14564368537) (lf 7896161326730020814902) (lf 14564368537) (lf 14564368537)) (node (lf 3506485) (lf 1053968765098475622) (lf 3506485) (lf 3506485))) (node (node (lf 5972893719) (lf 83569595187224) (lf 972867685371592740) (lf 5972893719)) (node (lf 5033746499) (lf 819749696892747820) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 981886980059775034) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309923) (lf 1130496975964553252) (lf 3309923) (lf 3309923))) (node (node (lf 810742502202319010) (lf 7527082315773431414812) (lf 936856480941473860) (lf 810742502202319010)) (node (lf 58829979607107) (lf 819754093060210740) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 954875276826345544) (lf 69826572574827) (lf 69826572574827)) (node (lf 1035913683047514123) (lf 6051162634893771505672) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 128654404575394) (lf 7527046293573482151976) (lf 128654404575394) (lf 128654404575394)) (node (lf 14295916691) (lf 963869284760207412) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 963886876946251860) (lf 2056427) (lf 2056427)) (node (lf 954875276826345483) (lf 7674737322161552801800) (lf 954875276826345483) (lf 954875276826345483))))) (node (node (node (node (lf 1597587) (lf 1080981565829988363) (lf 666609714825691148) (lf 1597587)) (node (lf 96768634421388) (lf 8486313014205142695976) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311307415701) (lf 1053941277307781172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 981902373222563926) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 7527082313574408159256) (lf 792723697592205334) (lf 1543675923)) (node (lf 16510279846) (lf 8043744278822639026216) (lf 16510279846) (lf 16510279846)) (node (lf 15101305037) (lf 981884782781349942) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1130484879725854732) (lf 3547567) (lf 3547567))) (node (node (lf 14832345229) (lf 8486466127796380549144) (lf 972868784883220518) (lf 14832345229)) (node (lf 116561924366530) (lf 918828887084433452) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870067985174806694) (lf 105559827742784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 1130512369530224682) (lf 3482023) (lf 3482023))) (node (node (lf 2751782949) (lf 7896071240443822080028) (lf 1071984262045827166) (lf 2751782949)) (node (lf 114912724082829) (lf 864790089333997620) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 1053962166686400584) (lf 132507192074449) (lf 132507192074449)) (node (lf 864790088797028363) (lf 792708304429301768) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 13221601413) (lf 8456536075) (lf 76969974906892) (lf 13221601413)) (node (lf 91880723694654925561987088) (lf 819747499614322728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511405016791359471638) (lf 7822284278442500816950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 1008926170010091610) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 8043600154838469885976) (lf 936856480001851414) (lf 117110136283283)) (node (lf 1405158271601672216) (lf 1008898683964227624) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 53332690018385) (lf 864793387868880954) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 137998642167828) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 1080947480969642008) (lf 8560262118987189125158) (lf 2885984291)) (node (lf 126458200121538) (lf 954857685714108460) (lf 126458200121538) (lf 126458200121538)) (node (lf 131957033582760) (lf 8855392024062220468288) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473791) (lf 138003205521470) (lf 3473791) (lf 3473791))) (node (node (lf 7046766601) (lf 954848889621086236) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 98962757976116) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 8855392030659290234956) (lf 2023635) (lf 2023635)) (node (lf 1053942375476805643) (lf 8560027915313891016712) (lf 1053942375476805643) (lf 1053942375476805643)))) (node (node (node (lf 79791760605869320014209030) (lf 8633778871607937433624) (lf 7453376395475658784780) (lf 79791760605869320014209030)) (node (lf 3959857203) (lf 8265006128515753967656) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 1053942375476953142) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 123153758847072) (lf 3326247) (lf 3326247))) (node (node (lf 47832447000599) (lf 7896071238244798824472) (lf 114355518177306) (lf 47832447000599)) (node (lf 69823216672815) (lf 8264952087519248678956) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1080966172667084858) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 137999849668634) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 8264898035527627112476) (lf 1044942872669356094) (lf 55528357437477)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 876645) (lf 8855446067257749012544) (lf 876645) (lf 876645)) (node (lf 756690501989793803) (lf 138002266046538) (lf 756690501989793803) (lf 756690501989793803))) (node (node (lf 1044931881915957384) (lf 1035913683048103964) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15034097868) (lf 8265096207105371308084) (lf 15034097868) (lf 15034097868)) (node (lf 2023655) (lf 1080976068271964236) (lf 2023655) (lf 2023655)) (node (lf 981890277923356683) (lf 891787497708175368) (lf 981890277923356683) (lf 981890277923356683)))) (node (node (node (lf 112711552966797) (lf 8633832914803465977880) (lf 792714904586289172) (lf 112711552966797)) (node (lf 12148162724) (lf 7822338313941447966760) (lf 12148162724) (lf 12148162724)) (node (lf 52232909840411) (lf 8486457137089800208438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227961) (lf 1130484879457419272) (lf 3227961) (lf 3227961))) (node (node (lf 10268876937) (lf 8043699234030272217112) (lf 7674737337554715590692) (lf 10268876937)) (node (lf 15235326147) (lf 819749698637578284) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1008908577824047162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 1130512369127571492) (lf 3506533) (lf 3506533))) (node (node (lf 1368103) (lf 810733701544968220) (lf 8781623064364780814404) (lf 1368103)) (node (lf 120410282221763) (lf 8043600170231632674868) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 1035940071326974024) (lf 69826438324303) (lf 69826438324303)) (node (lf 954855485616750603) (lf 7305541231908302716936) (lf 954855485616750603) (lf 954855485616750603))) (node (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 8634058110177997701172) (lf 14698569923) (lf 14698569923)) (node (lf 2048220) (lf 981901275455766612) (lf 2048220) (lf 2048220)) (node (lf 112156897542155) (lf 8781541966586139164680) (lf 112156897542155) (lf 112156897542155)))))) (node (node (node (node (node (lf 286725) (lf 112158642372619) (lf 972852292611670024) (lf 286725)) (node (lf 3020251173) (lf 774711503340535848) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 8634085131775761973300) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 1035944469373681748) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 7084324427007554584600) (lf 7969876226739257507860) (lf 385041)) (node (lf 4228309043) (lf 8633995053186144632872) (lf 4228309043) (lf 4228309043)) (node (lf 12765570287405265141786) (lf 8265105215404137693238) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440955) (lf 1130496974085505032) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 7896161310237346398232) (lf 972867685774458916) (lf 50031738724379)) (node (lf 15235375299) (lf 864785691287486508) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1080966172667314234) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 1130500274633703462) (lf 3457383) (lf 3457383))) (node (node (lf 88859811120685952419553286) (lf 7084369465202851627036) (lf 8560226107782356140102) (lf 88859811120685952419553286)) (node (lf 128656552321218) (lf 8855256909476329340980) (lf 128656552321218) (lf 128656552321218)) (node (lf 131957436268774) (lf 116554944118856) (lf 131957436268774) (lf 131957436268774)) (node (lf 92367432777739) (lf 6051198663690790535176) (lf 92367432777739) (lf 92367432777739)))) (node (node (node (lf 1409359877) (lf 1053962166686400523) (lf 7969660049559096819724) (lf 1409359877)) (node (lf 3154468903) (lf 7084369471799921393704) (lf 3154468903) (lf 3154468903)) (node (lf 990909030104334484) (lf 7822257256844736544822) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195149) (lf 1008923970986836054) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 810731502521712664) (lf 972868784883023894) (lf 1220629)) (node (lf 4362526761) (lf 8855401018067335692328) (lf 4362526761) (lf 4362526761)) (node (lf 8265136760400524181660) (lf 1008906380545622070) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260743) (lf 1130500272888872972) (lf 3260743) (lf 3260743))) (node (node (lf 1843357) (lf 8486484142194890063896) (lf 7969876236634862157862) (lf 1843357)) (node (lf 1630279) (lf 1080958476085690412) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 7822338327135587500096) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506547) (lf 1130534359763107882) (lf 3506547) (lf 3506547))) (node (node (lf 57727649128487) (lf 864776898818342940) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301325) (lf 8265006135112823734324) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124957360) (lf 123153758814280) (lf 132507124957360) (lf 132507124957360)) (node (lf 981883680853491723) (lf 972852292208476168) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 188423) (lf 131949851967499) (lf 76972122390540) (lf 188423)) (node (lf 106114751766697) (lf 8043618178033072422952) (lf 106114751766697) (lf 106114751766697)) (node (lf 118761685926086) (lf 8486367065097252634678) (lf 118761685926086) (lf 118761685926086)) (node (lf 3375389) (lf 1053962166686482522) (lf 3375389) (lf 3375389))) (node (node (lf 117110136316053) (lf 8855256894083166552088) (lf 936859778536783894) (lf 117110136316053)) (node (lf 1414164371814563866) (lf 1035920281728499752) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305049) (lf 864793389747929146) (lf 15101305049) (lf 15101305049)) (node (lf 3490133) (lf 138000118136854) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 1053925884144992280) (lf 7305793455477668479024) (lf 12013838499)) (node (lf 57729259987013) (lf 8043744281021662281772) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 8486466149786613104704) (lf 7181262891) (lf 7181262891)) (node (lf 774702701744422923) (lf 1130514570298343492) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 97318121824393) (lf 8043744272225569259548) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 7822338320538517733428) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8486466156383682871372) (lf 1859795) (lf 1859795)) (node (lf 918836583665713163) (lf 7674593206973476683784) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 11275534473) (lf 6715371531134182948888) (lf 81368021385236) (lf 11275534473)) (node (lf 12148170899) (lf 864783495888109608) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 8043699250522946633782) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178801) (lf 1053968763756265572) (lf 3178801) (lf 3178801))) (node (node (lf 10256777044238889312262) (lf 8633941001194523066392) (lf 7674593222366639472676) (lf 10256777044238889312262)) (node (lf 1581121) (lf 810742499382820908) (lf 1581121) (lf 1581121)) (node (lf 6778806309) (lf 8855392020763685584954) (lf 6778806309) (lf 6778806309)) (node (lf 3318163) (lf 138001997414426) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552483) (lf 7895981168451274506268) (lf 118753564753982) (lf 95119098552483)) (node (lf 57729796874249) (lf 94566456524844) (lf 57729796874249) (lf 57729796874249)) (node (lf 925741) (lf 105561572802624) (lf 925741) (lf 925741)) (node (lf 85766739034123) (lf 1130531063778312272) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 90068884478223274941366282) (lf 8855473069064303984668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 954862085505450036) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1053954471447314508) (lf 16577650871) (lf 16577650871)) (node (lf 1080969471201902603) (lf 7305793433487435923464) (lf 1080969471201902603) (lf 1080969471201902603))))) (node (node (node (node (lf 548883) (lf 1035944469373550603) (lf 1071931485487611912) (lf 548883)) (node (lf 97318390292621) (lf 810740296735686696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1053941275965554740) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 8634112170965712289876) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 774702705502683160) (lf 7674755343157132083220) (lf 1140957193)) (node (lf 7986405415) (lf 8043735271623384268840) (lf 7986405415) (lf 7986405415)) (node (lf 137453719216330) (lf 8855401025763917086774) (lf 137453719216330) (lf 137453719216330)) (node (lf 3244351) (lf 1130512367248523272) (lf 3244351) (lf 3244351))) (node (node (lf 15944730714125) (lf 8486457120597125791768) (lf 7231916401692590342182) (lf 15944730714125)) (node (lf 46734412161093) (lf 8043645201829859950636) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 1053944575842664506) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 1130517866820010022) (lf 3309929) (lf 3309929))) (node (node (lf 100066833784994) (lf 8264961085922410414108) (lf 1044943972181196870) (lf 100066833784994)) (node (lf 1679437) (lf 7527109350565335220276) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1008923970718318664) (lf 1974385) (lf 1974385)) (node (lf 864785690750451723) (lf 7231790284410349322248) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 4630814725) (lf 1035951066443415563) (lf 76969974874124) (lf 4630814725)) (node (lf 7449468967) (lf 7896026211044618059816) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 837769592960401462) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 1035945568885309526) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 810731504266543128) (lf 108856349278230) (lf 46732801155093)) (node (lf 4362510361) (lf 8634058103580927934504) (lf 4362510361) (lf 4362510361)) (node (lf 53332690001999) (lf 100064014663734) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457353) (lf 1130514566540247052) (lf 3457353) (lf 3457353))) (node (node (lf 12953297049) (lf 1008889886126374936) (lf 891803991993270310) (lf 12953297049)) (node (lf 98531217785703672605851654) (lf 918828888695078956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040680) (lf 8855355995265201438784) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3187075) (lf 138000521216048) (lf 3187075) (lf 3187075))) (node (node (lf 3288670245) (lf 85768618442780) (lf 3288670245) (lf 3288670245)) (node (lf 990904631520952460) (lf 8855301945472603127860) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 8456536136) (lf 974899) (lf 974899)) (node (lf 837769590141796363) (lf 6125057697579801018376) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 40133852274697) (lf 7084252369413516525592) (lf 7231889365801174908940) (lf 40133852274697)) (node (lf 105564995944616) (lf 8855274917277769089064) (lf 105564995944616) (lf 105564995944616)) (node (lf 1777753) (lf 918834384642572342) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 1035947769519194202) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283269) (lf 8264979098121896673304) (lf 882795691481792538) (lf 117110136283269)) (node (lf 137451504287914) (lf 6715425585324827770924) (lf 137451504287914) (lf 137451504287914)) (node (lf 1859683) (lf 918836583665827898) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 138001997414422) (lf 3424599) (lf 3424599))) (node (node (lf 15235080355) (lf 6715371533333206204444) (lf 7969885249331675054128) (lf 15235080355)) (node (lf 44535120453641) (lf 963864886713696300) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8265123235300205346880) (lf 131407411765419) (lf 131407411765419)) (node (lf 918817891967762443) (lf 1130514570432561222) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 128104984289445) (lf 8265123215508996046876) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 918833286741590068) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 981896875664425036) (lf 2023543) (lf 2023543)) (node (lf 102261292744715) (lf 8781415865796572561416) (lf 102261292744715) (lf 102261292744715)))) (node (node (node (lf 614411) (lf 7527028270378879615000) (lf 972858889278242836) (lf 614411)) (node (lf 12550824099) (lf 981877083783888936) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 8633995060882726027318) (lf 14564384921) (lf 14564384921)) (node (lf 3375413) (lf 128651317035108) (lf 3375413) (lf 3375413))) (node (node (lf 1677910037) (lf 954846689523990552) (lf 7305703376888051138596) (lf 1677910037)) (node (lf 1597507) (lf 7896026213243641315372) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 8855401027962940342330) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 16845094938) (lf 3490145) (lf 3490145))) (node (node (lf 95119098552453) (lf 6715425576528734748700) (lf 8560181070686570725444) (lf 95119098552453)) (node (lf 1663051) (lf 1053936879261270060) (lf 1663051) (lf 1663051)) (node (lf 13429734147099646853164) (lf 8855491103254022799424) (lf 13429734147099646853164) (lf 13429734147099646853164)) (node (lf 981870486713761803) (lf 138004279394398) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 129205167038635) (lf 6715389554328785485864) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 8486466143189543338036) (lf 14430150867) (lf 14430150867)) (node (lf 2015448) (lf 963886875201421396) (lf 2015448) (lf 2015448)) (node (lf 6711476231) (lf 882780300064096264) (lf 6711476231) (lf 6711476231))))) (node (node (node (node (lf 1335429) (lf 1008923970718318603) (lf 6124985642184786214924) (lf 1335429)) (node (lf 96768634470564) (lf 8043591156435308150824) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311307530389) (lf 8855473082258443518004) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 1053958869493825620) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 6862999526919656341528) (lf 8781695095570539806740) (lf 5435957257)) (node (lf 135252212596902) (lf 8634031081983163662376) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832853197) (lf 8486484158687564480566) (lf 14832853197) (lf 14832853197)) (node (lf 3375425) (lf 137997836861448) (lf 3375425) (lf 3375425))) (node (node (lf 156132597465100) (lf 8043744270026546003992) (lf 8560081975002093977638) (lf 156132597465100)) (node (lf 97926681079912863791333380) (lf 8633941012189639344172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 963875879145504832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162479) (lf 1130500274902138922) (lf 3162479) (lf 3162479))) (node (node (lf 126456052375714) (lf 819740902544556060) (lf 8560262142076933308496) (lf 126456052375714)) (node (lf 44535388872717) (lf 837768493448773684) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 117656200593480) (lf 62129856913457) (lf 62129856913457)) (node (lf 981879282806915083) (lf 666607517949919240) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 13221568645) (lf 126450683117579) (lf 738667307118837772) (lf 13221568645)) (node (lf 62125695672361) (lf 8486322021404397453352) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 837769594705231926) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 8855473100950141190230) (lf 3326223) (lf 3326223))) (node (node (lf 117108257235091) (lf 7527091320773662916632) (lf 127550328651798) (lf 117108257235091)) (node (lf 1405158271735988264) (lf 8486511172588747358248) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 69825364451407) (lf 8855491097756464660534) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178833) (lf 137998641610772) (lf 3178833) (lf 3178833))) (node (node (lf 123158188490904) (lf 1008889887871205400) (lf 936839988267057190) (lf 123158188490904)) (node (lf 127008023044291) (lf 918828890439909420) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 954868680830386240) (lf 132506789404841) (lf 132506789404841)) (node (lf 3383707) (lf 138001997414462) (lf 3383707) (lf 3383707))) (node (node (lf 3288670217) (lf 8486421093999130017820) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 963869282075738164) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 131949851967560) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1008906378532012043) (lf 7674584199774221926408) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 79791760533807327459983364) (lf 8264843990133075312664) (lf 7305793435686459179020) (lf 79791760533807327459983364)) (node (lf 1080969475564863656) (lf 7822284270745919422504) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287348809) (lf 1008906378532159542) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 1035951066443448416) (lf 3227943) (lf 3227943))) (node (node (lf 7822230218758660702340) (lf 864774696171208728) (lf 96763331870746) (lf 7822230218758660702340)) (node (lf 69823350956087) (lf 7822230229749414133804) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 1008908577555415098) (lf 6913024035) (lf 6913024035)) (node (lf 3359067) (lf 138004279394326) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 891820483057057854) (lf 1351717)) (node (lf 48933703852101) (lf 981879285223211052) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 981890280339488832) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 1008889885857349643) (lf 1130534361642156102) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 1044931881915957412) (lf 8486511165991677591580) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298487312) (lf 918833288486420532) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 8855446073854818779212) (lf 7986798679) (lf 7986798679)) (node (lf 918839882200645643) (lf 7969786148149640167432) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 81000834017446539126980612) (lf 8264898033328603856920) (lf 7305658332095684329492) (lf 81000834017446539126980612)) (node (lf 3557187605) (lf 1053934678895558696) (lf 3557187605) (lf 3557187605)) (node (lf 15101272217) (lf 8043735279319965663286) (lf 15101272217) (lf 15101272217)) (node (lf 3522869) (lf 1080990362862747750) (lf 3522869) (lf 3522869))) (node (node (lf 1677893641) (lf 1035911484024619032) (lf 7305793448880598712356) (lf 1677893641)) (node (lf 13356277955) (lf 8486322023603420708908) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 8634058113476532584506) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 1130500274499485732) (lf 3375461) (lf 3375461))) (node (node (lf 774711505958748292) (lf 7822230220953321111580) (lf 8560226106682844512324) (lf 774711505958748292)) (node (lf 99740291179273090748661770) (lf 7527091336166825705524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 963882476215304264) (lf 69826572574823) (lf 69826572574823)) (node (lf 1053928081825431563) (lf 6124949611188743929864) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 128655344107691) (lf 7822194198753371848744) (lf 128655344107691) (lf 128655344107691)) (node (lf 14698602707) (lf 8265123228703135580212) (lf 14698602707) (lf 14698602707)) (node (lf 2056411) (lf 8265123246295321624660) (lf 2056411) (lf 2056411)) (node (lf 963882476215304203) (lf 7969885227341442498568) (lf 963882476215304203) (lf 963882476215304203))))) (node (node (node (node (lf 1597603) (lf 117656200593419) (lf 7231790286609372577804) (lf 1597603)) (node (lf 3288719403) (lf 8633886966795087544360) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1080962875072053300) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 8486484176279750525014) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 7822230218754297856024) (lf 90164114522134) (lf 1812111379)) (node (lf 135252212596902) (lf 8265105207707556298792) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101304989) (lf 1008906378800791606) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 137998104707084) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 8855401009271242670104) (lf 91265773846566) (lf 121506572181645)) (node (lf 954875284410613892) (lf 954857684640268332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 1035933474257174592) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 1130514568553513002) (lf 3359091) (lf 3359091))) (node (node (lf 22542605918217) (lf 8265006121918684200988) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 7527136372163099492404) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 1080983764853276744) (lf 132507192074417) (lf 132507192074417)) (node (lf 98960878764043) (lf 74770951618568) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 11074183301) (lf 1053968763756265483) (lf 882782497342177292) (lf 11074183301)) (node (lf 91882494649641645491191848) (lf 7084387486198430908456) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038939215052822) (lf 7896071254737473241142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 8486511200076538052698) (lf 3293463) (lf 3293463))) (node (node (lf 99516339658901) (lf 8264961083723387158552) (lf 972885277557686294) (lf 99516339658901)) (node (lf 1531963) (lf 1035920280117870632) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 7822284280641524072506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375445) (lf 1130534358286712852) (lf 3375445) (lf 3375445))) (node (node (lf 6644080675) (lf 83571340247064) (lf 8781623047872106397734) (lf 6644080675)) (node (lf 15436792007) (lf 8486457131592242069548) (lf 15436792007) (lf 15436792007)) (node (lf 1925227) (lf 954868682575216704) (lf 1925227) (lf 1925227)) (node (lf 3506559) (lf 16845094974) (lf 3506559) (lf 3506559))) (node (node (lf 89464347790445215167578120) (lf 8486457122796149047324) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7449731147) (lf 1035926877187407924) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 954875279644983372) (lf 2023603) (lf 2023603)) (node (lf 1080963973643681803) (lf 6494001586253917896712) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 92369178402948) (lf 8855139800492854706200) (lf 7674737324360576057356) (lf 92369178402948)) (node (lf 3959873587) (lf 864783494143279144) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1080963973643829302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3506473) (lf 8855473106447699329120) (lf 3506473) (lf 3506473))) (node (node (lf 10256632912558071889926) (lf 8043645190834743672856) (lf 130849266450458) (lf 10256632912558071889926)) (node (lf 11732417495893935570990) (lf 810742497637990444) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007331) (lf 102263037689914) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 138000118136858) (lf 3490139) (lf 3490139))) (node (node (lf 55528894308389) (lf 756690506016423964) (lf 936857579513495614) (lf 55528894308389)) (node (lf 48933166948361) (lf 1008900882987483180) (lf 48933166948361) (lf 48933166948361)) (node (lf 876621) (lf 1008911878103760960) (lf 876621) (lf 876621)) (node (lf 810733698323546123) (lf 1130531063375659082) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 1044931881915941000) (lf 1053928081826021404) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16107839692) (lf 954862083760619572) (lf 16107839692) (lf 16107839692)) (node (lf 2023639) (lf 112158642569292) (lf 2023639) (lf 2023639)) (node (lf 1008911876090232843) (lf 936823494652968968) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 94568470126724) (lf 8855193843688383250456) (lf 972858889278570516) (lf 94568470126724)) (node (lf 12148162708) (lf 7896125290236420390952) (lf 12148162708) (lf 12148162708)) (node (lf 1558297154224275530) (lf 8634031089679745056822) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277113) (lf 137997836271624) (lf 3277113) (lf 3277113))) (node (node (lf 14563877013) (lf 8265060162915189489688) (lf 7969885242734605287460) (lf 14563877013)) (node (lf 13624729795) (lf 837764093523214380) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 8486511182484352008250) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 1130514568150859812) (lf 3539301) (lf 3539301))) (node (node (lf 56628540153895) (lf 8486313007608072929308) (lf 7674755370644922777670) (lf 56628540153895)) (node (lf 129206375243971) (lf 8264961099116549947444) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 1080976068271767624) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1008898681950502923) (lf 7453115184498247565320) (lf 1008898681950502923) (lf 1008898681950502923))) (node (node (lf 26941055131685) (lf 774711501595705384) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 8855419039062914973748) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 1008922871475208276) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035940071326973963) (lf 7674755336560062316552) (lf 1035940071326973963) (lf 1035940071326973963)))))) (node (node (node (node (node (lf 548869) (lf 963886874261880843) (lf 8560262102494514708488) (lf 548869)) (node (lf 26941055082509) (lf 6715425583125804515368) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 8855446060660679245876) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 1053958868151599188) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 7527046284777389129752) (lf 882786897133862932) (lf 647185)) (node (lf 4228309031) (lf 8855355982071061905448) (lf 4228309031) (lf 4228309031)) (node (lf 121510733439179) (lf 963870382527004726) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506491) (lf 1130500272620437512) (lf 3506491) (lf 3506491))) (node (node (lf 10404224881745549475850) (lf 8043735262827291246616) (lf 1044925280483524644) (lf 10404224881745549475850)) (node (lf 8338874188302428700867) (lf 7527136367765052981292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 102263037919290) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506535) (lf 137999849865254) (lf 3506535) (lf 3506535))) (node (node (lf 88859811120685952352403462) (lf 819740898920677404) (lf 972886377472131142) (lf 88859811120685952352403462)) (node (lf 128657491853515) (lf 819754096684089396) (lf 128657491853515) (lf 128657491853515)) (node (lf 16108085482) (lf 1080980466318344264) (lf 16108085482) (lf 16108085482)) (node (lf 810742494416699403) (lf 6124985639985762959368) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 2483101701) (lf 1080983764853276683) (lf 666609716973174796) (lf 2483101701)) (node (lf 4228243499) (lf 819747495990444072) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573102740) (lf 7896044233139708969014) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3244301) (lf 8486511197877514797142) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122323) (lf 8486313005409049673752) (lf 91265773649942) (lf 46732801122323)) (node (lf 4362526745) (lf 963862687690440744) (lf 4362526745) (lf 4362526745)) (node (lf 53332690034775) (lf 1035927976699265078) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 137998105034764) (lf 3293511) (lf 3293511))) (node (node (lf 1581209) (lf 8634058094784834912280) (lf 882796792738512934) (lf 1581209)) (node (lf 56630687899719) (lf 94566456295468) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 7896125303430559924288) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539315) (lf 138000520953904) (lf 3539315) (lf 3539315))) (node (node (lf 2751782921) (lf 954848888547246108) (lf 2751782921) (lf 2751782921)) (node (lf 990906280989769924) (lf 864790091213045812) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124760752) (lf 126450683117640) (lf 132507124760752) (lf 132507124760752)) (node (lf 98962757812235) (lf 882780298318921736) (lf 98962757812235) (lf 98962757812235)))) (node (node (node (lf 319495) (lf 6198808653873847435288) (lf 1044912086343434252) (lf 319495)) (node (lf 132503030833321) (lf 8264979106917989695528) (lf 132503030833321) (lf 132503030833321)) (node (lf 135254427492562) (lf 8633941017687197483062) (lf 135254427492562) (lf 135254427492562)) (node (lf 3391773) (lf 1080983764853358682) (lf 3391773) (lf 3391773))) (node (node (lf 99516339626117) (lf 819738703521300504) (lf 114355518177302) (lf 99516339626117)) (node (lf 1414162721943142426) (lf 8855491090059883266088) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305041) (lf 8486367067296275890234) (lf 15101305041) (lf 15101305041)) (node (lf 3539285) (lf 138000520839190) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 1080947481909264408) (lf 7674728336952530599984) (lf 15235063971)) (node (lf 40136939708425) (lf 963864884968865836) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 8634040102376557953088) (lf 61030076604459) (lf 61030076604459)) (node (lf 819738698689216523) (lf 1130517868833275972) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 128104984289447) (lf 963856088875843612) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412361) (lf 7896125296833490157620) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 8855401037858544992332) (lf 1859763) (lf 1859763)) (node (lf 954865381221548043) (lf 7969741112153366380552) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 106507) (lf 6862945483724127797272) (lf 882786895388655636) (lf 106507)) (node (lf 12550856883) (lf 918826688061177896) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 8265060179407863906358) (lf 14564384981) (lf 14564384981)) (node (lf 3211569) (lf 1080990361923141732) (lf 3211569) (lf 3211569))) (node (node (lf 10256777044238822162438) (lf 8855301930079440338968) (lf 7969741127546529169444) (lf 10256777044238822162438)) (node (lf 4362592305) (lf 819749695013699628) (lf 4362592305) (lf 4362592305)) (node (lf 55531981545509) (lf 954865384040333370) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375457) (lf 138002265882650) (lf 3375457) (lf 3375457))) (node (node (lf 99517145063587) (lf 774704904525938716) (lf 7674737355146901635140) (lf 99517145063587)) (node (lf 57730333745161) (lf 8634112148975479734316) (lf 57730333745161) (lf 57730333745161)) (node (lf 827469) (lf 8634112159970596012096) (lf 827469) (lf 827469)) (node (lf 918820090991050763) (lf 1130534362313244752) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 90068884532267570048622602) (lf 1035913684658733084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933443) (lf 8043744285419708792884) (lf 5704933443) (lf 5704933443)) (node (lf 16577798361) (lf 1080976069211586636) (lf 16577798361) (lf 16577798361)) (node (lf 105561572507659) (lf 7453367386077380771848) (lf 105561572507659) (lf 105561572507659))))) (node (node (node (node (lf 548899) (lf 1053958868151468043) (lf 666609712141336588) (lf 548899)) (node (lf 95119232770189) (lf 7527082322370501181480) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1080962874132430900) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 8855473099850629562452) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 8633850929201975492632) (lf 936830092662407188) (lf 3288473613)) (node (lf 34638307581975) (lf 8265096200508301541416) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453652033738) (lf 963870384271835190) (lf 137453652033738) (lf 137453652033738)) (node (lf 3277119) (lf 1130514566271811592) (lf 3277119) (lf 3277119))) (node (node (lf 156132597514260) (lf 8634031073187070640152) (lf 7305703377987562766374) (lf 156132597514260)) (node (lf 55530505183301) (lf 8265006130714777223212) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1080966173606936634) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 137999850127398) (lf 3342697) (lf 3342697))) (node (node (lf 126455112851618) (lf 819740900799725596) (lf 1071965570348073030) (lf 126455112851618)) (node (lf 44535388921925) (lf 7822257255745224917044) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211049) (lf 117654455763016) (lf 7584211049) (lf 7584211049)) (node (lf 94562832187403) (lf 7305577260705321746440) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 9463472261) (lf 1053965465221333003) (lf 882782497342144524) (lf 9463472261)) (node (lf 7449600047) (lf 8043600163634562908200) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8486340043499488362550) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 1053959967663226966) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 6863008534118911098904) (lf 114354578505750) (lf 46732801187861)) (node (lf 3557105689) (lf 8855419032465845207080) (lf 3557105689) (lf 3557105689)) (node (lf 69825498701911) (lf 8634112154473037873206) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 137998105296908) (lf 3195211) (lf 3195211))) (node (node (lf 15100780697) (lf 8486511163792654336024) (lf 8560181054193896308774) (lf 15100780697)) (node (lf 98531217821732469624815622) (lf 8486421102795223040044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 7896161332227578953792) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3219847) (lf 1130531061630828592) (lf 3219847) (lf 3219847))) (node (node (lf 26940786647049) (lf 1035913683047874588) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989720716) (lf 864790092957876276) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811091) (lf 1080990361923141704) (lf 811091) (lf 811091)) (node (lf 864791188308672523) (lf 6493992579054663139336) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 40134926016521) (lf 702645109585575960) (lf 7305676342096147333132) (lf 40134926016521)) (node (lf 131953275011240) (lf 837761898123837480) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348821) (lf 954863182198407222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 8855491117547673960538) (lf 3195173) (lf 3195173))) (node (node (lf 6641530511650192507012) (lf 8633913979596758794264) (lf 91263626166298) (lf 6641530511650192507012)) (node (lf 35738356244535) (lf 7084360466799689891884) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 954865381221662778) (lf 6913040483) (lf 6913040483)) (node (lf 3473751) (lf 138002265882646) (lf 3473751) (lf 3473751))) (node (node (lf 12013887651) (lf 7084306414808068325404) (lf 7969930285327948841008) (lf 12013887651)) (node (lf 57730333745223) (lf 981879283478380588) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207851638955) (lf 981890278594658368) (lf 129207851638955) (lf 129207851638955)) (node (lf 954846689523597323) (lf 1130517868967493702) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 128104447385737) (lf 981870487385358364) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 8486421107193269551156) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 8855419052257054507084) (lf 8523800679) (lf 8523800679)) (node (lf 1035930175722176523) (lf 7231916385199915925512) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1155085) (lf 7822176175558769311768) (lf 1044916484389912596) (lf 1155085)) (node (lf 12550824083) (lf 1008898681950765096) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 8855355989767643299894) (lf 15101272277) (lf 15101272277)) (node (lf 3391797) (lf 131949851967588) (lf 3391797) (lf 3391797))) (node (node (lf 1677910025) (lf 963853888912949272) (lf 7969786163542802956324) (lf 1677910025)) (node (lf 4765294659) (lf 8043600165833586163756) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 963872583295090746) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 138004279394330) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063557) (lf 7084360458003596869660) (lf 8781541999571487998020) (lf 99517145063557)) (node (lf 58829979623499) (lf 1080958477025542188) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1053947874377547840) (lf 1957999) (lf 1957999)) (node (lf 1008892084880637963) (lf 138004682096734) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 129205167022243) (lf 7084324435803647606824) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 8634040095779488186420) (lf 14698586323) (lf 14698586323)) (node (lf 16510681304) (lf 8486466160781729382484) (lf 16510681304) (lf 16510681304)) (node (lf 6711476235) (lf 8560172030501967134728) (lf 6711476235) (lf 6711476235))))) (node (node (node (node (lf 1597573) (lf 1035945568885194763) (lf 6272559594774731063308) (lf 1597573)) (node (lf 96768634470540) (lf 8264952085320225423400) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510599237829) (lf 1035926878798266420) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 1080980467258097748) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 7084360455804573614104) (lf 4160962582) (lf 5436219409)) (node (lf 16510279858) (lf 8855392010868080934952) (lf 16510279858) (lf 16510279858)) (node (lf 14832853149) (lf 8634058111277509328950) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 1130531058946473992) (lf 3408193) (lf 3408193))) (node (node (lf 10537312397) (lf 8265105198911463276568) (lf 882796790993633318) (lf 10537312397)) (node (lf 117111747289283) (lf 8855301941074556616748) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 981890277923422272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 138000118300714) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 864776895194464284) (lf 8781623070961850581072) (lf 1384489)) (node (lf 12248998395249496195084) (lf 8633913994989921583156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856716849) (lf 1008926169741606984) (lf 62129856716849) (lf 62129856716849)) (node (lf 1008900880973791243) (lf 738665108095549448) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 10000375941) (lf 128649974808587) (lf 747674506507796492) (lf 10000375941)) (node (lf 62126769446957) (lf 8633895973994342301736) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 864791188845625398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 8855491115348650704982) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626131) (lf 7822239225953552613400) (lf 891820483057057814) (lf 99516339626131)) (node (lf 1405158271735988248) (lf 8634085125178692206632) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 12913288357382577635406) (lf 1053942376819408950) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211601) (lf 1130493676355878932) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 1035911484024848408) (lf 8781587019075087368230) (lf 1335331)) (node (lf 14362927298) (lf 7896161321232462676012) (lf 14362927298) (lf 14362927298)) (node (lf 15638257833) (lf 8486457142587358347328) (lf 15638257833) (lf 15638257833)) (node (lf 3408255) (lf 138002265882686) (lf 3408255) (lf 3408255))) (node (node (lf 7046832169) (lf 8043735265026314502172) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 981883680853655604) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 954875277900152908) (lf 2056439) (lf 2056439)) (node (lf 100062269456395) (lf 7969732104954111623176) (lf 100062269456395) (lf 100062269456395)))) (node (node (node (lf 79791760605864921497911300) (lf 702645111464624152) (lf 7674728317161321299980) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 7896071247040891846696) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 100062269603894) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 1053965465221365856) (lf 3260711) (lf 3260711))) (node (node (lf 7822230220957683957892) (lf 7527136356769936703512) (lf 111055640969242) (lf 7822230220957683957892)) (node (lf 34638576148527) (lf 7896017206044386557996) (lf 34638576148527) (lf 34638576148527)) (node (lf 106993846205060452603936802) (lf 1035930175722291258) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391835) (lf 138004682096662) (lf 3391835) (lf 3391835))) (node (node (lf 55528894275619) (lf 7895963154052764991516) (lf 936856480001851454) (lf 55528894275619)) (node (lf 57729796874309) (lf 1008900881242652716) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126029114627145898) (lf 1008911876358930496) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 1035911484024225803) (lf 1130517869235929162) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 8560081976655523119240) (lf 8855446047466539712540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353741) (lf 7896161325630509187124) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 1035940071327170636) (lf 7986798647) (lf 7986798647)) (node (lf 954868679756480523) (lf 8560081958509419560968) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 112710479093893) (lf 756688306993168408) (lf 7969741118750436147220) (lf 112710479093893)) (node (lf 3557072917) (lf 1080956277062434856) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 8265096208204882935862) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522871) (lf 1080992561886003306) (lf 3522871) (lf 3522871))) (node (node (lf 5972893717) (lf 1080947480969412632) (lf 7674728330355460833316) (lf 5972893717)) (node (lf 13624713411) (lf 8633895976193365557292) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8855419042361449857082) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 137999715647524) (lf 3391845) (lf 3391845))) (node (node (lf 810740302977712260) (lf 7896017197248293535772) (lf 972885277960503364) (lf 810740302977712260)) (node (lf 99740291233317385855918090) (lf 7822239241346715402292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574799) (lf 981896874993221704) (lf 69826572574799) (lf 69826572574799)) (node (lf 85770362912779) (lf 630578718783406088) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 1053944578930204834) (lf 7895981175048344272936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134467) (lf 981883681524891700) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 981901273710936148) (lf 2056379) (lf 2056379)) (node (lf 981896874993221643) (lf 891787499318853640) (lf 981896874993221643) (lf 981896874993221643))))) (node (node (node (node (lf 106663500726404) (lf 1008926169741606923) (lf 7305577262904345001996) (lf 106663500726404)) (node (lf 3288719399) (lf 8855247895680004816936) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 7084387493895012302902) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260681) (lf 8634058128869695373398) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 7896017195049270280216) (lf 891802890870751254) (lf 1812127763)) (node (lf 4362526773) (lf 963862685945610280) (lf 4362526773) (lf 4362526773)) (node (lf 14832804045) (lf 8486511180285328752694) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 137998104739852) (lf 3195205) (lf 3195205))) (node (node (lf 120956816359564) (lf 963853891597418520) (lf 1044926379994890278) (lf 120956816359564)) (node (lf 112163408068740) (lf 94564711465004) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454243941) (lf 1053947873035092032) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391859) (lf 1130517867088445482) (lf 3391859) (lf 3391859))) (node (node (lf 57727112241189) (lf 864776897073512476) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849485) (lf 7822284277342989189172) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191877809) (lf 119855223881800) (lf 132507191877809) (lf 132507191877809)) (node (lf 918833285130780683) (lf 882780298318888968) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 13221666949) (lf 126452293746699) (lf 891789696731136012) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 837761894499958824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038389123694614) (lf 8043645207327418089526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326231) (lf 8855446081551400173658) (lf 3326231) (lf 3326231))) (node (node (lf 117108525703317) (lf 819738701776470040) (lf 936857579513495574) (lf 117108525703317)) (node (lf 34638576050203) (lf 1053934678895788072) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 7896071256936496496698) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391829) (lf 16844537878) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 8855473066865280729112) (lf 1044926379995152422) (lf 2886000675)) (node (lf 126458200121538) (lf 8634031084182186917932) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449960547) (lf 8043744292016778559552) (lf 7449960547) (lf 7449960547)) (node (lf 3539327) (lf 138004279394366) (lf 3539327) (lf 3539327))) (node (node (lf 97318121824421) (lf 8634031075386093895708) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 1053941275965325364) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 8043744298613848326220) (lf 2056419) (lf 2056419)) (node (lf 100064014286859) (lf 747672309095251976) (lf 100064014286859) (lf 100064014286859)))) (node (node (node (lf 10201669764) (lf 702645113209454616) (lf 7969885229540465754124) (lf 10201669764)) (node (lf 12282405043) (lf 8486367057400671240232) (lf 12282405043) (lf 12282405043)) (node (lf 48933972287513) (lf 100064014434358) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 1035951068054077536) (lf 3195179) (lf 3195179))) (node (node (lf 10256777027746147745798) (lf 8265006119719660945432) (lf 6494001601647080685604) (lf 10256777027746147745798)) (node (lf 11732696719620923932718) (lf 8486313016404165951532) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15772442819) (lf 8043699252721969889338) (lf 15772442819) (lf 15772442819)) (node (lf 3539291) (lf 138000520839194) (lf 3539291) (lf 3539291))) (node (node (lf 55528894341157) (lf 8486258964412544385052) (lf 972886377069330494) (lf 55528894341157)) (node (lf 57729259970569) (lf 1035922479141126188) (lf 57729259970569) (lf 57729259970569)) (node (lf 876589) (lf 1035933474257403968) (lf 876589) (lf 876589)) (node (lf 819740897712504843) (lf 1130534361910591562) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 1400875) (lf 1080949679992897564) (lf 1400875) (lf 1400875)) (node (lf 16107962577) (lf 8486457135990288580660) (lf 16107962577) (lf 16107962577)) (node (lf 2023607) (lf 8634112166567665778764) (lf 2023607) (lf 2023607)) (node (lf 105559827677195) (lf 972852292208803848) (lf 105559827677195) (lf 105559827677195)))) (node (node (node (lf 112160656171140) (lf 756688308737998872) (lf 7305793440084505690132) (lf 112160656171140)) (node (lf 99517749035156) (lf 8043699242826365239336) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224275482) (lf 8855392018564662329398) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309881) (lf 137997836304392) (lf 3309881) (lf 3309881))) (node (node (lf 119307280490633) (lf 918817893578801176) (lf 891802892481642532) (lf 119307280490633)) (node (lf 14161600707) (lf 8043618180232095678508) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 8855446063959214129210) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359079) (lf 137999715909668) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 8633886960198017777692) (lf 909835982688829510) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 819754094939258932) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361578709332299202606) (lf 112158642372680) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 92365687947275) (lf 7674476113383164837896) (lf 92365687947275) (lf 92365687947275))) (node (node (lf 26941055131661) (lf 8486276985408123666472) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 981883683269722164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640414) (lf 8486511196778003169364) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 1053954470104891403) (lf 7969930263337716285448) (lf 1053954470104891403) (lf 1053954470104891403)))))))
set_option maxRecDepth 524288 in
private def p33160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e42e185f30b82251402e8033006a09fc2128ca9170631f40ae80ad1d6d4a9e95380fb1cfe292c0cb81a703623b649128edaa54f4a8c7708a4b032e3afc4a280ef24c239fa4a2c5f311860b644a252a3a5463afa952c59f0b0d4a8e2f985f718620a24770529988fe2d9e39b86d78e621b5a525c5f30bee2d9c5258ac90b8616dc77082d925314a86319808aa53f1b44377873c8d7f1cc435f529d84b60b0a94cc297146d49c60fc8f169ce70a5c34ac2e50be617dc34a92a11a1935be2f985f71ce52d9e5b3929924e235bc76d52719dc217cc2fb924f24e22c0c5b682d305d62c52938c5b7254e0852739c695199135be5b3817b05d62d9c76f8ee10be617dc94f8ee10b8616dc14a86949acf011c2f985f7246605fc9388edc96cf4a6494e85c30b6e17cc7708b67048e091434a8d6705a639dc14a81c703163bbc739851f1cd9359e94e8ee116ce091434a82470b8616dc6b3818b0529359e2f985851ace3bc25b3cee1253a170c2db85f316da0b4c16c8b1515ee092c5b58295038e062c7778b670a3e2d8234ac5f30d2a0b3c16c8d6e8d2b17cc65b82d3188d1a0634a8680a53b17cc2fb8b03048a33249528ee0a5334aac94c929ca5430b54618529d9dc217cc2fb81fb0b864a9466481f51dba4a8c94e8ed904f6080c5cb92a11d3d4a8e2f981fb0bee07d476e85c30b6e30c495181bf05294a9668685c30b6e17cc2fb82d5254a30c2955d2990be617dc7708edf05d64a7e1738cc8a53717442578602a5333b8494c81fb0be617dc0fa8edca5334a7c94d82d32546170c2db85f325320bac62392a9852a4a9e0e185eaa53316dc94c52a383f6170c2db8ed903fa080c76f8e9f04f64a8c952c295038e17aa950c1fb25414a8e2f98b83254309dc9288eb4a53717cc65b929b0b8616dc2f98295037e3b7c17582e71add4a7e2f982d9059e35bc94d929d85d606fc1438edaa537170c2f98ed904f6306c0af8e6ca53307342f5529784ba0b6416152958d121a6c36f847ea5273b742a38ee6a523068476d51b3a36639fa947c1b71ed94a362df85b70be6162c2c385350a2d4a1e1df83bb250d490e04592430cbd4a2e2fa85f31e3a474478d4e818332068c740461d8e521872944c5f50be63a3c8e88e8ca50f3c2c8e88f08a4b70114045925b01cd4a1639a8680a50713d427c8f52a4a7024c047925324da39e2940c28b195d49762fa85f323a20e1c755839b1e9d359e2f98d6724ba15d46b7527f8862387a917cf0b09f23d3211fd22f047d49f601c807ca4b3496432a526f808e49ba93dc08f040e08fa93cc3bd07823d3292bc6a90c2b022c30a86348c1b18bc0454607811618ac31786070c1a186c351925700ad49de39486a2a4eb196437286a6a4e7011c0248f08a4e304dc0fc526f827e0602936c5f50be648ea935c2f3086a0cca934c5f50be60ef41e08f2b23a23ca28e5c0312395499e8e88f50a4cb027c3355263808a024c0da80ef011618ac31786070c1a186c31c800380a6000c06e444980661122120c2410115199e01980608c4b18943978666a4c300c4031466b8cd6022a92fc7290c7149762f98d711ada15e46b4525b8c724966394862e8cd718c48e480dc848318cc12086138c2619aa92bc00706594956034806b1db9494e04b80931d21494608b922a8c6f1cb431b522d80a6022c916861a9df33be474083471df5493e2fb85f3249b05240fc524b89e20cca924d23124523dba923c72d0ca149160a181f8a4871cbc3165241805e018291fc63b0e2e195a91ec0dd00a618dc396861aa4770e6c1c352398c7a04fc0bf92378c26196291ad1d1089505e632c808b0c2618ca0b9c173002a05e2919c13f02fd48c611d922f81161994916c72d0c5548ae01b807ca45317d42f983bf0776489e7aa91d11ebd11ae2fa85c10b6e28144fc8861096612ac4fb89fb08d6111a912c1410319488e2db85eaa44300d40304677893e107a30bc6170ced487e23385ec829b052c0a685caa43b14dc2f5521b820a043a337c7310cdd48662ea8327086d485e12f827ca42b0aac56e47338bbe17b230cc7330c32484e37384bea42314cc2f5520fa3fa12fa906c44d0bd91a5630c8694a41712fc1f186eb24131b0420452078bba11b42f65205807205d2901c5d30c054806130827ca3ff12f48fec6bf0e621ba28fdc26123f3031413e51f787ca10228fac3e3081147ce24a85fa8e431c842da51f18c921b0639586c08dab1b5439a8644a3df14cc8f6c5db0bd547ae36e86ef0d0d47a635e91e78e6a1b522f4c5330bd1479621b91e38d7a1b2639a86c8a3c3176422b91df81b610e28eec49506fe0e9a8edc45123b30f8c2035059a0b2081c8a44145828a050c16651d7839601728eac49905d604d28e9c2fd0705474617e838aa39f033c00c8176a39b19443968664859b17dc166468b8e5a1a2a8e5c0fb00bd472638b863aa38f098413d51c5828a051c2e551c389360eaa8e0c5b90b8a111a8dfc5db0bdd46f6080805ea377126c1d74d0d8be617dc68651b98a7646de2ed85eca36b072c0304449839e0182222c4490b7611128d9ce8f08f63a528d7c2f7235d46c617a8338a35f0e641c151ad894617ea8d5c14903e11bde39886f6a353126c2fd51a78e6a1cca1f9c3f107e6007a8d2c25d059e0b028d1c14903294686253919f87d611f28cec32706d1) (ReplayFast.packedGroup 6 0x3b22120c073008617d42f991d107163b3417682f709f23b2c1a3832d0d4e1b9432c81a7030104962f992b080e717cc2fb8137027e07e476240018b8616dc1208073024a0a3c14e81a7000215ec310808d051e08ac02184b51e5a3abc07792b3255648e479044b5813e0a3c11580430be617dc25a82bf0ca206140bf84f1026e04e42c581f91dea3bcc7928ea30bfa26fc0918c4a8ca317d432c86550dca1ca431e868d01ce0b8425784b3246a04ac6484621851e069c11580ef247915ee1208073024a0a3c2e185b7053a069c000822b0086024c31086511ede01a411585f50be617dc3328f21057e30a461a8c310af6288a332c5f50be617dc0fc81f5003a07ec1c59231077a3d6a328c04304560a3c0d380930c42000403484b50ca217f41e192c88ca317cc2fb9249257607ec0fa46218be6162c2c384f10b1a1a540c24001845617cc7768d670cb2194432a86e50e5a1ca431986210cca1a3417085fd1de2161c2c680011dbe024c12140018be6161c021859f0b3a3ba47778095076a0d94045800100ad12d62fa85f7096a30a2092c241034e04947704695a39a090a039c0731dc209040d38073024b3cf412085c30b6e0a7414581248c531cc438f85b4824b49c404f8069008617d42f9812502fe196437286330c7a4aac07380f1086a3cec79a91d11e6e0eec23d808b193602542578f3909923242092c5f90bea17cc2fb821f044a08b47938f171e8207e40fa92b30b0e0074753859f048e0e2c79c83ab1e6e0e44514407385ca090402185c30b6e17cc2fb822b051e0a749658695024a3bb40348945238601cc7968093247a03ac75d857b186a0afc0828f21132a07e40fa81170286086a2bdc5f50be618a40c286590dca18cc04583710af63d6c7b791d1251918a62f9924280e72514147822b008617cc2fb8073186a18a43728659030a490e27885790b163dba314c0430c7a03bc955407380d208ac02185f30bee0afc0828f2103f207d4959813703f63abc0bf808d004601cc3148658a38717dc51d8ccb85a6288a4a2c0690456010c0cb81a3033a06ac7968eff1eda093412992ad042216740fd85a11e423abc7b78f63027e0afc04683b72486078a258c1fb03c512a62d08252824b1a5414792cb04560b942db85f30bee170409284a90bfa0b4c25584b31de230ac613858b088e112c28384c91dde30841b28ee88953010c2fa85f30f7e332c2188435094e12c47758ee5194a474425484c91dce022c1b7862f18e21ca48e18655128a359a665c7bf008617e42fa85b70be6170464784470896474477383bb06de31c4254808b24b618bc00587290caa05fc0c3894509e246c41d644a98be617d48e88093011a025476f8e9f1dd24acc264929307be167c7784125a59601a404f84b505a604144ca8121024a231c65284a70952496c0268c5e896b027c03485f7186a12d425584b324b630ac09488af009a3082120c5f50b8616dc2f985f70b823b6c14e8f071e1e0904334847b1e1647441c58f090896007421a81f91e060afc61382d519dd19a62fa85f725960b3c16a8cf884833c3c9438f070b8616dc14e8edb00d2010c2fa85f30bee19a478985870b1a332c78181f903ea00740fd838b1e1611ec91a82491e0a024c1108240a46b17d42fb8c3f1aaa0b646604ccb9e1e3c1c76d85f50b6e17cc2fb85c1057e4ba46658cc108f612cc7859235197d4ba676d8f07057e170c2db829d0bee049c14480ef115d19a67878f070b8616dc14e8edb0bea17cc2fb85c10bfa19a478182bf186a332c67c812708f6234c78580db23a2112c67746699e1e3c1c2fe85c30b6e0a7476d85f50be617dc0fc801d07163c2c23d82891935187630e8668a4e317cc2fb8137027e49c2973c3a300fd4b9679292ad1e014b8e2c58f30928b065c0d1819d128a3b7a10ec227043a3c9a970c5f307720ef47a88f6f25bf143c2c552dd9ede151c7ad52878bea17cc9434efb845e3c9277cc2891e6d012e021804b0bea17cc77e91d107163bec17682f7086a3be4195524b8bea17cc79b91d107163cd400e82ed086a492c0ca52db886a33ba96cc2891e2d4b5e1448f40a5ab0d1c19652d389e2063a968c5fd0afe0b842c682e504a54b3e2f985090b1548f602180030dca19640bf800b000a48f2001c0430c4218f400152cd878648a292cd25903094b2e2fa85f719360b4c61452c981160b8431887170d1d4b1e2d0824ea58b0b940fd824ca5874acc74e52c18bea17cc1dd83bf1d9e474476652bf9e4e0a3c76352bd8d2a3322331c63303c61b9433145858b3a161277ac5f30bee3bd49228f14a5774aec77852ad82864ab295dc2bf1e494ae61c58f2aa56f05dc0a182168d531a4c35452b58b3a094a959c5f30bee08340fa52b18b3a161a957cf15057e3c9a956c5f30bee082c0fb52ab813e0372953c2bf03c54a8e1f584a708fd49f62538e5a9d6f1cdc341c7310d053ad6018806097c3170c2db82948c531b9431449459db20846108824c921f243c4a249bf842249f2487c5c30b6e0a5a30ac6150d75216e42d88a917c202ac4bf485b90b602a405689be90b7243c057885a8c23198c00886e50c21292e76985fd1dad25164a292a31dc20b649538a4b0b8617cc13e82a11835251677086951ade049c9538eb51dc24a8c4a280f51cfe4a9c9518ee10d2a35bc5258127032e)) (q (ReplayFast.packedGroup 6 0xbc616b83bd1daa0afc000924f24aa0b6c0218635011618bc39486a30c5a1cbc357865f0c821a5475d8f491da63dbc7ad82f1013e151c08381e706ea042c0fd838d00e202047574ebb80863bec2fe8f4b1ebe3b5c1a382f1086a0caa34ac2d7077a3b5415f8001249e495416d80430c6a022c316872f0c82182434a8021007e010401d8afd1df617f47af8ed71e020bcc04f813b00212bf67698ebb1d5e027c08681068d2b0b5c1de8ed5057e0004927925505b6010c31a808b0c5a1cbc32f8695026e07a479792dc8d2b0b5c1de8ed5057e1a54000924f24aa0b6c0218635011618b43978641003e02640848afd1df611ec2fe8f5e95fb0b5c1de8ed5057e0004927925505b6010c31a808b0c5a1cbc3208695003e0264083810b25ce1abc32f8f6f1eb63abc1798f428d2b0b5c1de8ed50002493c92a82db008618d4045862d0e5e1abc32f82ed15fa0afc7978f6f0d2a3d6a7a1c54703ce01c41ba4f2f857e0c942fa85b70bee17042258efb0bfa3b5c7af843508f633a277dc5c10b6e0c9422585f50bee33e4677847b086a3b3a76ac001249e3b2e48792931de10de62a3837895fb0ef4000924f24aa0b6c02182d70c6a022c31887170dc63c9476e86b99e3a18ee7628f21086a17f423d84b68c6b089c77d43bd85b60b5c000924f24aa010c2fa85f306da0e1c1c58399077a3c9478c822f0c66022a1dec01d05b60b5c000924f24aa010c113808b077a18cc7a58ee30bfa0afc19285b70bee170422592db1d9518ce31787290d4618ac396861b05da00740218029068e015c196819725a50ef6000924f24aa0b6c0218227011618bc39486a30c561cb430d8f490c6600a41a384f100ae065c0c742db85ae0f041df8f6e85af08042f985870b3e0b5c1df83b31ec50b5e10085f30b0e167c2c6858b09e20004967924f24aa010c2fa83bd05ae3c8c7b28227069a022c35c862f07a61ca41c686a3070e0cb41798f5c85af0ef410085f30b0e167c2c6858b09e200049279255008617d41a986b90c6a0b5c198832d086a0bb4179838b1d9d0b5e92a85f50be617dc35186a50e521c5c317863b0116089c76e8f1f07a63b141c6809f086a0e1c0738f1d05b60b5c23d8cf88c6b010c000924f24aa17cc2c584f1077a0d4c7908227011618d435486bb80860cb417986328d7317d42f986b90d761ca434986a30c6a0cb404582ed05e6089c1c58f1c877b3b8400092cf1e7e17cc2c584f100860d4c79e8ec9013e10d419886a50e2e18ec07780de84030804793800104020ef49348f310c0e3ca41df8f2c877b000492782011e2a089c76f82bf24aa010c2fa85f3011618b439786410cbe1abc1de8f2923a23cac1b986071e621a562a3866583ce15ac1ba46078be64b7a1b9c227057e0034007810906e607a21dec001249e49541008f15044e010c045862f0e521a8c2fa85f3077a3cbc1a98607065a0bb417992b88c0f17cc27884f325c50ef61008edf0002493c78a82bf259e3cc419285b70bee1704763844b1e5a08fe21a85fd19dd0806000924f24aa010c2fa85f30402162c2c392cf09e2143c2c685a9078a0ef41108665011618bc39486a3047e181c7b68ed524d610d47ae833305da0e2a303c1b906a6181a11fc001249e49541108043011618b439786411dca3d4478d8ecd1ea60afc04f81b9021208fc23d81ff24ba3d32332c5a9078a000492785f50bee19947728f511e363d4c1dd82bf1e9a497493691af03fe085c7a1835f15f919962d48001249e17dc1df83b91dda3c847b68f5b057e0d4c9368eaf042e07fc57e46078086181a1dec201000217cc2c5850f09e24b3c927925500863b247798f3f1e6a3cf41a98435077e495c19842018002493c92a80431de6080434a8001249e3bcc9149239077a199291cc001249e3bcc34a922924aa010c04586310e2e1a3c91c85fd1dda3c8476982bf05120b7291cc001249e49547798043011618c438b868f0d2a0b7c91c8ec5057e3afa91cc001249e49547798043011618c438b868f0d2a0a2417052298002493c92a804325763b5c7b79229011618c438b868f25ae0b7234ac0430002493c77982e70d2918ce02185f50be63d6c8e8838b1ea20bb417b86328ccb17d42f983c307821992918d1d11eb51a56927925504033b847a08f171e7a1a54764808b013e18b4397865f0d5e48c42a3847b06f2003c10081e4a4631a54045862f0e521a8c2fa85f31e6e492c8e882831e6a10d492d51cda4f23d541dc8f5e9deb49b479b4ef3843a088478b4eef8be6161c2c585f50b7e16dc092859f0a2e3d8c8e883b11eb5251692a8edd027e05e238fcedf024a3bba34ac5f50be60eec1df8f3723a23cd2332d2671eb518ce96a8f48896b11ec79542418bea3c5c78e85fd08f63932039c54719e9000600080430be617dc75f8ec31da601a403992c104823b140fc801d02863b040ce84b51dae08b43198179012602349618ec68c6713c427c83391d9912d60008ebf1da617cc2fb82411d8a07e476181431d820674960807300d2010c2c5858709e215ec0bc822b1d9105e60bc81808483000476992c11d8601cc75f8069008617cc11282411dae162c2c384f1096a060432c86e50c66022c2bdc093012a3b1c2cf8ed0896b068c0d58ec7024a3b52120c0011d86089476992c11d7e17d42f982411d9e11ec2a38e510bfa) (ReplayFast.packedGroup 6 0x3c492785f51e2e3c6c7908f250bfa021c6cf8337067a0bd42858f1906be3c8a043c001001e024c04a804b0212493c7928f171e4217f4762809f01e2021c02185f5085212dc3708d9f0e52013431c80de821317cc2c386071e52167c7a740f1801e023404a804b24ba024c000924f0b6e17dc2e08107013a079c15f810903c603c47ad85fd0276111c7ac843119dd04ee0258001001e024c04680950212078c083925d01e23d6c2fe8ead1eae3cac927809d057e17dc2648cdd07b60f7c1d185a11e8a0d7c7ae40f1809600040078093011a025408481e3249e027408382bf03ce170c2db85f30bee11ec2a3813b1ed203c446781271ce6332209dc00f012a3d8c0468eaf01263cb42f985f7099233641ed83df074616847a4835f1ed904262f985870c0e07947a7404b801e02540468001249e17d42db85f30bee1704192844b0212012c09d81e9057e33d46748cf90452151c2fe820104223b4a114cf6f086a3b5a0f4c5c10b6e0c9422585f50be63cf47648f411e723a9c21a926d00aa387a09dc5c10b6e0c9422585f51e2e3b147908f25086a17f4711404b821217042db83250896003c04a808d01260004927813b03ce07a415f8211040211ec0258f2c842308441148eaf24da3d8a114c5f7047d0846758926d1ecd08067af8f5b0bfa3bea025c001249e003c0468095027607a415f81e7013e0424042925505e611ec7b78eaf0a8e012c77f81bf137e048c10841e99e7a3ce4753847b1de9079e1de8e9d24da3b4209dcf211d463c7c23d926d1e3904262e085b7064a112c00780950126000492785f50be617dc2c3857b021204ec0f4859f255e079c79641e98bea17dc79c8f63057e079e21a8ce882770004927800f012602542f98587021202340f28f39057e04ea0f2c59f1d4a3cb493684b48277003c2f985870af6000496785c10b6e0c9422580950bee3d8c7b2843506a63342084cf150b3e3c7a025c043004e04ec30881e8801f00042fa85f30096003c77291d10c0e3b52007c04b04020004927925500860b6c11481e7011618b439786410cbe1abc25886070be617d425891d10a860dcc178809f02120afc79b854706f20ddc007856b03c90dce76b83731e81150e2fa85f31e2e4a2c7908f250bfa150472844b19d9a3c6c79a8373813e0afc08442f19d923b3c1b9837885b7012c1008001249e495402185f50be6041c114809d03ce022c31686310e5e1c5c320865f0d5e1a3c16d82f123a2078c15f84b11eb617f42a18d0c89630afc2a383730cc90ef6769847b1d9d078e7b7847b03c50bc6927809d057e3d547a88ecd0bfa0a2417142db8002493c92a804b0452010c10081e7011618ac39686b50bea17cc2c392cf0c0e16342cf8f531ea23d3c1b2847b07a63d0c7a6422985b6089c1148f350c0e3d0216dd24f1e2e3c6c303863485af1ca43054203a5b24aaa0f3c5f50be6079c9668f5125c248c20f3c5f30b0e181c2cf8f51076a3d3a0f1c5f50be6489a083c5f50be63cd479e91d108f63cda04ed28b08f63c82025c001249e495402182d705b6012c7788edd1dc608a404540558a8e3cda025c04b05ae0c94000924f0bea16dc2f985c11e7a3c5c7a080551d92112c21a8f370a8e11ec70f40558002493c92a82db0086012c16b8f411e2e08a404585f50be60e2c31982f71e65012e16d82d7040200049279255008618d4045862d0c5e18c439787290e2e190432f86a30dc60bc477180550096079c08392390016027404f81e31d6607ec91492511d82080c74e41e78002493c02185f50be64aec15f863b1e3e3b147908f1d069a10d41c582ed0655015692a85f50bee015467c8109013e292a02ad2bb057e3b1479085fd086a12da025c10b0002493c92a82db00860b5c31a808b1dc60bc431887170d1e18bc39486a30c5a1cbc32f86410402041491c805503ce0ef4258869503f6078c025813b1d811a562fc85f50be601f4040801700760e2c1d344b18b8216dc192844b0bee2bf4758823f1d390ef69278635037e26fc9128afd1d620a0c16fc5fd05c5079e2e085b7064a112c2fb806f021a2bf475e823f1d650156000924f24aa080416d82d70c6a010c0458ee324721a54178862f0e521a8c316872f0cbe17e42fa85f32452015435c84b11e5e012c0fd922b1d520ef41d5404b8002493c92a81e303ce04ec7808eff0a8e012a02ac00104020b5c927922905e201bc10c80550256093412881c70b4501560008201064a0b5c927925505b618d4914806f0432008c91c86950b8216dc22582f100aa0d441a68f611e8e03f420d847680ab0004927925505b6010c16b8635011618c438b868f0c5e1ca4351862b0e5a186c100805500ae03a40cb81351d760b9427882df066212cc35d52398b8216dc192844b0bee3c94762823f1e4148a62e185b7037e3d2e14b92249dc70b6c16b80010bea17cc76a838b0c660bdc7714f43871a0e1a258cec51d3a3b04915813b09613cbe2fa85f3070e01fc756847b1d5d1ae6000924f05ae18d416d820124aa00fc01b8ea30d2a3aa21dec2f707150bc6000924f24aa0b6c02182d70c6a022c31887170dc60ef476a82f10d723c9275dc193049a0a0c17282dc8d2b010c04586310e2e1a3c31787290d4618b4397865f0c561cb430d8029068e0bbc196805709e2065c0c78193026e0a0c0f192c505b9))) (q (q (ReplayFast.packedGroup 6 0x41e0398f20813b3abc039c47b096d015600085c30b6e17cc2fb85c100aa3b8473f8edb00e63b2c77881f9002a3bb42fe91bd053a3afc7758447051e10c464740739db608ac0238ee700da08c42f985f7047e162c38f8ee909e20ec403992ad256607e476c8e9f026e067c09240739dce08fc77483b10be6162c27882310e3e3b6c0008e7f00e602440848e9e80e708ac02381a91289015600085bf0b6e17cc2fb805500e63a2404e810703ce3c5a092c09102f1041e039809d1e823c1c79b8055064a170c2db8547053a3b242fa85f3020e0a2c64b409d80e6000474485f30bee161c04e81f503f2091c090c01500c102762bd80730be6162c27881251e7e08fc79c8f071e6e0004744809d1d4e042601781090242017a084c02f0be6161c11f8108813b0ec4938804700d202440d4817880e7015400085c30b7e16dc2f985f7013a01cc7478f0b053a3b3c14782291e3a079e0fc801d03cd08a67af85f7057e30d42fe8f5a83c7151c95e40738b8616dc14e809d00aa0c942df85f30bee01cc0fc801d03c6079e16b85130671078e00085f51d0639f474c91b31d2a0a3c318407383ce0afc03981e283cf3c947818ec5051e18ca0f1c5f50be617dc6188c290a8e078a04ec5c30b6e17cc092858b0b0e13c404e8f0b1eba0a74767828f03ce04ee09d8f5a83cf17cc2fb8f1d0a8607d40cf8249048e470c512413b851e027c11580470bea17dc15f813f185230d40c384b30c56196204ec5f30b0e170c2db85f7053a027495692b303ea092425a847b0be6162c2788125047e01a477f863b1d5e18d47778f0f1ec63db40cf80450456024417841098d2a091c030409d8b8616dc14e823f00aa0c9400085f90b8204ec0f384b52366027431a802f057e04241d382f503d346f4223833683cf17cc2c3823f0246092434a413b8bf218ec1d5813b057e0a24084413b8bea3c7c7818ea3013a0e441478c64821317d42f985f7186230a41b78c2280ab01a49398109239a015479b8f071e823cd493882f309f23b2404f813b0a8e3c5c0f392ad1dee00ac00886090e5e1a849358f3c82773b242e185b7053a3c1c0848f411e6a13e42df851b0be64a0202ac5b7021216fc28d85c30be617dc0f485c30b6e0a7409d81090b7e146c2f985f700aa0e8c120860b03ea07e411480150c6a12d41228211824e017209dc5b7021216fc28d85c30be617dc09d81e99e163d7c917829d1d9e0a3c6178caf19660afc16985731e3a31141088cb08277170c2db829d021216fc28d92730bf217cc2fb805504824acc0fa81f9075618ec0fd813702760a240f4424184823c8216bc01506e507a695981df0be60b5c32081e90c5a3c3216bc5f50be60b5c64a46418be613e47a78eab0c5b0e44636857918e10b5e657836f18d504ee0348ed71ece04ec9728f55013e0b5a114c5b70b7e146c2fa82291e263c247878f1108f613cc64a42298b8216dc22585f50c5a3254641928304523d52316c5f308f63dbc941862c874716dc2df851b000217d47418e991d1a46cc1d18e948c4f10d46df42d785e600ac1c8809100ea004416b86268c7717e41d585f50bee0ef47688e9d0722337c6e882d918c918ae372863d01cd01ce31a807306ee18aa31ac47b077a0a3c787437383a2018202ac2bf0b8616dc14e85c108960dcc23d80551edd18ce2fa8f21013a18c62fe8c9a8c5b150465745459dce3b742a2890e86e717d42fb84b5185233a41b981331196036c1438ec286e717d42fb8c2906e63c3c1478ed28963170c2db829d000217d42fb8e831cfa3a248d984b08c570a1c78940558a8e0152305c1d10b4214ea120cf250b7e16dc78d851b0c1609022bdc57b044e0894783457b8af63c5a308cf2b1e2a151c798421d843a3bcc78a460b9e4a13e4781457b84563c0a2a1cf1d255a3bf225bcbe105d612d6334923489630afc1478c28874717f427c8e4c86f317d42f98e531c9e15e472543778bea17dc15f85fd19f101ce2fa85f30bee3d447908f6f23a20afc0398f5a86e717d42fb8cf919e212bc67442f1a4b2022a16dc225246508fe2f992a4842309240fa42018e5e1aba0f4cf0325663a820f3cea725663c5a0f2c5f50be60e2a09dcf2525663ac2084c5bf0b6e17cc2c3858b0b3a145a078c28f2479037e06f8f4d1e360ec40078f4e81bf0c941dc83b31e3a003c7ab4087844208ac78240559e1e3dbc2df85b70be617dc7a8851b09f23422026c2871e15012e2fb85f303f200742fa838a801f16fc2db85f3249e161c2c5859b0a2d00062f9800f0126023404a80011dbe3a7c774926d254a3b52000c00f012a023404980010bea17cc2fb804b24ba03c40848087009a3cf47ad8f6f057e01ca026c08701e2003c0468095009649742fa85f30bee04ec67a8cf9009a17f402a404d81e217dc2fa813b19f200040078093012a012c0848ed71ece01346748431095e3dac2648cf0809b0004927925501e2021c0078093012a012c08483730c861ca431c8ed7013e010c2fa85f70852037c0268cd28277021c000800f01260254025810901e2023492e85f50b6e17cc2e082bf1d923d0479b85470276111c93f8f3a827700040078093012a012c0848087057e3d04046925d1e6e151c7538f39249e4abc07885f50be613246cd83db07be0e8c2d08f3306be3cfa043c001001e024c04a804b0212) (ReplayFast.packedGroup 6 0x3721b9c03506e51bb60b9817504c609f2344c03f0d111b9621880e68237138408d43b58dca0ed41df917c8dcb46441d9917e8dc712842fd46e186020bfc2e546dd823217ea070c28f01c248fc0bf46d384be09ea368c41d0bf51b3624e85fa8d8b128c1d346bb8b3a093a35cc49f0bf5051e24785c7028e09f40bb46b581a20364050827a8d6716742f846af85f60c82356c2f5066d19fe33f82da8d4715b432b469f84b60b0234dc49f08411a5682d84f720c51a4e00e8176802347240084691a38a05d2347c43501cd1a2620d83208cff195c2b682b28cfb0b6c91f84b68cf718bc2a8467581ea014a17dc2fb05f2172a334c63309790a6e019805e85270a4c2de829a8ccb061493a832c8cc70f0c968465f8062017a32cc06b254d195625091d48ca300f48e740578086015a029c04300a50166021805880b7010c02d417f808e05fa03ac06700e90cbe024832e865b0124196437580da0dd2195c04906550cce0248332866301241984183808e060a0c3c047030d06060238180830b011c0c240e7808a039a071c04501c5039602280e48c9f1cac390464d8e561c0a325c72b0d99191e39886468c871ca433d45358e5a14d2320c72d0e2918ee34d86888c731a6c33a46358d361932319c6ef0dd918c637786dc8c5f1bbc368462d8dde1b12315c6ef0c95184638d87048c1f1c6c359460b8e361ab2304c71b0df1150e39a85428c0f1cd437f46058d261c3a2f4c6930da5135e37284d68b6b1b9438c45858dca1c322bdc6e50cfd15b638b867c8aaf1cbc34f45558e5e193a2a9c7270b69154639285b48a8b1c8c2da45438e3a16d22a0c7130ad9135e37984d68023183c00845358c0a004216dc04705b512de04f80dd808a037225ac5dd243d12c62f98552859717dc165448b8bea122a247c5f30aad12362fa848c891317d4244446b8be615521dec5f30aa10e8e2fa848e86f30db4007400180024a221bbc5db0bd10dc617e833685e300d48de42d780023a62120c0011d2908fe0008e9284530004748421d80023a3a108c0011d19080e0008e8a83ff000474341e980023a0a0f3c0011cf9078e0008e7a833f000473c417980023a2209dc0011d2d0496017805e8237137c00f4107823617ea070c047051e4aaa06fc4c907bd02763728690811703bc145923c80e700cc8eb40558036004c190404d806646d2007c00f249e151400780010b6e0154744804d00aa003c03985c30b6e0a5c79380011d12493c78b818d002a050402e8ef7042a03a40fe81ad08d63cf2039c0011d12041c0e2924f0275015600785b700aa0134045405580aa0afc070800f249e170c2db85f7013a0a5c06f81e702f201cc0928ece82f317dc76b82e70512307a06fc5c30b6e17dc14b84b5032614241de80df1e56049677c819e81bf17dc23d81251e5a4a3c511409d81c20baa045c055057e038400085f50bee3a1c175808b05ce3302045c00123650156007924f000216dc742804d0002003c9278e850b6e0274007924f01c23c5417382eb1e3a3a8c047808b1e4a0154790408b81c2003c927821d24aa170c2db86071e36037c024808b0c5e1ca431c81e30002493c742805d1d8a03a410140e1801e03849278179038a041c09dc13b2482086209dc1c50b8616dc126813b03c7005414b818c82f3493c00081ff1d3104ee0e28210813b00bc04e40e181c2003a092c2890779041e0e285c30b6e3d2a070d2230be614242c2409d80ba04042f64087828205d202ac5f508f60382026c1c90bd5003e0078ee700da01547768edf1db63b842e185b70b8201341758295096e0b9c1438c4b096612ac61e8c410992111a026ceed1dc23b6c02380871dbe3ba4092862f0e52195476d8ee125220a1c6b3400f80aa013479b800f00023a2478385f50b8616dc79e847b013a0a5422491cb1dee09ec75c827716f60a2c764400f80023a247938f070be617dc79e813b02f23c5c00781f90b16141c00a8143020d05e62db8f0700023a240bc808f1d4e00bc8de85ec82f304fc0d083bb043e011c03485b70be605e427885830b3617aa09dc1a11e7a087c02380691e72049431787290caa3b24145927102fd042601a805e813b3d0479385bf0b6e16942898f3f0b2a0de2039c5f30bee0afc0f1404d813a01542e185b703d201cc7958f5f1eb617f414a804d05ce312a039c1e9013a01542e185b700e6042414a813a83ff000474291b306ee3a520f4c05505d504ee173813a83cf17cc2fb8611255e4af209dc5411add01ce0398f6e81c317f46aa409d80aa17cc04e85f703ea07e40a1821b026e007400a80870b8616fc2db85c10b16161c14e84f101c204ec0ff81e90a2d04ee0008e8323663a547408e7d008e19a40c0809f051e1942083c1d500c103862788137003a005404380010b7e16dc7438f051d8e4afc0f38047013e061c28b8659066e1b9402f84290c7a03a4070409d8b8616dc2f9858b09e202747858f1d053a04ec767409d8be6161c2c580550b8616dc14e809d020e12c401791bd0bd1041e278808700023a1478a8f031e423b140ff804708f6027c1478f230cd219440d28184813b0154083809d021107fe01781e78a6a01820cfc2e7183d049604b83b50115027615f8055010e01a42fa85f30bee085c04e81ff011e2bfc3c58b0308f60dc4787808b027e198a084c0731e59)) (q (ReplayFast.packedGroup 6 0x3ca60df92249e4f0bbc197417f8272066c0bf4ea5807a035a6f1cea51bc6158c2b08dd89bc73a9473585671bc53a962ac8ea49e4b126421040f781ee3e0a791c34d1df126b65dd8d85015e26b23f8c0af0fe13c86189831114cd02260448f1d02fd3c7e27b81831e3b195c78dd1c901c93c6609c822b02fd3c5e0a181749e2b0fbc2454f138b960bec26e801e9def141c19c4ecd9d9a068c77b4f11838e3c3e28481929e1b137c1be83bc9e1705040ca4f0983da0852783c03b00f93c167c980ef20d93c0e24f84249e030d048004eff87ca101a77ec6bf0dd21302261c4c30bf50c761cc91af192e0c7277dc31108a245a277ccef906b20d7c8c24ef9a2ce0d948b64ef7833a43b230ac3411f4514661a5851880eb081c03a43d58c2a0f5277ac57509f53bce2ba82d51add3bc61a7835b1fc93bbe777916906ce45b2777c35d06be4622776c34706a60d448bc4eeb844a49ba774cff906863fba772c00d066508761bc821c9dc73ff41c98f7e82a3054427d4519868a3fa2078c22b01e1145628c85b90a293b862d985ad086d3b7e1bf83bc9db701ec1d742d185a20b0276cc27709dd3b0618883e31d82486276bc3e324313b561a6834b20153b4e2ee85ea9da302b42074ecf88664262766d0e3035e443a765c199033a3f52764c4190bf513ce764913f225a13cc8a04ec99d92463427a918e9d9313dc27c919a99b333643734ec78c0619a6334873c9d8b177c2f54ec384160932760d1e3080d3afe06882809d7b0c9c897467b8baa19ec90c4ebb87c6486425e8eb98d921b9a2c2c6a70b0a14ba759c1d100c93ac617783430655060609c822d03013abe250841e80c700d4031439d873a3ab617b83829d5705340c642df845e0b7a073c09f01cd3aa604d80ed0ddd0c161fb83050b953a9e050801504c6033a0f9c20d029207ca752c55d0ab6376a751c55d1bc13a866f085671ccd152e2a58305070926ee7508ea310ae02b44dd4ea3815202bc4854ea1914a25ec0558bdc8dab1b540884e9f8bee17ea1d6c37f07593a76255847c9d3301ec10b4e9788e617b274ac28921c13a4e0558e7e9d233a44819838f205d3a461c8839321753a3e09684769d1b42cc145911c9d1711a436d4e898aa23a1e31684069d0b18b42a84e8389460eaa232c6090ce10fb624c846507d915fe2bf85b525413a0622e91f69cff0f8c22984089cfb18e436340238046014a73dc4ab08fd39e632787389ce705240c74e51837e021a727c141037e063a2d5ca9114f60c3c53441518b5616bc21b414f829e05442e54e4b8282070c0c74e1f892a03626cdc0c1050135be2e786009acf082c0a181f09a1334247eb81a722293436019805c9a1306dc0d081b51f9533e61c8838f203933d626784d1195133c625891d099d3026c04f901099bf07141274cd9a34e17fa41fc4750be120d614490a4905b0f8c22784088fe30f8c3f8482387c6113c257920f0811205e227880d895e186494d47fd8c661cf23f8c44f253610243f0c6c10e711ee605e827c8ee716f413e4757893217ea378c499083d03661fa848a81a7036400980d2872f1f8440683970f721dcc0348067089a1bc4416847508d21d5c40b80ab07c6044c8f884088de31ee43b9806900ce044431a86f10c921b0422687b90ee620fc25f84af102e11b43ab87f10156337c20747e18f721dcc41f806900ce0e5c226846f08ce20b440b84af097e04443e7c6470dd11ee61cb8723104620fc034806d089a1ee43fe882c8f731c8c41187b902621f823dcc44d107e01a40368835105a11d4234846f0eae205c40685d107c612cc38186d90c62192c39e84390c06036c16987b90f9e33462ef8be184ce0a5a41ac83f089a01a403687fd89561204393c6d70e091c8e2fa84970bf51ac61f7841e8c1f0bf419c43978d6202943f8883f00d201b40338727105a183c1cb880d0942124c3b9882309021b7c31a81128c1f1c8c3fe860f0fe11c9e41a87f10e4e12641cb880c8ffb203466c841e8e471c8c40688350d621074393c5fb0be61c9a391c7f1072e183e5f0806900da183c3814323807e0c7a18dc31b002e0c8a358c7f119a220341cb806900da1ac43818be08d633344406860f99be33c436c4397872e20b4391849b0db21ff4360830d19d10e5e034806d00ce183c3818823092a1ff41e4830d072e1ac4678c6c119d3476c40b86db8bba17b2307c06d00ce1b6c3078ce9104612543fe83c9061a0e5a674c6d90d82116c1f2840719bf0c4441a4cd199a2108466cc5bb0bd9334641a849f0ace1ff2664c4ab097d325e24983ef08411216259848498630f8c35f840698470fbc2124c1f85a60b125f0c82315ff17d42fd4afd8be617ea525c495128b01ec08f48cf8bca112a465c24b0b490fb61f68420907b179414b46858d821a123c5c49506fe122239ac49709151cc635f84af0e5f1ba425e448189561202396c06900da1c0c395c3e524121b62163c5b3058d1ca606484248e4f156c41e4725815e044a391c06900da124424c88230e062032390d2850c891c7e0f684b08e3b07b4166471b83da1c6613082cc8e2f096c1634715828607ca389c0cb05011c3e12282ea8e1b01a403381108e0b1ba425f470387ca120a171c6110a890afe15f82e28dff00a404981b906be015a37cc4d9077900be017807e8de7073496346ef8512) (q (ReplayFast.packedGroup 6 0x34fa8efc3eb23bd4d260288fb69eb315c47ac53479a7a2f9414f8c80a0b3416487c53458ba24cc42ff53438c221b3a97cc3eb25f14a662e884b307d64a642ff534188ea17b299fc49d1d3d4cf62508420a40b050c902533b8ad22b5299cc28924054cde2b48adaa66b010418f9333803a05d2998d29f087116ce2d9847ea65f1afc91f532d82ce05bc00f532b8bca0a62994c4ab1cf62d9c901524b8ab63282587c569161d2c562b4924b16294be62ec80db25f14c9e18983111af94be697c847ea64b0aac55953239d0a1032990c4670bdd4c7e1518934a63b17441f584b32532180a7ebc4b3090a2d9c76e4dc18966370272fcfd71cbe398a98dccad054624f298cc2a318fd4c5e64182a312294c568f78bf8a62718643015227889e489a5b0cb610ab2157c2ad8b6299b3336425f5311895612bc710530f8ba2174c5bc530d895612bc48a52b989564ae2962d2c5055a0a7c1558864a617353c1568922a6133594156893ca60f0ab44305305a35e2cc2981c15b10c54c0614f8c9895df0a7c57752ff855a24ea97ec29f11754bee1548896a5f32dac21c43ff803a0ffa97bcc4d053e2ec297ac29f18e54bce052844d08114bc614f8a5aa5cf11545d94d81a5ce360422b88eca5d34ba46c6845311e14bbe2ec8438a5db3ae425f523f8dd21cdc91f52eb87ee172a974c45108be245a973c45508c22412972c45b0e62476a971c5eb0be2177423b52e1861a0f2422d92dfa3fe3bfa91fc5d1095e48fa96ec4af22f94b6e01d811ea5674acc69852d9853e326a6c8c5cf1b21397e2b88e5e9d030c348ed469d815a3a0229ac5350d3a0c5296bc3e508fd39ee1f28e7aa5ab0cdc28a52d387be0eba968c4a1017e11cc21085bb1d2d4b3e1e683cf17614b362c38510a5974b245ff84a717e54b2625784ab17cd4b1e94d8c1c84df0b2c136826f003d4b1696282a3055e2892962c8b1054221a2960d2c1117a0ab462052c38542296a960c29f0546237a95fc4730be14af6253872f234149960229264a5770f341e48d9ca57312bc69f4f3389663cca959c29f18e94ac623691bf8a6e46fa7b4c3e51ed14abe21b8b6b8c961b625b0cb6b0aca15845b04b6b9cd615a45b552ada2e6460c1a39000a55732942538c8ea39f12ac8e752a785aa4a6a6aecca5053e3572952c4a11d3d4a861b0835b069e459a949c4b31c494a462e382cca51f193427d432389260fbc20f8c9705ee0c8a946c49307de010401e8424a51714e412581d4a51317dc13385df0b953a1e74386faa50f0c347b349dd82be05744f7496b92d615a44ee523f8bfe48fc25e528388b60c4420349678ab6259a940c2f71ec949fe2bc85cf0bfd37660c58dd8a497156c9254de59cda159c6f252798ab615746ee5275815622b2921c49b248549ce21a9026a4e300540c6526f895e17fa936c2590bae150a703c4d10af23d6259fcb3f0abe15a4703526b84960baa59fcb3b0ab62cfa7b6c6330c5e18b42e883e3095e3db2934c5bb0bd5499e36482890871497623685dd0bdd213e056884e92cf157c4b3517fa2fe09e292dc5e5088d49660378114a4af0abc4425255855627f2925c55f16212b865708569181949262ef8f36a4870f5c265523f878a48e62b785a2a46700e40414f378a7217aa598d233166137662f18f36966337642b48567166137665b0856b1bb148d624885faa46715742ad855f165948c601c807e88cb119413c522f8ab62dfa914c2470b51489e18991d8a43f30342b38bd0a413156c3d351e9815e1cb241cc8410ab620e28ebc5db0a35475624f8e9ea39f12bc70d4729893e0c64394472f8dae1cba06ac01b002e03528e6c01702ed470e122821aa36b0fdc00f51b38ba60b5430051af89463a7a8cdd1eb0e05464631686faa31f07e400e838aa2ff16cc2044e9d88b61cae3958e9ca2fb173c2ba85fea23b11343994e0d9c1a384a0ecc10103b6082c0ec50e18bb61442706c5751c19418e83182ab053e28e2831ca630542312282dc2ab053e28ea819cb9b05aa2dca7ebc5730af239727c9c5730af2383a6f4c4ab095e37a242fc0af015a217a77ac45d1de93dbe2b9857918293a761f28e9c9edb101c21b834109793dae1fc85ca9ecf0f947b387029ed33a747b3d1e9080d389e2598e26909b02bc056884c9ecb01041904f63853e324a7b0c1cf0b513d7e29c85a8873f0e7c2fd4f5d9ac60aac5604f5b8ae238427acc32709f5152626885790a913d5e25784be9eab02bc4164f538622476a7a8c3370a353bf622780af1dfa20b27a7c55b0ab238c27a6c29f19613d2e14f8c8a9e9315d46b74f4793a615844eb4f4598023d0e2b08c069e8337b422a8d849e7f116c2278d149e7b116c2278bb49e4709241754ef588b6113c4774aff892a2bfa777c5590ab6396260ccc19181a15646074c198ac2156c60c42bf8b9e3bd2045c1a70115089e11382be81c308ac0704075878a3c8a015c02b00e914661a985189ddb3bb477743ad892a0eb2242c3eb0909196611386589dcf04040324edb89463b6a76ec2d52405012e034806d1dce01ac0258edc9e7301a403587169e6f099c14a4f35815a39fa799c5d10bfd3cc629b91ec9e5f14742f546758032004c0bb40dd8282064204dc28b02fd021614580ef0136037401281a70c7a472491b861f030a021433a4f2d8b920a62795c2610595) (ReplayFast.packedGroup 6 0x4092a1fc19b202550f627c82ef07820cca9c4d3891fd60d348b8538986820d1c7ff5373807a0342685cd0b127949d66af8c0b055a24da875c88d211b15ac47f4b358ad22cd2685c9e11c16341c9c78e48966b159c59a48878ace221a67cca9905a62902671cd3505a6338a663ccc71a160b3c6594cc5995a35941678d069227244c62182d91989244e16a82d3185920f666382d505a630ba221c4430882172a35bc6a326e623a2351d275118d151e42f891287a71a8c41e439399f2420a1bac375211a0e4c8114375872a0e3c8104201871e0f4c2a386b704020dd2853c03f01ad0f4e1c783d29f97218c43780af108d26f64de90eb03763eb24dec1b103663f2a4bed0a71d19216642c89bd015a25f293ad3891161217e42f9275130550ee2b48b04a6bf0b549af4ce79902339c1678d3c99df33bc64782cf1a9550e650589dd14b950de1f584369b2317446c84b1b8ace2c6a3f0c7e11dfd4cbe1f1932f080d50d620b85faa8670d341a08feea8630c445bf542f86ae4602a16c495063550ae00a801d064150a680083532305509e2628afca84b17cc91a5423a3d6120aa10c5bd0b8e144277cc51d06a63be2a0fc5df0bdd1dce2f880ff0ee617aa275d01309d64072a0ec18b0a2e171c14a541b82d64dd29fbd1c7240200f49fb54198a360dc41de5417990e158464654158ad22d2aa09c5611c65504664e940f8ac2328aa06c56515e5502e2b48acca81315a44f554078ac23072a02c5691101500e2b08b7ea803224c45b80af10954ffe5f883cf17694ff645293fb8ace226a349c0410d260c829b6c561122124162b085631b85214644f8851015e241277acef526da24d29fcc4d909614fde0f681ef02e94fd624f8afc829706340a5827aa7e7158449953f1864a4f9a87dcfb506a243ea9f7c26304f509ae135801e9eb314947ac53ed808601140248fa08c3b06e40d7861ca6630f8c2e8929b095e113c998447188e2109a9f5d38305ee003a9f4c03f083d4f9e8ec91e587c647929f2c0a309154f8e25084248b03160437c53e1850e445611581848ccb13dc1158664998f35ac66382d9188943c687881b7036606a486f50f1a1e2066c0d69114a1e343c40d090eaa7bf127c21353dd8a7217c29ebc46f0bdd05669eb8b7f02b22bca9ebc15d02b62b320dcc02727ad016e0dc805aa7b7053c0f8461d8c3a08ea9ecd25f0ddd4f5e0d78052963f15942b08b1ea7a7004c9e953d584ba0b0a81cc06b00d240e29e9c01b063d42661439098a7570a2c9d549ab9146227c25788ac935326cc4d584ab13514f4615282a117494f3e0a4818c867f0bf419f53cd84be00f413e539b89ee4e6c19653cb824a074a9e4c4a7097d0f4e1d883d2a78f2d7400f80b304f94f16055840ea787032c90b4e799cf2180a351c5c90b7a111a15ac28727321a8c15a53c18b7a09ea7a3cf4712b50b8e17184fa9e8f26749358f46a77f184439d528fa51e1ce282dd05b277e0a841558c4aa77f2ebc1528b8687730efc75842f387720bcc1954f1589263c529dec4cf2777175474453b982fa14029dbc6bf0d554ed626c871e8e2f12c40ef8716a76715341c253b1820a4a8a9d7c09509814eb61f18436a7570a2488c53a9868e45d2853c289050e429a9d3c0af081d4e9612d8542a7471c7c9d0c1ed25214e7e287818ea72f17749cb408f8a9a463a015c08f00551ac624986b0a73b177c9a04663845e198a78fc4331e3d4e6e0d985848cd7011433541478416051a9ccc2871e314e5e23485eea72b05ac13d5393820a11fa9c8c16b238d4e3e1f280ab081247c490d538d83f208629bdc4ab24053dae7768feb26f6401a135c26b1ed54e2e2e385b9052d10361f2840ca7130b4c45752eb8bca4baa9c3c05106d516b62d68602948b12ac52252d585a60b0a289c51325a907de0a181f69e0b3c1407a80ed1f494e1617b801e8777092410d43b587760ed29c1c1e5001d4e061818382a6ff10949bec5c904f9452e1439138a28f30fc2558c409fa73f4c8a3834722954dee1a28ff4a6f30f6c2d4535f85a6308275bca3b149e0b3c5324ccb9d6e332c5125199a31a3b548cc4f6b8bca3daa986c1f1091d02de05b801e96bb098c132801e84d709a41354b5587ea4d7a5a6cb5d16aa129c5a6426b84d6007a75bc2d505b228f26f4cde926190b1616986031d6e0b12973c4071dfe0f8c70c4f3d9e7a4b9c5eb537787d612cc90c40b989420fcc00f80b908413a0e03d8e82a6eb02f41404c2785a60b546135373859e234a9b8c4ab14294dbe1568a20a61b37ac2598df49deb4c3449084b3122d360677a8d80a6db24ac9b5c4a7123d4da625784ab15354d9e65e82d91875342668481bb036e06a47de5365a58a281c50582a710c54d8e05080a30b954d8615582af11d14d7e24b8488a0b7288482d8a64a6bb0b64746535b8be646b29acc2d31e914d5e25592e0a5874b0c6205355879e4aec6bb532985aa4ca28efd35523be117c228891ea6ab37cc48984591b114bd69aa92f508be114446d53559a5e344c22c88d8a5eb23542298d14a3bf365422988f8a17722dc14f889c9f3f4bd45eb45138bc2144a5b5d0bb1f3e0d3485b436f8bb20fac1b784b323be2dac23e53538b7a17b29a8c2f50675477e25991dea69f0f941f18e20a69b0f8c54d532da65a09ea182c3f7060a0c1a9a5c3e507c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf047b8800d0012409a006cf71031a05040164009a03e10d481584f10506039431f86a900ba0ccc0278009001a19ac117901a813706ec7b84007831e14249cf901f201e49cc0c6900f20520a0c0c784f101ca18fc8e486a90c3e000c7b8835300b2001c197409981de403a044c6632031017621a833080af000ca218f7101de3dc480d822f2022409c1e18057004e404c0df80330126406202bd0270bfa0f0c6749011045e065c022922d0126025480c9023038e40a414486ef0c7a472404e861f044e0b7c02c9017057a0d9c0a481f1204a091c06f4033813e01a4144866a805b06c4809402199a246aa001c0332052002c80d8003203e015c0e08021005a4074275834518ae0126144900e805b002c02b81c5203207048098003203e406c1789025201e0a242198186804300cc01082f1283d0086807800b00ae0704809901d005a000c80f82ef006640a41a284eb004201248119027077e0a0c02e8435204a0cac26486a10aae0c541c683da80bb10cc0bf863f0d520ee48134003800600860cb8033205206cc33390128007409c005901b201e0084815822f0bfa01740e28003203219e414482e70d160b8202ed00f0042406c81585fd00b901ce04483388043002c010863d0af6000c090939e8007002c80d81c520320a24173800280bb3b9c81284311dce002c090818d07a62a9a010d01b202233a414483b2801700cc814901500ae065c02e8099204a040417890270016407c0a191bd0536405c00b8021202613ac09f833909e23bac80786530aaa058c0fe9019051601ca005d00f202a015c0cb8033205213dc04c902505e240741a282ef204e0efc19686a7246e1a948e4828b0306002c34740998066025e22685f080bb015c0cb9015006640a474d902b09ea01741788035204a0424074900f0516025c176834f0cae407c8e491b10d5a0bd42f08513085217142e380e301323c4a04bc03320520174178902502124054807828b00ae03a401a902b09ea065c04b90130272060432d86051e3e14c480f858d0b260bd48118321066e0fb41ef4097806640a480a902b09ea015c0cb81cb2032165404d405d806640a480a902b09ea015c0cb901d00ba025c812835b013714c4385924727c2406a04bd02b00ba00cc814901509ea015c0cb8097202613ac0c0865b0c0a14b204bc1010535017680e80332052405427a8057032e16342c98595204640640e5901309d6060432d860500ba037c812405d86b614ba02bcee70be200ce019901f00ba40ac80d8057203207441b98ee7203a40941a18097202a0a1c807843302fe18fc35481a51e4d025e3998f10806700cc80a81c90446022600b8060806711248098033032e406c9cc86570ada074480c82e7050e403c001c003204a03cc15c403380ca018407480170066403c77b902b01360cda02bc097202a0bcc02b8089201d01260248329288101ce80d810100e63acc81490130366061480f80e7237a10a418e418582023acc81482f1203a0efc17783450cca01940e2901481cf3acc8148073202606cc07380650c7a071491b8f192029000e11082e7030a3dc4049808b01de06d480a8003013a184c17082dd0476090c15e81fb0b1a46ac80b806b24c615dc815850f0b11061617382210462040414d805f00ca409c00b81850d1a0b842fe83392056141c28781d4830b497c0738429066d039e073901082ff10cc07980e48287406c115900f204e40441478ce9076618f404e8613246e05fc8098143088a40640d082e7030a0b7427882bd0b1207c42c681fb0479111603981cb0416049c12643b381ce1b942149025237a0c7600b833685e7112480981972732195c8e4828700ae4044073900e813710a411682f305da13d481484490136404a179c65723920a2c07242ed845a0a2c0c24033806650fa111c50b0671069627884f70b121674814418781e6061c78d86a4830f061c80a80f3034a3dc404981b90c3618dc07241a58652408c0d283bf204d06962268eb1203a00d491081c920520d3c179832b20420bb418e418781e6087c1458f1d02fd022604b90151dce4884812901d043e068404484492025022614580f3027205fc044865b0d523ac204bc23100ba40ac1928509039239cc7258ee7202e404c109902503fa403c0d68433088a27da02ec057201e025c80c805d01d2061c80a81c900ae403c04b901900ba03a408090250782488480e8eb10d4a472407282892035061e11183c1034a13e414581850cae196c8e486a91dca038a04bc05707820dcc0e8901d1dce409475886a50d4e472491b8eb301d2025c80a822d09f20a2c0c3800b01c5025e072828324e1017602f8109203a015c019901300ba40540e4806480bb0664a1e84f90d4e48dc0c0404985de51141d980490656015e939900e809300b43548623288a015c7b8805d0092406202bc09500ad012693b83b30092025ca21860d0442406a02ec329204a0bc480e82ef020251141d98073202613ac0d9939b202a071402e8015031e13c42c2832c86535114a26944928960ca480790270976511c31f80f30bd2118aa25d4450766512c198544da88a0ecca24832b289710cc80754498d4a4724a23d0272036403c67482890d1d51161a68349068251047b8544380d24042938c1c524e201820d2c1a50332068c814901308923dc2a20d01d05e2) (ReplayFast.packedGroup 6 0x103c73e83908cc339f413c465b898247f49d346598cb2286415688768cb30ac415588a48caf2e9c47082af14b9194e4898cc48c7f0b4c94e4627972a0b4c5d3462387d612cc21b462185b24a6a30ec2d92405186e6e485671c65184e3098dd107923902309c4af079236fa061c3cf0796372a05ac0b50186007a1dcc5cf07710ece28f83b28c1b11447b642ed85420bb216fc53905bd18162e8926e8bd30d2ca1945138932144a0a7c49b029d083e10792048b6b17cc36645b38492085208bc11700fd16ae03390388b2b176c7a842f585ea0bfc21245939b16367c2578d96819f033c069803f0d6116162dd8f2c8aff17f42bf409d813a4e241a8834906863fa204ec09d0b0a0d741aa8ff28b0b459c1b18fe4813b02748b44577893211bc26545538b72171c2df81c088fb12f423e83c506da1b12298c4af1d8d14be2ee93208977149c297447f983211fc45484bb0aee2eac15885eb0a72287225dc57709762eaa23fc53108fe30142bb8bab240e2fbc2a985df18362e0c2578619254d154e5f78bbf2422304c2ea832717de14c423f8c05183612bc25f86eb0c96154c21b83eb17f514d629585d9064e133c0be84fe89ab133c26a85348aef15dc60c4555820a39ea298c5550a622fba2bdc31127cd14c62988bbe8aef3c8c570453188fe301423085308aaf400407a908e8aab11fc6028455177d154e2fa8c0d0ace47cc5e84531a40e22a2297c5d9064e4ee2296c17b09fd12ee2ef84ba8a2711bc210450f89660902284c139063d11fe23f8c1889d7478c21d447fa43e490c23a88a9093613ac5d5813108fe17ea275c4bb24920ac450e44bb854e2e0a23fc97f0bee17d44878b97020a2fea23dc5e32839118e267852109f51116293817d225d027604e918087db17d41f7928d0d210f4e8d182cc878302bc08743bf9ca604144f443b989a215e427e43b3899e45f41cfd3bf057d0e762c483bc873336049748d83121211646f541ef89920f6a0a9c1ef02a50e4612d82788717486c3e793c8869f4d4c13d433388de17c2198c4b327250cbe12e8628865b0fd43c5432ba42e1b4c060808686532bb44fb924916950c7602e83158b8a1e2a189d20711b10bce169929a82ff4adc0b9416382fe058a176c2a525f50b9e9938d87061e36ea170c521064e463216fc2470b490b7626785d50aa505462ea86c90c0e054216dc73705871a0c36b85b305850af67f483911fcd090e74890b8840b08141108a82847b08f445982a511a908f615882a9186d08ee00a801901a1089e5dd822397620c4c5d942218b5608141868a70841b00fc35742059e4216aa0fec5371d8907ce42c81f3015602bc45341f3921a02a45ef403b80761aba0eac3af092a0e2c1d441cb859e0b6469141c58086068c10f922c8147028c8da407f806e01fa0e0c6e1067506fe24f8de5093e49e20dccc27187906ae2558cd8834b12ac393847e830f4d5495d8dce830b4ffc5f44183891e0e7410c4181859e469434082e882ff06a44de4163937a069c0cd8fba829f16dc2fd414d8032004c0ba414996ba09fa0a1c3191e0505069e686d2827f097c369921705d60a5401e8e508273006c00b80ce826f04dc05580ad130104de4e080a917c5048608e89b701522f6208ec0ab015a25e207bc0f720d603d47d140f781da03bc7c840f1895638a2075c4a71c71039e70e84af1c79039671f93111ca50386193850081bf432c80680eb2125028680290090bfa3f7a04ed38906b23fd204dc1c705d5026664e80898ad22bc203bc1ed091d01761bf848e80b705c4066827e80b33e9c868819d2199015e13d8281014200dc08e807f093e0342027cf0501e603e407b40498d461adc16a82d9119100ce23d86268043000c0f9802123461be40018021279e071c8d1820d235600cca1082ca8067000c17e820d235600cc13782cb00ee172439a91d28067000c01091a303e6136410680330101008610680208067493c0f9839f077900b61cc83dc801b126418d400b829a063a004c301077900161db822f0c19000e00290230012000c80a800b1ee2403c310901a8013025400440058012406c80780990006405414780330006405431e9237034e000c80a828f000a40a40788f1905b6024c80990172032082c3794005800640540d5900f2022406c14780990066038431e91c9000a48dc30f808909e24452003c14f03f1000e00380030019001e00386372036012401940078c36001c004c0031ee1001e00380092052071c0e190192026024c0dc4009800e00240169019037e404c013808900b20d4c027901e805b00b4003809300b606e41a99013203e3c2c027c50f2056015c807402d800e062c0018f71005a06fc0e190192052024c027861b0dfe017402d402d80063dc4003818b0012404c013802d2032071c8148089009e186a044c05906be01761a9901d2362407a027c2830c6e00ce80784b7202100b60018f71004e0a0c004809300a6186c345901b01260b9c110861d05ba07ec0fe9017057a46aa003c003201e3dc4077901b204e4044004802d031e063400384f1050640ac25b83c3045e18f4019809d0b6a024c044402da03633a48088137028205248099017040a19649ec86608013403c0cb80031ee203bc004400d81323dc2004cf71013640a40048e4b00590026807809b20521424815850b203e)) (q (ReplayFast.packedGroup 6 0x3942347c68f0ac2156465450c5819609f42e186e2937b00fc35a41d3937a03349c8824503a542e62b08caca15b17842e390ad16b907e60fc8eea83a705ac10a924d02d6017c0e950b5a2e245242cb917a8a37171c2de85870a3513761888c608177137405d50ad866a146a1fec3fd1a5d41ae5ae906aa15315cc302509d864a4eb2835d3c700324cb27f2c3eb0c513a5674a92009e1705bc6cd4e278ab23992663c5731cd1244e12c8c32907b473c489457f907a331a073c0e70956389a0eec24b03b7077478581da816f15fc0b78167016d15fe13d8281018e2d7205bcb5d016e09f21e1c3c30afd2bde7f28af30ab62bda7f2c55f0ad232a24b5c261238e1c54166414d84f609f40a6937292cf259c4b54fbb84c63eea03ec01700f93be68358214877f0efc68745199df214647f283571fe52c965ae80bb817609f2591cb231b66157c5924b238ab2159459150999dfe2ff2849c5c30d993a8e1868dda9ce34d8c0684ddf9bbe3a8c73843f987f2496a6efc5590ac6377a843c86b0486299a835d231042d414633381029c9f393c1754f09848e3c22827c2d326250fee1fd83a2964315a45905041803a005c0ba4913922638ea81cc3f50e6940c61f78493091140ae814801e862f30c439b40bb819a02ea05ac49f2056108420f8317016940ae24f83f107e602d418c842682ef08540bb821680770e9c01d83aaa0534fa421040bb8176007a813c56516bd1a9e08284ab0d4d40961699023895e4c4a330c3e3015e198420442db85b24dec255810505b52c9e2b48b26a04315a44f8501f8bea48d258dcaff1635407662d855b18ad365e2b38c4c9b1b164c25584b31b19047e6cb807b023d406e2f991a89b53158462b494589462512354cf271b51072e3548c370d52072c65d46a98d520b3c9af8c5ea033106413e4177807205da80bc2af11a9405615882ab1131404e156886aa0230ac444c4f7d85562eea36ac6d50905033e9f280ce9dc729c42b08a76823f128408f438f8546289a121c24301de0af615e8ee3071e0e547be500f855e0aa45b94d978942108421383f11b2d3fe62ad8a749fcf3f9c14f82ad11653f9e5b982a71131365e6cb831e909f3d644274fbb847609fa7d7cc570ac231727d3c29f15cd3e2e83f9087086a419a7b8c56717613db61538a269eb302bc05588989ea33b9468d4f2d8ac2364a793c55b0ac236ca790c3e327792c6e2b48b1a9e3f158468d448d86fe123278ec5671a213c6e0da8fc09e3314e492e4f138ad22b42788c56915cd2c762b48b1c9e0f03f44de4b1f963e3c162b0856916492c7e58f8daa9def1ccc97992169dd701ec10c4ee58ac234826d4cdab0ab236a21ffc01907fd3ac67588d7d0ac235e2758c5630ace36aa74dc1ed252201da74ac0b326593a4618b8676816f031c05b42bd857a3de273ec3cf01ed39ee26285fa9cbf0d1c8914e5189a23d62484c90921324272725c1b1034e43a270ec5d305b24c4a611c493184506760ce90a0934326848594dff80f6086a6f5c0cb26fa4f8a6f2d3ab215937460d08fae9b9f0a2414390a89b97126426548a99152447a26ac3e31d110c5618a8ede89a7134c26a4dc9835e3f1a6dfc9a12161365e01f92da96c72d8c2b58dda80eb01d480193a923093656867828b212d362e8fc85bd1d2d17a69ed848e80eb01d42f48ff89b07360c66683cd19b5360e1e483cf19c13036267852b181936060809221084d33a62b08be299b315845e04227844e2f741868bcc97eb0ef46f14943a596250c5fa4cc580e2000a60dce3d1dfe37fa609c345285d30168bc9189068246525fdd3a7015e19825dfc06700da41024d2c06924c9268e035806700da4142135d2eb04d526864d084350862457a4d0d161086645924cec3a30949266e12f829687fb0fac69843fb87fa0fec00f42439d22090c8188395218926662ef920d273a2674903899b17a226644cb8bbf134247bc4d183cf17f64b944d24bbf8bbe481c4cd8bd1133217b44cb85d5064e30144d19249129e267c2958bbf0622133c3618c0d8c12182c30884ef06d6067427f4c05a73a2674903899b17a226644cb8327079e149437f8bfb8622267a5f7c60d0e7a4b725e8c5df1d2d2efe4cc846d132e3d4c4cd4bab9cb238c42578e6e972f303c97f8d629707468c2584ae181de03b47c54a1da0ca03d47ce49c383da085a4dec16b050126de72f8e6092ff315464f832719091bbe267815d0ddd250e60484b317d1244e9498e5a921f12ac2538d9492130a2c74a48a9851642d242fc13710ba02bc455485980d6019c827442f885e10c4856472780360792385c3ab1e0e0e9a37fc45123b64edc1b446f38dce12f2377c52309dd1b9622a83eb094e19ea362c2a118751ade22e938e8d5f47ac24046ad8ac231e2312d1fd199100ae015862524f51aa69af8cdc8d4f1c9c96b45ad8dbe18c431d873d0b59151e42f8547138602a45f240d78036005c06b4165820a0f9494a93d4811b05940b6801e8047023401141218242241c05788a08b5b16b496a46a58ac22f4a32cca830ac22a1a32bc6590cad1a8e3518a63175a0abc47346a38d4621f41568a1e8d470aac15888aa8d430f5c2d446918c323b72347ccab0ab632d2346cc6f053e2f4a345c68b1276156c4a1468b8ac2156449c4213838e4934109468191fe19962b089028cc7) (ReplayFast.packedGroup 6 0x44241778095040100ce0e985e723e600cc0dfc015238a105437640338bce0fb482081d323e61ae41c491ef05ca09c40ba813f019a00e406e920126fe36340fb8029057a00cc20d8510806716742c68033037d00a66c68f771ef200a2019c9a327da3c0459182bd1f9a0ed4019809107aa12ac30945198b420baa28ac0bb16c114462888f00883736340d08f791fa23f4c1a08fce83a7010420d86ec8177014c05d81d28a232a0453e84a714fd0fce7bc890e83a709ec13191c7271a09ec2e18d8b00ae17ea05dcf230176014c6c581d30a7617c402982bba44617ac114c5fb018716f480c40bb80a6030c05d817102d22c9417b83f308de1bc205dc0c300a605a40b88b2505ee0bac12489bf02d20dc46c581d30176485c13e818d0a3502ee05d83711b16074c2c382bb07b208a48dc85110a2a178c794422986da10642fd8f150002080c11483410b26090215dc49f25a5090e1e483cf1205030e06182ea81bf4df421140c380a6176c2f680c30836105c7d440c3937e014c1248d8b03a6176c2f6846f07be0ea478a84f102d20aec0c6821d0bf603ac2c38419037e146412180f7199a030c06f897d241a15cc63740c381ca030c1e78dc08a33014c6c58ef5010a14644be88b28a33014c6c5838512fa21941d4897d034e0af445a43859f920d648934085a26a423c8008085218d0aee2ed85ed242e106400785fa80a714642f98053057609ec14085bd0b8e00c43b98e708577014c908829a85670df4835424586420bdc00d84df070a123a029c24505d500a615d856d0c3e0acc0298023005135d67e183431f810e160f880d1240109161c292110a32092c1228d771f7609ec8e385c703e23cc48174ccd989a35fc6668d7526b935de1c28f3102de48440e685eb0b7a09f4068801b06761464971901b0636091412590e7070a073490885190be645e26bacd7f1aee12cc6ba5211a48e0d3c9089247a48e47e41c25179a5c63fae26185f0870b0bac09383851fd5444624784e102e9402e80581a7227d44061c084a4a1df158447b504d83363f22817c58909613c067f68f011fed137626e8c68805300a4145902e9fd741347f550e780ea2c7a7f5c5190be217ac2de827d01fa3faa829c48f06fa2d72826c5190a76176c2f681271fd7509c23b4ecba2f245c41b28fea9b9337247658fb7034643ba6e4d1111b92439a4cecfb722020d3487e467f807e0c8228cc2eb024e14641258385849219fc82641d583aa0e144ce504da49e17b233fc477098a16fc0a642b3834e19fc159856d0c3e008c826835920a53f36112822d1f9944a68948fc506923f0a894c35106c644a27ead26f0342069c7ea526f9f8e06d488847158e2a3f1a931d26305160a1c8585263906a446a91bcfc722560d348994e5f867a0c1a3b9cff3246e1dca6c6ce5f1b19493e2de814ca45b093c1754a8590f6090c542520d9186090c6365205a6660c828ddc3af070d437e79482eaa0bb46a418d50578036005c0684715a24a0d1c895420b84161c527fed1cb0501146628c8f750a32491a7f9cea70cce48b27bfc1b50362069c86f490f9f663ed41a08fb08a3314641a7827b0b86243c73d84769b1b3dfc7e2436f944e29e45358a6d14ce0dbc435490f8a320a0407e834e8b2736342c9890f1b49146628c82ea9f5309f42dfc5c30bf5146628c81270b0e176c2f68477098a17ec2ed85bf001e0dc44cd8f2923ad3e8e2b3893a9b3b368c6ce89b09eff3f041a08fc29ef715648dd45198a3214ea7bcc1a71cbf397c1ac834d2241397e72f912896473de47bf83411ef5146628c8b231eeb4b8c2f585b71cf617c2591d2470a333dd41a7816b0a322c8a7bacf7508ee47e4926827a9eeb14647838b228a333cc490681331eea17c42f585b70b7a09ec13e816f0536034400d83210676130c03ac51900e93dd67ba92049eef03bc9328b6a80673fcc7fe8fa900663e8a7bad20d0266493c9318017002649349964053857615b430f80530046025482e834720ad3dce7b98f75056a3dda932c359068e42fa931d1f90d69493e906827d249b170c73d521f807e0104140520da41a487c923c5f10bd616f407e827ca43f487c9025237839e48b61a780ff0501487e17581cd242303f4140520d88ee4b8c902c34f23f307341754ee99dda3ba28f9c22904060d0410851eb8536017c06682809d4f498468682808b973ca40c6827b1d4e0a02075c261240202ec2e540e581d603928f1c3cb079e319a05dc5c709b602ea8e7c6070d7946f62e88e069cc7029490040e59c52398c25980e49b3b336c6da8c5d05b63672075d31101d603928ddc55b158104fe2ef813e8b9710542e549bd937a0a02168c3cb05a13bae0a785ea85a30c3419386fe800f001c77541e183c20b428dac5730af232c28d8c56915d535b62b08d6c928b47dc0528944a2cf49041b9821a80fb01f41d451658ac234ea1fed34b07f905260b48148a2c32afc2b08ac6a2932d7413d512f84662d2a11ac235161527761e48bd282b72774a1c815b159d445645f885f8ace22d209bc85f026e2442868c3cf1ba5433e12390ce909f3d644278970995f156c65750cf842a086c8d193caa19b0cec17f841e9d2b098474a46238ba2188a865c3d723752efe0348bbe8763010c9164201876208020e2c093038908861c68220856b066c15a4e518baa))) (q (q (ReplayFast.packedGroup 6 0xf4014821d096a1c9c06840578052481c2ee84b500ae485c0a0938b1ce1015e0df80571e4600a42ee8f37096a481c09f805905d600a42ee85eb096a481c79b814d0b9247bc57f85a108960d5c8e8807c827f00a42ee84b5240e3cdc0a682610b8e17248f785e90c1e112a02bc1bf15fe015a02cd21f240a26f202bc029096a01642ee85eb240e14ec02b813f243e26f40b3824516c1015e2fd816b00ae470a09fc0290bba17ac02c853b037e3cac01485dd0bd612d490383df0b120bac0e6828104f63eec91585c90b8e07c41d48cf10895016601485dd0bd612d4903826500b209f413d823b02e2090a02cc1bf0052099457f8f31240e095c2e38261027e051c0b8921f00f208640ef83df07520db404791d7064a01621adc929066b158449142c199320aee2b08c92856b15846fc40839c0215846fe40598502029401485dd0bd6147436d844d096a481c172827100b2020c6858335070a36541df8395056a0aa446942b587120e4c1e7831122ad020e041835f1b3a0aec4d482b519aa12ac66942b585821a1c315921b0ac23662041c08305760d6c1b382b506ea12ac1e78cf6856b0ad41da8e9d079e0aa449443b5a82224246ca85d3076a0aa449043b5a3ee0f9408286c30d7a150c42a89d30c16139c9c342b5856a12ac63a82a9120d0aee7258fe0856b31dc6fa89b9020a3652041c2b51d1a020c15d8a45148d0aee15d84ab155e158455542bb90ea3d1c9c78aa881072a3c2558a8c80b30aec02c8083072b23e46c48da519ba367c35b89b28107020c66a8cd30e56333a041c2d9282222cc4c38c4f0d6e314a02cc059010624241b3835a80b3342c1c9831100b215841df43938ac2385a1c4c93513b2380c9c78e40870b30d44ca8c9b118e4e3c640408381060d9c16c8375079e33dc74e8ce486eb0aa4466436786ce30946158e9d18510d9ea0883cf1326326463f938f11890d862b08c9c85770d7c15a83350576242219aca99149e21fc558938f12c50aee04182d9149a0f3c52342b5945e25345188a2b10ca1adc5114083856a020c2fe9136828f00a490385dd1e6204fc2e38265096a39c45ae90ad0b0e0a04798837d028e0baa132cf31245907567bd9160837f00a40df86d3242e050412f85e5240e12d47628e710532141472741bf84ca00a42ee85eb06ce06fc1b0853b00521b6c22085dd0bd612d41ec82bb066a141c18d826105d626fc6b393f903aa17ea1b0c26506ce0d840dfc0290bba17ac25a920705021ad400b83391e62142c0148281096a481c35a8037137a0b9413881bf1dc60e241ec838506b506fe1ec81bf06b600cc02882a91ee60dd47ec8fc1056a3ec21adc35b0362069c87241bf87b208140df915721ee0ad4891438998ba158c6264385855202121bac39509b90dbe2b08a3286cf00a42ee84b50bf612941fa844a86c300a42ee91f90bd50d7e51f8a2712a229bc53c82db14d90d6e7da819b1f89099601485dd1e6e47bc25a920705d609240a685c904ca0d5c00b90411d7d0d5e19c844a85df159c63842bd92760c4448842bb8a06110a121c5e1014639c4281844a83a7010490240cd83a603341b3835b06c23fa2114cf6b1dda3bc477440538452014c1a3835922b908a68ab8fd9069a4552100cead073907de1ba83932101074e06681d306ba0d5480141d39fde0d8c8ba41bf837e0f241e78a86837f2ae41e58a8082eb0a6c7fe40eb8bd616dc3664029805204c407540f7a12609ea075c029025a03ac862847681d717b42db85bd04fa1b740144039807229ba06fc31125c9033676580cd06ae0d6480340cd9ffe0d7c8ca40c38942128c18d408591ee23ac1e688f080a73f6c1a08fdc8053014c6c591eb00520212019c24312660f2c47e4029806617cc029802901860a02014d1f9005200cc02982810be6030e764834e805300cc0298afd0052107420b80bba6a609f2014c05300662bf401485eb018617c2014c053006617cc01486b91e2a3c8c82080bb01be033478b8383222102ee78a85f30d722bf42f384110832480413e85c7070617a2014c029010b00cc02985f30bd608a42f84039895e29e2014c0330be6014c014853b286a46da014c0bb005200cc29d90df09b241042ca86bb05d500a60298d8b017600cc2f982e502d205c43ab853b27ea17ec27884d90bb646dc0758f1521be104459284192832141c183808f1df226fc1ec82710052164c6ce80850b2633344be83cd18a900a601c8d8d00520a2c7808ef501ca478c07b40bb8066014c90b873308322bf2019c0530066126405d85bf04f504fe2e582ea8177145493580bb0a2a014c019813f03a6490c99a413f8a2a00cc05d805309324dfc928813e80732dac9328038827f4104865813f1e2a0e2209fc21d0ead020e1c29134806700cc13d85c300a61ae405d8b30807318547d040338a2a47bc019853924920772019c51523de163405d80531b1600cc2f885ed0e6616ec2db85bd01ba410435c827d0676033418f80831e2e1ac420f838907b602742c98201210d00ce02982bb0a2a47bc05d90410676145405d851900a6074c2f383ed089a00cc2c98241037e410412086b9071247bc2c68d8b02ea04fc066803901ba48049bf81f705de0806100859d0ca908061008fc9057a3fdc80684f91af508060d3820085df0dbc5424201a25a449c89a91312282) (ReplayFast.packedGroup 6 0x52400f456d810a158c6e9454b8ac6158469544a5894a28ca28dc5650ac227f228cc3e526991456004819101ba4fba288cc790a07158463f44e789ce140a286c561152d140e5608563150513f607c8cab0ac631a2273c5670cb112962b38a2888970c9c222444391760a9446e430782820c1a220c46f0e65106e2b083818ad22d02004c38100110fee8f88e9283af04240eb43d3879643421c9d24904310e0e2e885cf1c590e0636985df04be4aa21bec68523490dee258846b09be0e0a042ce590ace3752019c03301090d9626784fc86bf0f148ee43238ac215a45b4431d93be4ec471842fd85fa4692183ce590aca2d5a182c56103e315a457c405780ae07c2181c3030aca15a46b14303962e158458843018ace15a459542fd83be0c72132c3232061098e2b38569160d07e61bf839c83b7183c19c801d04c506e623993dc82d7415c33f41418ad215845ad40a38282028c1af4141a2aa3f641a8915880af015c2b0888c81ef132407940a386ba0d0c7ed40598ca60c440b340098012028c02c81db235101660048059093a2bf407b816b166103de02c80f7001102de5708a1c8147028c05b939516c102de004909300b1028e00485b500b1002602c800904c24e540a0400980b202dc02c81b90011014e1328f931c19002602c80a300123c3400e8b6102d607e2004c0590146014c17e80091bc5014e6f180a309be0ef41ec805300b20bdc1808219283605d2180c0751d61014e1ec82f700520c041c980531d610c0602c81cf26ea05d20b7c53721c1028e02c80b700b2028c17e801d060205bc1818f370bb6162a181c581261a05aca0d90ce82df028c02c816f06020bf4798839c85fb0bf405b416f9e62160a051c16f001e01648d680a282df028c02c816f05f746b40edc5b71e6d05be02c80b706fa0dec2c185370bb605ba051c059014606e69ee8f370b7a1ee413e80cb06cd028e051805904324e540b581b90e260c6a0dcc5c90b8e0c1c05b40a381460164a0d87b90b7a139a051c059016e0bdc6f580a308ee076a059c0b319dd028e2a58059016e028c0dc42b3813a073c1a541b985ee0c142f985f5070d028e0ed8059016e0bdc6f580a308ed02ce0dc82d9184e32fa051c5bd00b202dc181844a80b302cc02c8e9507024e440518f0d12d5028e02c80b327220e0474a80a304c217dc370850d05664f742c442b384c217dc3708301088625ac786850d0679099670b8f5b1c29028e1c080a309363a7c05940a3870202cc02c8e952722028c4b58f0d03b74f748df8588814702cc900805901fe113405182b3070202948e381551d2a00748fd939104c23c2c01483fb12d63c3426f856f05f616ec2e683070612176c2f383d3073a076c2cf841b081e1b0c35e8609234e1294132850306ca2c9c220436586ca50a2281d199227e43241458c5e84cb2d342b48264894b17fc2c9883d01ce148426784ee8837106c6c48e111be6380c7058dfb064e1484253918c883737a42ff87370e7a1afc319841b094a0d9458e844086cb0d9476a8ff6894b460c89a84bd09ee306a20dd13f219246641458c4e85f702cc02c8e9527220e041598261240248ac2fb82fb07523cdc1ef40a3816601647858e950bba028a1c4d43b1a350ace1c080b300b24e4478582b312d5028e900801d0146112a1c0c059070210541c4434b86964a8420d9175069245b21c0c0b300b23a548fd939107123cdc2dd85b90bba176c18d896b15fa12941c08e5e86970d2c60244db98c2159c63c434b982645c41a5916888370d541a19184860b17741824389871202ce059816b069e02cc7838058882f158471240c183a2086a059c0590166030420ac47527b9030602c821901822d82131c4df2619059e6738165a6ce0b4c16a8c24816700a420a80b302ce098c79b85b70bf6125420b865312ce2bdc59f841b0abe2d3c5b28b57160212ac0b2441b9a0639b472b82db1c89105e4b38af70ab615a45818b5916a20b6c5b6426381662d820b7c4db23a24b320b3cb310167016405980c1883617cc140827b018217242de85c7082d02ce02c82630166059c0b793c689cf3cdc10c44418b2636846d68c570d22346a131c415088102ce140827b01660304131801e8883137c00e930d22022bf220dc16f02ce0acc98684df278d105e15985e8882b362c02c44118922122a1f6c56921190f5649e83bf8ac2251a1c4c261272a086202cc059071205ac1a7438980b20e149ee85ed0b6e0e2202cc38500b249349ca43b58d020e562b18fa28727194c2b0856718de379c16c8ce080b30e142628fa9070a131402c4389a352086207cc5670ac231ba079c0f3216203bc7ef40f381e603e47ce40598992494402c4385805204d202cc0590bf50dd618784dc86cf11dc2ee8f3686bf3f7c1a3915e86af171c82942659c66091693e8e4884870df4247423b8ae2331a10cc2190aca158c2b08b2c84332d8c2b38569166507c644880578aca15a449d40298052170c02b91cb04f900a6014812d02ea015a014c05703e2199c02b81f10052073c76941f180ae00a4140827b006216f42e39207096a39c20e6c53b1d8906fe791853a80af048c02b4147879e31ba0a0d201260a046457e413f918a03462b088be80fb3a8c704405780523a2c02b40598bf217d42f9800f27d646ea02bc029240e015c2e1827d04f6)) (q (ReplayFast.packedGroup 6 0x4e417a42159d8a004429d406f842e0e440aa821b042a01bc0ef81150e421a7a10bc66d0ce64a14315869f022a077c037821683872d8480d8392802300ec008409b8ac2039201dcec501360a4a008c011249200ec004857d055a3062008d249002200ec34541c18ace0c445e2403ba49200ec7458009038207f425a83170ac20fa40e18bc1055a34820e1c1c3099e106c2e785210622117c2b3827317a60cb45fe86250bfd09ce15680c91a5a0cb46a941c1a49200ec7458011001207f425a83290ac24db426788f7128e22ac4998521057a173c22d83b501920cb449440c987ca09ca01dc5df2492004400480c9038217b42f581fd089a14741fb83e70ac2133c20d85cf08162fc41f18bc1064e0c442e784cf080217cc2b38bd309363a249f386ff04ae12cc1e28bfd06fe00ea205c2ad015a34846a4831107c6023420543e7889a0f9c1fbc3290ac2133c20088f7057a251c455891d0b9e0f8c2b3890309363a2412d8e9f11a10706064924903fa0702139ce891dfe09cc191c6c30c1213ba0e0c011001207041f3856108360c8c1f4cc07055a356a191c323055a348418c8d4886472f045f88319862209aa0e1cd69055a30520e0c329077e158420088f7057a24cc135891c8193177c9248011001203242f6846f063103260fe92490be6002419180c90386070466c82ad1dc907060e18009249207041fb85611ab50706004801124920fa429081c3099e12342b080e50bc2354c6a481c11759178623082ad17fa2fc42c2d3c909d33ae49bb448d8ac2106e60e82ad1ae1070e004801124920fa477a90ef27e614842679249002200241fc8561115624740e0c5df064e1b9412b827303820a5487f81c323190fe62b0892887ef0ab47a143e986520f9e1f385611ad10f9e15683818ac23052194c561127d0c8e008800906334db418bcce9055a4592064c0112492002406485670ee61994156868085cf23ac1568d1081930fbc3c540b987e202e418c80c9084d0ace18882b280234e7400842b388a2071a008d249240e00420a0cd93178236d43f889b080230044387814083170f3c298414197a20024798841b1d8a14740a0856106463c14188818b04d650520c4c3170c090046924801082c347640abc6bf023501e6133871c8023481c2b081fd0022002403c83111b5e364c6d18bc11b6a133c2ea844f09d213b4201811b8dd23d5a03cc07903fa2f4469d81571c0101e65e880110ac20e041888f048023481c2b0807903fa00240088da31c52397460383e30baa476c2678521011900460048bd100f207f40b0801115ee11340c484cf0a422f046c981c71e4e095c12d871d19b500460048bd100f200440fe811b0311071e1f193ba8237133c2ad818b0b9e071c5e08d9307c6113c08d41c7899e09ac5f88e37038e13bc37d862d25060f843c5934e84d7116c2e78327095e4f9a0e3c45b0b9e133c52282730d963a2428b83e1269e1e2c71b418b899e36d460e8e3907c6175404691da831336bc71a8b0108b61afc3748f571ce905b624a848c82c3481c2b08009032e0a0c2b48141121e3c14191832908b6133c29083e30baa046e8ec808d8d8618b4304811a80f300445e881fd0836158469d8e010ab6384c2f98157031211b4a0f83f92382496c2e483f70b0a09ac0e3808d00f1055e70b8d871be2055c22a84af2425055e7078e170b9e181c8d38d870bc237c423182f30ade014c9d18ce4823713bc139855080232f4417380110725038e1e492e480230f6404285610ace35f45e88dbb08b6200c4008de300121a0418d80e9050619540c58ea1099e14842e78a450d96145c6e3846d07f242f400890f902da0acc08d860f073900460b0815704e63a241f383e90022038a28bc45b07c612bc90c418b8bbe062c958853709b2371c28b85d1095e4fc2580cdaf1c6a476c7074af78a3a507a489c25b1225047e23991be817f02fc239811e95c3057c981435f86be11fa569c55b10f522162b48884950b15a4430432b80120caa522c6f70d7e101c20785af1db106261348188943b287c2b289ea93df3dbc23f49d994ee0c4454b42e78ac20b9a4ded221020526e62e191ac8bc7178c4cd457d8ab635b2201c6bf0cde1bdc277917f04ea100c314422f845e15f24d9c01d239926a62b48ae49347158465c496b8ad227ba4b3c4cf24d9244e26786e489830f3c260407980f2086a487c5610ad22b8a484c56f0df1234e1bf8e9a910f052438c48558ab611fa136c25b1225054e13681528313062499547738ac234b2395c56915ad02162b080848e4f159c5e7471380122f0a370c6810dc11bb62b4856715a51b8660786bb8ac62f3235ac19b040914262b38b7e89bf096c330441f884240a4284841e82a713840a9424389be090a1f8c3f11d210f0e11783c28d4b472c6c042138386084a298c5d10a61033e24980cf192d1a162b38bd28d03159c352465984b2096c51146558ace15846f345bf8ade4e8a1f6cadd0ad62f320f5c5bf03d5048687583ed110d04762078eff023a0484429461584d2063a309c56b0ac62dba2ffd09917c517a605981cb064e15fa2f0ce0f1be20c9c6c340e781ce15d407245cb8ace15a457445bf8ace15a44f9459588ae3d5a0f5c9fd0ad62a0a0c1c1eb0305162e114859b0139161e7668fc303323f422c0c4d92831052600493f6803f) (q (ReplayFast.packedGroup 6 0x3c8c0b080e900220a0c18881eb142628841358a1a83d70c4452286ab0d961c040f58aa7158a0f8c19385d5099e46741b5843b08c613fc1e8822d247907ae1888a450fe2046c55084cf01922a6c1888a450236156c2b38aa302da29f20b0c01114aa2a2c54985d500222a64257855b152a4c4c03c8cf8810b04749038317002202140b086150ac218920b0c1610572137c2b085e103d6143429645e19a920aac5f8450d82ae3d4a26fc5e11e7d0e165da82ab1a290ae60b0856109bd0ade5f282ab1a7908be5d982ab1a2506965eb82ab1a5d058600881a5070a08542b089d902c22a9210ac44f08b629aa0d2c0110a19021610a84f1062e04742ef80110e6611345f081a50c2a08bc2b08e29180e33fc2ad815d04b6398433085f3010a46b44eb422f8ac238020d2c5df0e662f842268ec50a3a03a414182b9034a15841178c1d1c72343c0ae855b04b639dc32a866126b627a2117c2e50c862fc45e082b70622156c06f860d0cf206241e3873d0c8208bc94d464382ba190c6c98ced0622096c2ad8bfb1c6e272c2b3935b1b8d190e2ad85670c8635f46d98cdb26b6096c33089b08c8712bc1888a450e0906962ef873317c211342b08df11c2e33942ad85671c2636ec57f935b1bf227041f5810503490ae617280e900220a0c15c86430ac2287c5658a9713b21e0c3c08a77154a291497281890e6e0f44002929a8c4b356c1558c068afb2f6c1558d328a5b30741558d7089bf2f8c1558d3a862f2f4408e43138ab62b2208ec11d04bf097c2ef829682b7056c52f4273923a234426f885c823b09cc2ef8011062e17b423b86630afa1b4c189852d0cc60c5c2ef808704e617b423b80110afa1b4c18983c1023a0ac42b38b9d0ab611fc3128079171118962f98aff235a2e8c35b896e823b198c18b85df04e617b423b80110afa1b4c18983c1089a0cac18886a71d3e4fec8d78495023a189445046a7912a156c2b3847f113617cc57f91ad11421a9c42443138bbe17ac29985ed089a0abc15588d50626238c18886ef0df618b42078eff109a1c8c46e46d38bbe17ac29985ed089a00443698a0d14360cac5088567141e0c444408e9f142246bc24a811d0c4a2852440c5cf141628242b382d3141e4c4c57f93708da7177c2f585330a3a17b42268011111e1b4c440832a911f404c52848818622159c44082ad14be294c26785cf15fe032452c488190f221b426785cf15fe032443946d394aa0ab44374663810e3c8c18b46078ace283a296d01117350f065cf82b111390c5e13980110e66113466883170782158436943c180221ccc2268cd1062e0f04668856117c622ac5cc855b08fe1a0457f935b17fa1adc4c043c1855e05742b0891111ee234418886630d1604dc9ad83b4862f0c5c2b08a1e870b15845654317862e158454b89d9149a02b42ad840f158e139c363935b15fe18d44b08aaf020a0f02139c27327860e12063c0c70562229a139c0870c0e334444080111e460cac2be85df0bd614cc28e85ed089a12d444782951e2a09ca14ac89f05622e82139c5d111320ac406382731746133c19393770dca1b3c12b86110a5a0a5244cc8971132229c44a88a105e64a7c9bb488f80220cac2be82af0556235446d88e31192159c257855b099e096c46b88e50cf61b941f0878b11b922066688011096a177c2f585331e460cac3f8857d0bda11344408a0b142640945044881802212d42ef85eb0a661fc42f6844d111e3c54440488f90e20ab452b488191020ab452f8a51147a244c52c488190f2219c439811b099e096c7f24801a5924c4c2e785d117d91fc62e785d115410cae1958773a6c222b41588bae86570cac532472190d629441568a0c8c0f004430383e88da724cc1578c068c0f0fdc1578c1927ea1a021fbc3b527ea1a2a1f4c4e727ea0752195d36f10fd056e43c82ad1435031e47182af1751021e043815b018d0a667a981b1981a1b0a0adc25f0bbe0cac14c40c78362031c043815b23de481c00883f707d22c3c155933687d30fa4a1d82ab1e250fa630382ab0ad20fa457246078ad22c245898b1906322c2a1fbc6652042181c188856907ee2812303c56913e9056e008815a8bc30aac79e415b82b60e4a0f5cbc1055634820adc3030556243a0a6ca5506222942063cbd1010f1784008815b04be053412f85df0da6485c06380870529056e0ad860703d61c8415881210ab615a49fa888e8e4306c458a93f504c519962b489fa83d7177c2f6844d1d8a14cc28e80110cca156c2b481eb13e227d443089ff14020c4426785f309de46b437d89490c5a4f12332c0110ab615a40f593f5140118562b08ab88c0f06c4008839306060ac402b45e1836217842b4860705620aac4404607a4ae2b3a2f0c01112d615a498389ea8afb15f42f082b10556228a2f0cba5055e237a2bec875142e0ab452d448da02a09ce80b8b9a82b7055436981b10022056c13982ad0562502220dc5cf0ba237ba205cad704d62b7a1fbc9ff04d627da1f4cadf15a22b5418c8ad687cf156c55b43938ac215a450143298ace21b218bc56110f9093e2ef824f052e0a4c8f7861485eb12ac55341b183620bd2134ce4b1f7106c68f780110bbe06c40c78292836309a414b41ad835a3dfc6e88fac835b06b40cd81b11f7909ce570827285eb0bac008824e84e721840ae8880842f) (ReplayFast.packedGroup 6 0x363c716845b079e100c0b6883c82a3193c6008da113a637f472a80af08a20f8c2928575064e102436186bd0c22054415f883d099a07e2327c64f1b0a26b4411464f895e0f3c1d584031c0a276c77e8c0a8b6b2f440e14441824e070a1c2ce6f09d2399a109c5591c5d070e008811b0386084a195c01104272e5c2b1832a8387070c2ef85eb0076126c74f83850b6a01ec1098292870b046c00881c303fa0cc400885df0bda11341c284410c4a0f8c4dd84090d7a469c93a8b9722fa1564259831702da1a2c60c82ad1ac1190e2578457879e100a0e1c11b00220ae41c281c300220e1419882b9095e2e5c25f86e7234e4b740fe92748387115422b88f282371c3c01dc11b038600ec008939d0cad0cfe5488bdd055e242a17fc33f06760bfc2444641a53e45f2312c90b1a6a0ab45ee41c3a492070c08d46158ba249fc9df8e0688fb129c1f285d524320c9c365864b27ce1b5c375830908f9178e2e793128a33183439e82f2891b0db48cf43c18aca2b721c5cbdd055634d208dc03b02360f04008826994e23df468d411b878200ec008857d0076123413483c10716046a274c45b07fd046e2ef80110b5a47bc2f69207089a137c2f084e90ad609cc1558a8315fe046a139cc1117ba0ffc605411b9586286455e8a83155609cc54885190fe2046c193937727ce208c36b864b061202bc375847d12b917866b28d5f1a6a0ffe25783fe8b5b3d74607457d98024c946ab452d895e100a274d25515b91236008803b0782123226fcbeb1a860aac54f448d8b1a0c0c28d85652429118e25392ed1dad106e2698628880712f43fe917c878309a4903924907160c1c9248b1f249200441d581fd0782399c7188e6f175638241ffced70c961bac7ab43c1802215945b28b3b16be2fbc5a343ad8c1a1cf21d5c45b1e810e2e5e88268862f4c2c5fb4269802200ec18b8268870b2fac6a182ad12310cc69848c10865723fc5e682ad1a550c5e00892490cad0ae66008d57055a24b2134c30300ae0ab413442b788ba116c479403b824e00ea127c0af104500ee008803b23de3cc41278057055e09a656e8565181d093e28d8ac0807700ec924824e839b066c6c6403b80760732127c24f05d5063e1348e4b2099002e005818e83d727840f58c1080170ffc005429598022acc157892c84e72b0c2558aaa845f15d473641eb815e382a0d2d3850755058641e89431dea278405489e11a0e396c724838b1c65056e0d0915282570b4c2558555020a16b208ec25b0ba204141f59299276215bc36c86df0c9e18ec266871681930c241d640859db63a0c184836d1ed10046042901f0021031e2ad8ac68023177c04285eb0bda11bc745939d00220584299899b019204ac063848d02623b9c26285fb01a6213c0f140c7845e1134188855b080e1b0c35e86090d92056c08e8773034a0a549bb80c6834b0abc15586ef11c5056e0988ee7098a17ec57e80d310b6078a095c5df010a4e742f6846f1336032409581ea8193021474580110bbe17ac0b08533034a146428e85ed089a4e74095811d0e42056c1958311099e1fc420380c90d7a284c3649376834b177c2f6846f089a3a2c0088a8d142229a45458a9319a20fac2678a4104b619ec2598a9882c3177c2f580110a76178c04281610bbe17b4237844d1d164e7400881a50ac21a8c6688131045e04dc20486bd23ce09cc15b8bfc84e70abc0ae8272856f2fc460e8b9906622602117c3e507c62f9c1578914834b02142ef85ed08de4e742b081a483d70f0415782ab11b1069648882af17c505862ef85eb002214ec2f18085273a00440b085b50262156c23f8a61055a21ea0b0c0850bbe17b4237844d273a0044668856110fa2a5c5578961271e293208ec11d02c20abc15588dc82c32e8c15888a0823b21cc52c82ad1429021612f8084810f113c54c4085823a021c2ef8011062e02148f785ed0bd6481c226851d02c23c8c0d281eb045e2ee41558d18845f0c441178be9180606c67a983270baa06c2117c311055635646a086ef23223d4a0f5cab5153a285c53784cf0baa0f8c7a9808d862202320d2c57d151d05862ef80850bda113408e9207010e47bc0b081eb034a08bc1c283e3056e2f0c5cd8bbd1b22046c26786290ab6095c23f881705a61c745c542b7a40e0e142ef85ed089a057415582b704ce156c38e8d1e856f32ec2ad856704b6347c68886610be60ada117c1a503d6058404285df0bda113408e9207010e47bc11782b917e62e8420182670ab61c7423f440397220b4c2ad856708fe2f1c0b6880085730c447a986c30d7e046c60b83270baa3032117c3110bbe17ac28e85ed089a481c8f782ab045e35146a584cf0b9e1bbc06486fb1a7e18b49d3872313310ade8d68998845f0c4452286e905563d4c36186090dde3d5c6b541a583d60584042811d062e021c1179207034a177c2f6844d23de0adc20d84af05722f7c2b38bc508063a7c24a8bd909d212fa201cb9f209e2e3a15cd207034a0adc257822f23de0aac69b85671a4a0ae4133855b0e3a34e215cc4cf0bbe17b42268cbd0ab6096c69c867b07c21e2c1fe41eb810a3c8c04341618bbe02142f5851d0bda113408e920723de0c5c04380111e4605840f58a0d14f229ac5398d910236133c20184ed148907ae043811d062e02148f792070bbe17b422685eb0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae41958316867f001c19f82af071d0cfe00388b3054221aa19cc86b08e629a2198d2dd0e7a18cc7ab431780520c5c0a0432b963e0ae40a080070ac2315c150870f14e10ae60a082b9062e3c7c003829f1b510c5e2b08bba8573001c15c8fae85ef11d49a083310be10ae67a882a5028200242b08a7082830cac6da82f71b460c5c6d581411362481c15b929b0e6e1afc15c8d7d244e4b446c342b9828226c46d5935b1e4d05060a082b91781050608582f71b460c5c13883391b0e481c0a0433988e636ac2f685b70ace1ae46be42f785ee3484099832b85ee34840148bc1065623da198c5db0a750c5e58f8db5000e317416a8d210e1e29dc01483168657001c1518c5c863b117403e431785422f0217bc00718ba0ae414f8bc0857300240148a771a42001c1528c5c856f0ae415b8bb48573363c17b80070572314453582a3053e23bc68a8f2d06274f7429c810103b905de0f682490b6605140bb430ba7f24f3c2c042f785ee3cc453542f7856e2ed415cc0070542314215bc007001229ac0148d15054a314214bc99d21f60d8c1a48fb2852b224c43182a5112d0a4e22c934884e7001c5b94269835206ec7df425f94260a7c5164257a60a07d20ccc199107a38ca122d117034e3f62114c339045108d622781af895e186430241a3899e13fa0cec5070679066641e824482a305440ce81a30332161c2198f9883473ecc2198f96833b3b340d781a31d9d05460a88433213606747cd4217885e2682109cccb1d6d07f67ed83491fb904f609e89f714ae08dc552413d827a08d46a441e58bee003c1b681790bd200020f0c459016506fe1898ac2829b053452e41bd9222114448e41518b0e43b209ec239225d048e51280db14ad046e10b833a810b23e44a08327123d00ee0e7821a802304dc2a3857503e5001e12f803b273a00ec00380110e663a2c0f2811b203e131477385fb0a1e078201dc03b000e004409181fc807706fc042800700760044091865709be47bc5e885ad02a204f42be82690b5a0f3c0de92e506120f7c76d4123824602120b0cabd02c2302a0dfc007002206fc2be865709be09a40de845517a205442f08273055613a455e41bf800e00ec0df8ec4841b0f3c75d4187830e4ab20e6c1cd07e5061e780834d06b245aa042c0070022021410686570bbe47bc5e892070bda09a426f844d02a215f40de85e104e60aac0c3420d810a3c8c01d41fda40e195a0decac3037a30420e1c4ab23fe47da042c085000e070c9038aff0dc20ed415784e6838700440038085041a070c0fe420da40e0a520fec011240e1ccc4dd833f089a078403e81e595863044157893c83c32fdc55582af1245070e25a8084837b0aac6b24187849e25720b0c2ab1abd04f6273854b05561b8208dca9f17d60abc48c40858022001c042857d0b5a09a41e784df08aa177c08d84f10cae2f441098151095e174429883e30c1a4b9425e85590e7a197418586e90dd61b9c30286bf0c96163c2c8882d087210dc75483470c7a0a4c14b817b04ae099c2a184d7027a06f452e8519149105461c58a908237195c26f85ad0afa14ec2f784730c9e084a042c127000e1ccc01d84771e2a00447628733089a334423b8085052a05841fb8de30e66004457e841907b2113477384bf0aae1ba41c281871b061b5c18e40858d723c542e081610482498468691671e05001e924800680fb0544664400780fa3a2c08d800700fa481c1954007823600ec03e84b5240e179400882b90c4a0adc09a807b09460cc41ef83af010a3a0c18b82f7038607941fa837f1eca001a0e1c5f704ce08345254151a3fa47da03ed24900f902fe257861480fb01f49ce81c280fb02fc00885b500fa05442da80bf03c22414008856d03fa00446d6845507a6158c3918dd71b6e37342538eba83c302fc4828011017e15b40e18151025a16d405f81e10a6e46fc226839c83c312bc00880bf03860e140a8812d0b6a07846d38d85089e100a0a8c5b5017e00440a8807d9cb238c46d58ddb00fa38240718e6e82a316d405f80110236084c00881510a6e46fc2268905002215b41cec5d1002212bc1c28531097a1bac6ec847b0c964274671438587a60f346bc41518ada193c48240c988aa161205fc1c3273a070c01d801102a2032472c8e311b5602fc0fe83851c1103260a8803b0386004405f81fd019238946f68e331b1e38b422d83cf080620f42ac8e2f0f160dfc2e2839c819300ec0a881c3025a02fc0fe80e9032e004414180c91802368472d8dfd1caa355c22883e3078e46bc67d43c7864e15d429285d126b20b4c39b87390d06192c326863f0d3e10ec33e80e0819300ec0a88011038604b405f81fd00f60e341e38dad07560f3c7348e0b0a4a1564193847d1cda1bfc0648e48878f00442e881e117761fbc3f68da71b0a15d496e844f07c6208c0c48737014e02c413a841a83c312bc008803b07560f3c20181e100f2389a0f0c3cf095e100c29885e105a634020a8c01108820e340e180e9007607ec14185b503fa054472c8e311c1236ac60789df1cce358c1d583e3015e3bf42ea832708c610241e383d11c8e1af43638495250a1b2431a8e9f0876043c68289a5096e096c31b81e10a8105460088151042736b472d89e11c66304470583cf1df905460a886550c9e084a32aceef1cad05460a88e251bda) (ReplayFast.packedGroup 6 0x34c00382b9075e403c7918a2715ce092c0ee86a1024a3314626414381d60ccc091802901a647b400382a30552050c15c83af141a25c41258f2303ba1a845688125198a2ec20a1c2a301d60ccc091802901a617ac2e685f1089a47b40a1816b17da25dc5f98bd7015608ac5f885250aea4254a138582845700a407589770666034c8f6800704963c8c0ee86a115ae04946628bc684071af48d386c30c2214942ba8601050e14020b5c0eb0666048c8f680290be211342f585cd02860a8c2de800701b605ac5f28bdf12ea0c9c1018bd909664ddc97c862f020a1cf45c7917d059a2f8c8d181dd05364a2a101c123005247b41998bdf01d6034c24882ff20d2430c29089ba82d7036c0758333024600a406991ed02d60c9c0f9906f068a0d4c83381091f0505ae1f180db01d60ccc09180290be211342f585cd054616ec21d86cb0d7e3a4c740897302d625e48fb8f53137505ae24d848a82870aa4151894b143607fc1018a10824703ac00385f1066617ac2ed844d0b7617340a1800902d60a9c154894f14ae297c52a8123017a3a4c19383e309d505ae0a18009000e08ac11f8051056230f461d8985189631140b58e93064e1b0c35e860b0c221b241b58e070c460c346238c3f0f1630e211fca2d129a08c651a8a2b14763a4c19386bd0d92188c2088a2e8457001c11e8a268287001c11581431fce30da0a1c00704620ab44b68b8116ee2de41938e930d7a1b249d68411028508c60038b71187a30ec6258c451e6a0c9c35e86c90c46104461f422b85460a9c4b78b9b173e2e845d4820387c63a4c06d832709d505ae51285271889050e5bc8b8709662dea07ac20f0012227a076c007052902f60038a511eda21aa050c0ed1f1d025610188c481270eb495340919156001c449809105da218c79b85b723520244003889305da218c79b88ad0bba4f742268897114626ac3484091914a0bac1249404811747bc79b93dd0a7207742dd836700be197c0a14043800e31e2011c3f32236008c220804303360134879402383ee001483e83f31fbe03d4931810310c90016795800504263cec75a80f30dba3cac002821300463ad47ef402387e63cac00282132236008c045914280473cac0028213014a0fcc118926321624364512894d096e0ba48e486970c3e191c01181148117024c10f808b2161001679583f3000a3ad422092630122031404a8c49013f1584329409598961b6c1bb80b30396174402c83e881233ad411f83f31faa1b740029263189611047958049026a17c4745825309524ad41bb87570142072c19e816b1eed010e88d81a1228500161f984331d6a0ac479583f30882012405e800500863f1c0dd84a92275010e0d481a70952401a002c005033606a40d38fb71f56401c4df92b501223e02002c2a5056244cc7e390d3214a025402181bb00d212dc89d925f256a001489e409180d20a94158822b034e40247d28fff076e027c048866a8883446c0d38fde88673ad47ea442f997232cc2b88cb688371c740ea44139d861c621fbca1b14be0a7c51a43f3a36e064a14ad2c505290fa6109857f02ce194c059832707a7114414c408381060fa41e9926b1a650fa61f4800718ed0fa654783e907a600a469943e985422f6a1e9c00718ee0a7c1528bdb00122a3a0fac54d03e90f1e14f8a10878737fc9228e98875f213c47689a701522eca1cec955142202a4437438f879e4af21c2c49908e10b0e255810505850de63f0937a865700a443b800714660a9c52e432195662a7c2578ac106560c8425f432b95662a7c22783e915210c8637391a72152181496e8abf0ade2af49da8a490c42001c51942e7800e28841518a3a841f001c45c887103fe0a9401488da83fb24642b0891c83ef00247f940cd801600246e592431fe60332023c04703f9002e265849d1b96490c0058321019a07dc1078971176604a47ac420f841e269c054812911d9083e094884e83ef002c9218dcb09960c8406685f1093a07dc5d88d732486372c0058321019a083c09993dd067d033618d80cc841f132c005849d1b96490c17385f103ef14e42ce831b0cea26cc0b98ef91d4a083c9d981f685cf132c0058321093a372c92182e7063603346bc4321809a3d8433340cd819a0cac2c542e785ce0c44688829f000e3132173c31b0252034c14d908521063e341b182e680170c8400585f082a340cc5e1400b870a002c36d82b6801710a42ce84cb0bf20cac1c2837906ee490c6e5831b0922127409480d300160544102895114d23d647c5400b8326177c005415182a237221c5ca51053e289a10bc2171b7d0e1619592431b960c6c04e837982520192195c6db03390c863598f5e862f116490c421d895e19a4302420391560a7c47341ff83fe0a84154889e83ff284c1518870833f1b341ed418d88260c8209dcdcf1151011e1b1835122b9006e89492368003005c00e8061062e08740c6800f03d2011c2c685f50be6005c00d801d06da47449c28001040647cc1a2923b0276067c2d0859b00ce07fc16b925302f213e41e18240843b005c03083170bea17cc00d801d043a0de48e893850002080c8f9834307be132411f4317857216dc797801700c217cc09d8533203a17dc00b8061003a06440f48317070a0cac6d843858bee0c5c0be8a7906570b640bc4317984228fc0be8cd68573)) (q (ReplayFast.packedGroup 6 0x140490382b70e66289c0148a0d04b22544537833914d2156c2b38a7527ea299a19cc4cf042a071c276866085bb00a419f8a0c84f314042ad856714ea406c53340018572000400382dc8003001c53484b5056e0e2c2998a730a3a00042808a0d02aa289c12c8339054621ac2978279014a1102297c4cf0ce219b4304926d09de0fac18486b114d90e2e0008173141a17ac79185df07150ce6151833885bb289c0008a0d12a2055419f80af04b209e431c91ef240e29cc15b83e305ba1402000c5012042001c53c80290a0202f40b88169278e00042b3852f14ce1ae4534452f805229444a885010ace156c5338a750be646a457f8a6f14da221c0958a3e84d309a47f181a7223d140628385011775141e0038c57001200a453882a51a3514060038c5705720a8c14f82a111e6346c53884eba3de0c4a0cfc19f246112de2db86b883af12740eb84df1e46301a222c0dd234616ca1b2c1052846307a121c6bf1289075e6008f4302f705ec8f78c0282f705ec6008521177105ee7a28007096e05ec23e849d1d3e091c2d48c010ace156c5e5847f074a270a0bdc4b7088a020c5d28c0916fa0b545dc849d0b9e10cc2758a1705be091c2b791b30e6e1ce434186bf0c9a30042b3855b234a3d4c1b28311179611fc0ef8be902f6456c121925d1eca075a275c4f1032e05f40c9911e888b12dc2978444896f14e423e444597722fa41938b7d09e20cf425b88a30372111450b44df8ac2300226bc2a90121127656d8569180111f623d800714624bc450b447b800e4f4462082ab16f911c616c931c88c702bc041443388f62e4c219849d08fa118c2f88471237111f6003847c893b11ec5c9800709ad11ee0048a470052001c23d444583261112238c53908e111f623e8b9309be1274523447d985611f426fc009172614e426f85f108c610ca26fc0091726135e615829f198512de0748120893b00a423dccc3054a30aa231d20708f6179c2318f3708e111ee6758473010600a45c98cd51d8a47b46158cfd093a1af423d449d99d6020c1f1926d099e33ea23ec2a1148d11ee7a98cfa886710cc4664463800e118a238ccff0ac233ea231ca4700522e4c1508c2a88833a5c23989bd0b76108a219c007054630aa199d2c526ca0ccc1548b70882315cc10e43f18bb614dc9eb4091812222921f4c55509561cba1dcc3f10676461a048c56101224ff21dbcf95086a3e0a1d7c3af03e60c9c42843ad9cfe3b441cac30d056d033626380cd0b4d002e262800a86a749fc9df83b8868b056450389ed02be28ca199c2b126c90cae1f8902a846317441f19322824301d40018121054617ac49a85bd04620b6416588cc8463000c0038121258201d4151893523da24bc47885eb0bba245c1188931065624cc791855f11150cae7a493bf1ca108c603a81210546000c00392c10bd6177448b91ed125e17c44788327089a16ec1508875126a022c4998f490e72192c311856312421e2c47e408b8006001c12585a901160f6a090c115000601d445191ed0bd617745f480db18062ee419e832721861484600411580ea000c004811510ea0a9401488de822b002403a8003054e0aa40148a5a80eb000c0038075022a04849608c4116fa0ac40048a308243000c003811502423c8ca0841218006001c04c811580ea0454118812085ff15a44f64121800e0484621800905620caa178ca3900122e12118c5eb0b6e01d408a80030ace08c435c92e285db158462442cd800e30ec1588a2a822b00a403a82ed022a17ac2ee85b7000e15841788f23059a3232178c56900ea000c0038125060a022c2e542cd8ac2001c79180f9170a1ae41668c7e8413001c8078a26822b17c422685eb0bba16dc8f68007194e321c0148b7f055e0b345198c7918ae0c9c25786e3131e02a42ca86e90dd6191c337864b0e1e04547708af3041209e2176c007195a17ac2db800325c6159c35c8c7085c315a457d41478792051a166c45d095e483c79a429b800e312c15682b1170e002451d4231800e30e415682b116ea0024514422b96f20024516416b988a09ac61e4121800e2dfc1568c4280eb001c45f8f751166231c00188bd0a5e22e425785eb0bb6230419e82e08007000c775812100060ccc0b58eeb11d623fc18d856100ea240a0b5c16b071a000c199831b045601d42b388f280eb4e5c2f585db067a08c42d48075048e0192118c5eb0b6e3faa115c003072905ae001856b0ace2232001d3970005050e12586a082472b345ba9233198903ae86080ef23963fd2001c12301d6001c19991ed0052034c0a18003130e26444c5898912da0c9c056833d211614844c7400382860ccc09180290be247b4003816b00e208ac0018231282d0a562b08c868463001c09191ed00520ccc0a1816b00e217c41158003046208fe6588561194d08c6003812323da00a4075833301a6050c0b580710be217ac11580030b761134193833d2116149463f8cb91cfe1af4364937708223262115c0070666048c014814300e247b40b580eb01a617ac2dd85f1089a08ac5c08b79140e149c193833d211508ae00382af046228b2092c00713da0abc56640039e4603ac01480d3000e092c0ee86a1024a0cf40018ae915da2bac57a830d064e0bc483f4071815602a45bb400384961a84001807118c631ac193908b0a4231a20b5c0eb0052) (ReplayFast.packedGroup 6 0x3d1a022c57507c6113c25792dd0aaa062429693450e6e0f3402286290eca134a177c4db0e660bbc2a28581015e264c2f685bd014a09f42b085de8b03160426d87330a210bbe2f1858109b60bbc36d8733026217946398c7f0bc2020a2f2c13109b604b42f1854505de1b6c39980ad1172179445e45e38b0215148db873318f602bc0568991025a23022c0c4db014a17b42dd91b70e661a6c2c08c6b0ac632c22c0c5ed0b7602943998c970d36144c21184db05de16e48db86db0aae1604637855d040232d22c0c5630b02318a2a2c7330bda16f4052827d09b62e1439985ed0b7a09f4a0144db8bda16f4052827d0b9a46dc2f886db0e6614e426d8b791702281c5b98b7f064e15142f78b768a8b17c429c85ed0b7a09f42dd869b084611049fd8063009d136e2f88539014a17b42dd873309b61a6c211844100c6013c88a44418be214e422044db8bda16dc399854509b646b42f1898889b71ccc26d85458be214e42f685bd014a09f42e685b7236e1b6c39985f90a8a318c2b38c868a8b17c429c82ef0bda17348db87330a8a329c2b38c6a8a8b1514300cd970a0115160578545131e31a409880e319391516228832707c6133c2b383111452303413a85448bf302bc8d6894d1322262c2ef8987064e17be228829986220a62177c5ed0b7a029413e85b70b761ccc5c38cad05de32040578567132a46b463842ef8d360bba2f2c0ad0e6608d409688c4846b15d411a45e38bda16f4052827d236e1b6c39980710bc602445bb8b79170e2e0409981d7095e113c25f86eb0c96145c5b945e38e6617b42de80a504fa01c40578127116d17862aa8c4e8bbf2dfc057898e8b8b3e9480284351fe9078602481e10395147e28f8521028116d62b18a808b6732c41938c8c8b5b0ac42d4c5611885167608285918b220aa41588c488b23231415288e68417082c0d081a71f35082e7cc81b5214105266b381490415163e0038a30846f27cc11b8a528b170b3445b45878b0e3f3c0d3910c8b0f068478d45858a7248a22abcc670ace32721f4c5670ab6319c9ad8ca08113503c79180888617158c0b7c56102de14041e78455082214c416c8007195105be2b0858507d2176c2ab84d9085214041e78455043a15bc786833702de001c18543e98b0212bc2c386e90e6e165430e858b0ac2390c2808e05079e11541f4458b8ac2329c5e889368b0f160436b85612762390a2c2c16d0aad16062b085550a0115f614f8007192515b622a82b88aaf163415c83cf08aa14c416c8561000e31a22aac4550c85006600c80b500a9154600481d502fa145489f4541853e01d229fc2a10639139e2278188898b0c3420d44a38122002418e40ed81da000c29c831d000e0a8444140ed897209c420d8007024247bc7458539063a03b41078445054209244608065064e06b44d9833b042217ec066c4c50199117e29c82470d41106e01c8141083623540148091067e022e29c808a883715041728009047a07521c9c0070d890e2e230845f01050df61ce80ab015a252a1abc0b301460ada194c3eb0966190418b431d8652075418e887f10ee2a1443b8ad315fe21cc1ab884703aa21dc2f991a910ea001c43282db10ce05dc13c41d5865207541abc87709462bf45694329865221da0eac02910fe21a443b81d510de211c2b3855b10da15a443d88610be61c6c8d48aff10ce21d4095887283ab001c43b827910ca00a4434800110ee12d48f7887110f221fc16a81d510ea12bc22a85e2867300a404842798ac204120eac32903aa0c9c13c41d587ae1754921857700021134437831127ce12cc57f8872820b075450f800714720a8c43e81051d2e16dc35c84e684c30a1c27f4105a40e2a9454b81051572075450f826112c202bc41686bf0dd2050422d8f571595098654b8261154a0f8c0a0810503aa287c55c8acb0ba2038c3068a870e7a4d6c8d78605158e293412d853f0aa1098690381df90fa001c1c58a3883ab001c51c802914c60ce40ea8a4d04c22b0420d839283ab077c05280c5152e05040828ab908b600a453180c712c2001c51c8ac10622103c27381d50d7a1b1c942863505fa486c55741df820a2ae40148a630282001c51c828104fa17242de8e97152e116c2738ac106220e4c0ea81710f160d5c55781df06fa3bfa063c4e709462bf40634339854e21f2082c105149a0ce47958a1e8a97001c959431d800e4d9217cc0ab0639063617c818c81c70c3407140b9894202e22a0c0071fcd08f6003823c8a5f001c82d44ed800e4b02238c007258910360048a56820b407c557840d12c204140038a3915963a2c2388aa48673001c19c9062881b04bc43e833914c60a9c20640c7818e2b0219cc339026621f2087c0a9021d0ce619c840d800e28e219cc2a306710e2e15382a314c60ce60148a1e80030004280856714ce128c57e8ff885bb39e439b84e3186102f61f28e85081900e62c682b8800300040038a2680030b7405e833914de29e416e8a51000200e4348829f089a0d3c50640bd856e481c05e433985ba294419c886b273a289c1c5829f14190e2e19c886b08ea00041a7433985ba03a405e42dd8052283416e833908ea0cfa19cc029141a0b7419c82b708da0cfa19cca6f12a200a4506833914d202bc16e844d0072482a19cc2dd00522834239833e85bb09e416e91b714e6))) (q (q (ReplayFast.packedGroup 6 0x14e403240cd840217b42db91b7014e03341778b2f0ad2375a177c5670ad62d7a066c5fb05de159c7338249019a1402177cde1049203346bd4201a36e158c2b080a71bad07ce65982a11589029e0a785ec80c746dc0148c0b005246dc3938029236e018c5ef84b70bd9018e8db86db00c600a45f64063805200448db8c1700c6208c0eb40638e6646dc0088c171702018c0998b810802024406980db08a641b2031c3e3002204c40eb84af105a1af4364812d23c20242008c0110bda16f4052827d236e018c0538c15035f158460540a7802217b42de80a504fa46dc0318c0b0ad23c8c56f4063840200448db81f300c604b42314063814e080400891b700c636e40d785631c1d06be1008063236e004417785f10a72144a031c441014e07cc1008063002246dc057812d135e06bc07189b4888304cc0f940a7840200442f691b70882029c0a781ae814f46dc00882010882029c231c9e7015e38420d7c46313a9029e10080a503e61104031801105de17b42e685b9236e17c439984af0a5a14fc057844f13ca06bc2b7857313c612c405391a322964cc229fc5f1236e0bbc0088201088214b470785611c0914b629c8513015e0a844af451385422a4a220c5ed0b6e46b20f9c201002217b42de80a504fa16dc8db81f3235a080400891b7088236e405689008883080400885ed0b7a029413e91b703e604c403182ef054624344a0892f01c623d2100c01105de17b42de80a504fa16ec8db85f10846080429c84412442013c04882a110f108062f685bb014a108c64b869b002216e48db82011bbd018e00885ed0b7a029413e85bb236e1b6c5f680631bde4cf434d89c91b8a02a448d84410ac638d2031c5ed0b7a029413e86db236e00445f680af015a2724096891a80230bbc2f685bd014a09f42f886db0022018c28985390a5a2a2c1508bd68a5b17c4289853900c60bbc2f685bd014a09f436d844103fd144e36d806300220bbc2f685bd014a09f42f885bb236e062499e869b0a76136c28981cf005e470c10c4513814a040c15181fc831337c42b08dec80c70044052806327ba062415c85ed0b7a09f42dd91b70db60c9c1ce8513192e108c0eb894326a211548c3439d97c615845ee41898be2018c9ee801105de029428e85ed0b7609640c4839d0d36020c15c83bb8776385c7058559099e3854372878b1bf50eee2aa80bf1c2638243c584cf0dca37e21cec18900c64f74008839d014a018c9ee86db236e17b42dd82ef002217c40c483bb08464d4408181c9039e14b419382b88a5b09dc871828b213d0eee1ec839d192e108c9a882b9064e0a8c0198ef523050e7604182b9051e155470585671b790a3e6dd85671c1106262f6814f05de0a8c03193dd02660ed2031c01105de17b42de80a504fa16ec2f8828f0216018c0c483bb073a284412c81330002135e041851d017e2a5454884cf0ace1b9453d878b15190eee2f685bd014a09f4177801100c6062415082a9012204cc04184d717ba15a456a8103248241441dd44d797c60f562aa82b880c717b42de80a504fa16ec34d83d500c60b9c2968a8887ab1ccc8db85ed0b7602940c985130db6325c17785bd04fa05f415082a903ae250c0489139088215b2031c5ed0b76108c34d851307aa1104031804f06390f5608285b50aaa0002147c28f00220bbc2f685bd014a09f42dd83d50d36135c4a58953054614b62b1831d0882041226bc0a50bda16ec34d82ef0b7a09f415082a912e60244220856313010f564ba82a112a90a3e00882ef0bda16f4052827d0b764cf4096828f09ae2842147c2a3054221ba0c4ca9905422f92008c189015a02bc00882ef0be20a3c29c82a110fe04b44b1428f831202b405780110bda16f4052827d051e04b41ea428f880227a42b081ea8313004417785ed0b7a029413e86db17e60a3c0eb818914420ebe1f18bc3182214d48e79282851f00442f685bd014a09f420081310266151a0c4d3dd183a01162b08c1080230bbc2f685bd014a09f4022801103120a3c09984d6851f04c42f685bd014a09f44a580ab051d06260088045026217b42de80a504fa4f740c48235930215844bd4011846a0f8c022813108020bbc2f685bd014a09f42f8851d0b9a46dc36d8259015e02b4150828f27ba04cc42b8011075e133c171428f82660c7211ac04502620bbc36d852d015e08d436d93dd051d14b602281310bda16f4052827d0db625dc0c4c0ab02660242022c40105de17b42de80a504fa17c428e85b90b7646dc36d8733008a06240eb852d142605f479e853f06a611fc89c8f0f170514fe5f592cb0ab6159c23f878b178d14b636d93dd09b72fc4269c56117d5062602286db015e02b40c493dd03fa04b4147c9c70ac2272a0c4c0ad015e011417786db031208d6150895683130bbc096853e808b011411a80af05de02b414784d303120a840004189808a08d405782ef015a0a3c17284e9025a0622269d3dd025a05044eb831913bd0a3e200841b0a7e4f7449982bd04d508d61f182ef0bda16f4052827d03ae113c257823501224bb48f04235895e113c1f182ef0bda02942e691b70be21ccc05380b1a5da10e2053c10326260a3c41a81c9032501162f685bd014a09f4022823503ad011617785ed0b9a02bc05380b1015a011409680390ac21554496404584b20b9402281898542) (ReplayFast.packedGroup 6 0x4c4069908501d60af41518caa810b00340168141003209c400885ed0b7646dc36d8733010a03545d580cf01d7421415e83112631035600885ed0b764244067c73501a502160a0827101ca45dc84882bd01aa0a8c19d85b3230d01be64688c508a631fa016c01904e217b42dd91b70be21b6c3998539005a0214067806f0732108c35880cd1d5e194409c833b032606b40c785a1039a164a037c0cf00de02140ae802d0be214e400c8271002217b42db85bb02621bc4005820101a605cc8388f8506ba0cfa067c06f010a057401685f10a7200641388063002217b42db85bb0db61ccc06781310de2002c069817320e5033e19f82a1055e083c46388bd0ace13a445a8677116d0216037802d0be214e4399831d05460382037c02d0be214e4399806f029e28ca037c02d0e660a8415788be805b17c401685010bda16ec00c81330a72018c36d87331e4601bc5198ac3153e27f455982590ad62a0c33b84e909ad01be13885f10a7205cc399806f05420d12037c02d02661b6c39982a10a02321c65680cf193900b62f685bb026617c429c812d04e2018c00885bd0db61ccc0428f2302e600b4037856902ba0a845738aed15f6033e2578455220901be2b482a115e100b629c8f2301c2199429c800104b2033c29e856901d627dc4ab802d04920b6403740eb8a7200042678f230ace1b944f9878b13f1033e2678aa71576159c3728a890f162ac2042c5f10a72033c0df80cf0e6617c403185390266021436d83e70a7214742b48f2313ee02fc50040e18a723c8c17f40cf8e6617b42f880630a7204cc04285b70db60a84067855b196d033e925855b19160c64061cc7d0ace1ae463640858002156c1508c5a803317b42db80c3010a17c429c92210032040c096827105dd02162f880c3010a140436d91b726a21ccc29c80631e4609c406781ff190d033e1388327019e0a8c1508876819f05cc1a288bf08b243f2061c085001a1ccc6558085001a018c8db86db26a214047188327054624ec06181331756461a061c6db1c6211540998e58810b00343998085018607c4387800d010a1ccc06186db191a32e41848063002217b42de81050dde057437a86fd234e18e41c88c330e3a32d42bc860519460abc09988c481873c8c17587330db617c40428539244246dc9a8827102e60d142d082971e21021613885f105460a84042853924420c8418e408584b2018c2678309002217c428e808508ca13ba042c00d054204140a082a304b2018c26785ed0b7246dc36d815f0e1e2d2c5b7889102662d6c25784550cf608645b08b4b03f20fac5a9402d93ee290c38e8aa2801b1584075818b0db60afc36d82710312062c070800d01d6163404285ed0b7612bc25982a3125a248c265802d09110036061819909360032061c0c3019e50b2070c0e101d6062c36d82bf85462462070c063010a45f439c864d0c9603ac2ba858d0be214742f685cd05720384193843f057d03ae2b086db236e06249a8818b00c600443998501117e321c22c832701d642220c5c18b010a018c36d8733026615842808c870aaa32720c5c063031200442f885ed0b6e16ec8db86db26a211041b985610a02158c09991cb03160c6c2fd83a1092a066483d8599211d062e210869b08c60c9c6e1414f85460c72042c18b010a053c98f86db236e16340c5818926a202140a782b900c60f3c25882a3123d12c6193845507be4602231c41d2442072425b414f829e1b6c01c846308aa504a231c08508c5011e1438046829f053c220c18904e20c8609685ed0b6e006408182ef8da2429a00cc01927a5053e0c58189002217c491091cb039241dc145906c810b053c36d91b703124d440c58133010a43040fec28922bd02161518084829f04cc2f685bb04e204c436d91df0932053c20f418b8e6642e20c4c733031242e42c682b903161ccc2f6818900c615542b08c9d0ac6053c634418b83121b6c39982948313163403180110bda16ec36d81fd05de15d415c818b079e1554066818908b6070c2b08e1b1e9e24143c58e2e85df07f403191b70db6504c2c682b9079e115419382ef067a4602177c4b907bd062e8db86db05de062a101c321158507f62c6827100c600442f685cd0b761b6c15c82a3088212c40fe80cd0106105c193820308a247d20fec5f1236e17b403182a10546110400885bb0db604c4378813303f910fe14585af087d07f6151858d057209c4069831d067a072425b832703f912de83a828b20d112c622080110bda16ec8db86db019a118c098813301a60cf48ef80852111118e2b08e5a8883163415c8063236e1b6c177818b0aea0cf415c84b70962118c22090c0896f0c9c04281331c5512c615c84411f41118e1ae8351216e110614480a287bb1c546ba835d06a24482177c2b90be21b6c0ce809d04f30f7c05383dc83170cf40c5918b22f60d1c804418b831645bc1a88ff083170d0c1ae8ffa819b472c2114063a36e018c9ee80cd031615843878b5e83171c3c5b440f988aa062a066c56905dd018e03191b70e6603342b48ca705422af2066d1b7019a27fc55e8f2304f103360668063002217b42de85b7236e1b6c39984411912329c64f8af502ba03e4617871d195d03e61c886730c5a20b463d8f230d7203e2220c2a100c50bbe2b28e66801717ec12484c70016169a100c1330be2)) (q (ReplayFast.packedGroup 6 0xb445e6408d80220a8c07481210a721a02037c011054603a409085391831018e074812100220a8c29b8c0b0a720e02008c01101d201d400380630a7214dc11f406381d200640088007146a47bc1b781de8023048c07480d5055a01d40038063002214e417680e900ea004429c8063000e1c3c182401180c6133c07480d5055a00440c4808d0032001c32c8a31096a28b42b386e5029d018e074801100ea00640038a330a721a3c2f980630d7231a2008c08d002213c406a8019000e048c0708e8b00de288c5158a2d010a3a4c1f186bd274a133c519406f9d1602a40748075000e14e4037826d191a060c63f8cab062203ae267823080df03a415680eb00de3a2c0038561185a321c63c85d51d260f8c35e93a5284e33d2070c12301d2004408580d3011a035403a8007024a14e4a0880a901c22bfc0a380710dd215843238c2d2436324a0a3cc3318fe1adc64c40e1828e0f6418d908300c61372046c0e901aa0ab407081891d16004403a851d0032001c09180eb00de113404682e7145a28ac74986c30d7a184436491bd26ee28dca128a2e811b03a415681891d1601d40038539011a32ac6568c870652407c649408d81d201d428e8007099e158465c8c8d18fe173c74983e3011903ae03a800701d5062603a800708de003407540e181aa0ab40748075000e0384075c4710a7203aa070c0e900ea00640038123031612d40c48a3105ce28b42aa81df01c228ca0c4c5f70d7206220c5c0e900ea0354037844d0022001c09285390312062c0c7c9a31959062ea0885cf031615d42b081ab15fe324a0c5cc7f05f22bfc64c4125802200640038a3105ce28ac17c8a2f15fe1292091c0e900ea082429c82b88023006400881230002035400881250246001c00c80e5129a46bc51480e900de28c40c592a508ed062e1e4801901ca001c17380d501d201bc22684b5145602b40e19039145d048e0748075000e14e40c491af0245062607480750a72001c27e412581d201d409285390022001c99f8122824b00442fb8019000e1b344a6401181aa0064003812500220394098894c8023001c0088cad01d201d429c85610307001c65c401181d201d429c82b91d160ab40038183099e1584624801104da32342378c7f015a0c441184183800e310c098898e811331040448c9c824b03a403a81250a720354156800701d601d429c870f000e060c2b0940c83072be42b48caa82b30b8465641258032001c0728159146615a4791812482b3035407480e500de113400c82e70b9e001c51881df0aea158c0d5814f94522bfc5174123931e15844c940eb8b52312206ac019000e281c07480750a72500c178401981d2065c032801881434d6c42a4019855e065c00c82a9000e14245ba935b245e11fa00cc2a90412035407482a900ea0abc072800d000e01440ac81d70142119c00c80eb07be2e141e78f9081d703a400382a901ca003406a82af00ea01440ac80a108ce0064299819302463e1c12481a11f11028602880e9055201d415780e5000e2de40a780eb0a6609240c98b81067a082c19380a082b325b428e844d01d211a42378b7916ee006474983b70d86182ca18836a824701441548007055e25b406a80e901ca00340ac846908de13245bc8b7700323a4c7c383b70d8e066c7c786351f0a0dc492c812303a60ea20acc05101aa001c15480e901ca00340a7846700323e1c0cd81731f09053e02880e9055201d4157800716f203ac2998b81068a05cc193833d1f6503ae15781d70552001c1ef8e7d1709035607280d50019039600380e90665035607480d3083204e49c185fa819b1c343ae40bd89c2060a053c2a1109502162ea85d9146901c623084c080c7158c2b38caa803350040388989015a25b2006c0190052003436d806317d63c8c39540638be200640148539001a018c50c8f232811018e2f88019005214e400685ed0b6e1ccc05e809100c6075c005820102e60aa45b981590525018e2f880190a7246dc3998193010a12bc00c8029001a02f404880630e66029c1548f23281502f604285f1003200a429c800d00c646dc399813303ae12bc7918193014e3c4c22a913902fa502a053cb7f0a0205f422a9138810b0064014800d182215a47918ae4803300a40068733003202145bf40198db6006400684d30021006605382b90022018c00680190122155409984de814f003460880858ac2004200cc0110ac2003403191b70db62fac28080db064e116419e90c0802300a40068c0f10aa00340088029181d00460148019001a004460e808503ae1a149fa882317c5021600680a70d0900b60148c1c8033003436d802917e1003636d802d001a17b40088063010a006406681411be238c418884cf04b2173405e80cf9c42159c57f8dc6819b003401685f10282006412c808500de018c28e85ed0b760334099808307760a3a066c063001a00b40a0801904b201bc06681331cde13a472c40cd899e0aca00cc085005a006400691b70db61ccc6468c7f028232ac2d9845106220cf48b44085805a006400685ed0b7646dc36d81410de21ac40728677019a0f6419e818680df00b400c800d04e217b42dd91b70db6050403786f1084619dc3588eaf019a0f6407281390676061a037c00d005a050436d8733010a01bc15181bc810b00340168141003209c40088733010a) (q (ReplayFast.packedGroup 6 0x40f402c903b0bfa035441984a7105101660348067096a233c81d80590395042e8d7810a824301e42d5410b80f21c8c085838703da16aa085c079177d036e14f874681ab1f6440e82d30f91025e2b387f680f7159c3e24079809601ec034806d0dc61c8c06a80db012e1fec3fc87d50fee120425586310e7a156c76e87ff00f21ec204bc55d0ace20dc41587df0e3a099c04b40d580f6035406dc8050ace20ea06ac72300961b8c03d80ad01521af406a87f70ace208206ac06900da120425586df0c6218ec39e80d50f821f5c79c861d07ca1e6c77b87ae81ab01a403684810dbe18ec0358c1f0f8a1f1c9ab87c2815b01a4036806b0fba207c21980832336307a055c06900da01ac3f288450fa2209c3578c1e815301a4035928501521f6c4148c1f0f9502a694291e700d201b4035848109060b1c3e9409780d21edc40593291041020602585fa80e3012c366402d80220242010c02102620084006802908ea1134016804b00e202443ae85fb0156124439687a480e3012c006846908ea11348d48071203e02043a091e90ea502060348067015a1cb41d6876d0d8e18d4392407180d2019c3b3874d0fea0fec392402d8042003423a846f005200443a74021805a01c4014800d089a01a40108081012e02a4008874f08ce1d4420d83eb094e4a8c36c86df0c9618ec90c8f39072e1d247988cd10e860a843a340a9801a1134034806d01221e8423387a30f3a0fac25392a30db2192c18b839723de0e3c3d44097801a113439680a9012202ac3ae80d50f3e4d6c04b40d5801a113403680691ece0c343ce40a980da01a438186df0c761b64360800d089a3d9c396869d015e3ce43a48741235e0352040c02100221d4a010c0810f4a003423988090fd2481c409806700d620a407184af0c1a1fdc343873d1e7218143e5856f19a246bc17580fd0f661db44be80af004241e2040c00d08e6481c074844d00d201b403380810dbe18d431d80e51e72036c08588071ece1c9405491af0ed5042e903800d08e6020436b86e9089a042c66488108217129c1f59207001a11cc04086df0c763ce406d86350db2192c360844d00d2019c392810b072e48640968764821747bc15c92831d021dc48d787fa81cb020436c86c10f461e743d083eb25061e9a06dc0810db21b043e387c307ca4a0c3e6408180d201b438191a1100d01c6016881f010220541f5806900da00a424181d70dbe18ec79c807108650206006844d0052119c903808103ad01c6419800d089a334401487b503ae01c440a8467240e02060418755015a1cb2038c00d089a01a403684b3090a4be436c87550d8211cc3f580831ea620aa016c06900ce0034016802900e202040eb8755240e11cc40a87eb01063a7c39184950ede1fe439291f11d010206038802d0052020474f8723092a036c3a087770ece481c3b580e30ec9036e24b84930ed1020674f8f15092a020406d87f30ace202a06dc00d089a01a403380af0e4a1924360840f105a02a6054920701ab13143a640a9872a1fd2040c7ab0f421e7c04892070f46038c3ce407180520042016c029010200b42b18aff0f8900b6040806900ce0354391802d03ae02a43ae920701221e7405580710f9e044a016c06900ce3ce4343862b0e4a158c01640d58102001c06a856301b603862498afc81b72bfc3f940d5801a035406d80e10ab2203a070cf390c761cfc23380e11086156c41d40e18ab21eec310881881b700343d08467015103562ac882e81531eac3d1872306161d72040c0a90102211441887d101aa001c3de40d580d201ac12e82d9059218ec39f929b103600a490387a905461d62040c0290e463c8c06a8ec501b647bc040839703b6042c07280e08217064c125937881cb0e5c03480670216039481b410b80d2019c82340e580ce13d427b90610a9a2162070c06d00ce1a5482540dba4d21e2a06acf230e46003429c85e701aa12541bf83150b361c2a06ac1730e4617d40348067010216ac8d593db07de0c6c81e90370d6a40d2054c0a915fe3c8c59840a99082157457f8802812f482423f4063800e1d7a016caff0ecd00663ed901f0fb9004600880e9005a022c00c401180320044151802d0a72025c79b85dd0b9a47bc03182a717522e845d780db095e2e6c193843d0d9e18bc308873d174e180c29084cf04c102869fa847e805b004415182a700de0ae403180110546006479880a1182a00b40548bf1095e036c2eb800d089a0c9c21e864b0dd61652054c0110546006479880a1182a00b40318c0f099e175c006844d096a0ae45f1856706222f4c57f8be317fa17fc1bc83e50d7a0a142a140a180220a8c006844d00323cc40318561181630440508beb0572115c2558bf71c3e1aea050c3d500c5006600c80a900220a8c50c85670142283a054c011054600644a580a91432004415180190c0e006400882a300c6127c24a8a11142a0be451040a980220a8c00c8a1900220a8c046cafd10a9018e00882a3003203a4031808d143647bc0ef85611431023600882a303ae3a2c00c806314260394006846f14220f8c000844d0bb2036c193843b0d961afc74981311295018e074812100220a8c153853900c601be5d68561174d018e037806300220a8c80d81d680c7004415181d7001a11bc074812100c614e415c851d1d1602346078beb17ba) (ReplayFast.packedGroup 6 0x18c23a8473015a37a418880b506464b9a05ac007257212bc1528c82815b402c89f804d02b502ae0038d51054a3252054c007145d025e0038b7a811f15a44fc40818ace29fa03dc011120d01e6003930080ef001c577407188de0032036c00725f901ae15188fa80c7019c6cf405d864e17540318ab100ba0a646fd406780c62ac40038c9b00ce0a845ff406780c62ac4014806680c7392403185611ca5018e031800917fe01740dc92490a7249748f78dfb1936388c726831104b23c82031c009002224aa02ec05d156211340068d55223a018a033c2a51aa901760048bff089a003402e8d5480c70a9464d405d800e4b6202cc2a500dd008626c805c8033008400c80d50032016403180070f11018e02c801900c61e1c00482a50ef1018e00c8059000e0a7c3c440598aca01ac03380630012016403681d70f52033429c93dd0c8e481c22687ab247e1e8a036c0070ad20a7c3db406b80c600242b2806b01221d6492480da80cf018c033806b0aca0a7c03687bd082a1d1a036d249273a1d62035c06300d30024008406780c60024016800908ea4f742b287a880c7018c2b4877e80c7001c15285690f6d012e25391a107d617541938455255d006600c805900d201b4033804b10521ddc031881107ca1b52031c04b00b21ddc00c882900d201b403384b5103a0fac36a404b80c60064010806900da01c402587dd103e01ac04180770c8a479c24288150bba001c3da82a71d2e1d5203bc70d00e101ae40f802100d201b403384010e0602b436f86350e4a044c73181d68097006403588210032012c8d4809680d701e4038806900da019c035807b00ee159c57e849910161c0c1f286df06ca18d43e687250226398c3d34077804201da03dc04b004201ec8d487d480f701a4033806b01021b7c31a863b0226307c052804b00d2019c8d4807b0f8a1c94900879e810301a4036870300f7012c57e91a909321fca03cc07100d2019c03c87110c6a044203cc06d00d601e42ac8549015620e203cc04b106e159c8d487fe80e3016406c80790c62001c0384079803201643b6806900da1c0c2428769096a1daa038c0590ebe018c3b780210ec6006402586870e7a02048d981ed0ade46a41bd40638032016401080710ec61ddc3b6810b00c501c6010807100f21f9c07287aa80f30064038806900da01e4386864523ce12043d2829f000e1eca03cc019004201a403680670f361f6c24086df0c6a18ec392810f02263ce43eb874b014a1f04239807b0fc601e405a93df028a02f203dc04b0042157435c87d480e301c4010801900d201b4386864523ce02a42408821110e156c4124071803201a4036806710521b541f083e507d6204440e85dd08ce111a00cc071011e01c400c87ab00121e1401082a50fcd0066010806900ce041c03d8019054604843a58f150fae1c9405786490d8220b490387d882430a7c03d401980f611e4010829f0031041e03880590eed039614f808e80f7023c038c07100422bfc03cc7d500ef159c3ef407180f201a4035807b0e1a19148d39285183e01c403b85670f9a1c742e382670e3e15bc8d985670f6d01de3e28e9f27421c7c03b856f090e46cc94487b080f701e402c807b11a6041a03dc05900f61d74004875b000e0a943af407b80b201ec3b080810c761cfc179876b055a481c3a0407b8096008403d92350fb901ee03c804b00f6234c91a87f90ace20aa03dc0e515fe01ec3e640e580d201ac60f80e5009648d42b0882a81cb1a1c315805900960084034806701ca048480f876f02f600243be8113014a485c15287b4824348d441840e581ca20c41568759273a0a7c3de40e580b2039457f81078ee2159c3b340e580d2019c1568725055603943aa808303721df2072c1fb15fe03b423a93dd04ca1dea06cc7750ab61dc2040c059004201a40358761183e1d8a03cc07100f21ffc2b3883680f315742ad87fa80e312540404059804201c400381070e46036409080e50db6001c08380d900f2016409181250f1215ac8d787b0824b042c14f87aa82170b54085412380d201b441987b51fae2052072c0790bee1b8c07241218f660a7c3d2410b80d201b42408b6726f503962268007020e1c8c06c807900b2042c090846d235e048c07287950ad61fda072c06900da0394092856b0f264a1c3c74125853e1ec2091c06900da207c04187eb250e1fe2090c745235e15ac3a6410b8022041e795807881b3016406ac78d0ad21f7a03cc00700f201a403680d501b21f4c3d682d521ad036603c80d500d201b406c87bf059e435a06cc07901aa01a403682d321ad0356034806d0f821f9c3ee87af252e1a1c31d86310e7e120431087db16aa1f62055d1ef072d01e602c80d503ea016406a825700b201a4033806b020e411486e810b00f2436c092825121aa165c42280ab0fca1f4424b80d9058a174440d410781aa01648d58121009601a403383df23de041c1cb860f206e412427c903e8243012c03480670242041c821410b80b2042a090c0d50a9e01640858121024604962d385a30a720932091c845015612bc24b80d9103504861e685650f221e6476f84ab0f29042e3cb8569105503562d5804b020d01e61cd83da80b301e45df80590241023e00387be80b3042c391808f231e4d6c391938123a63ab4085872300f201a403390452092))))) (q (q (q (ReplayFast.packedGroup 6 0x1c06282b1117e2bfc42f40c5800e0312061c0e5014e03340cb800700ce030c2ce80d523de12ac06884b501ea041c15880c91181041e0cb8007188a22c4193805100ca0cf47fb40d180ce039406180d50956065c00380e101a24d5c0838c43116230e42ad82f9188e4d6c4c2410787ca001c158810b117d03d600380f5056230f2061c06701f203340038d8b020e328c04191ef000e327c2e78c9d240e32144bf80ab0185041e07c8d8b00ce033400384ab020e31fc22d83e51956042e9079282820f019c07c91ef0956362c0039207020e321c639845b06220f949078406820f001c22a83eb0192329c63d8157250503e607280a7019a001c008847b01222e148f78b81240e03e45bc80c900cd03e60038b7f0ace2bfc5ba40e5814e03340038029001a00440eb8091170a11b423991ef16f22ddc5c0831916fd0386003858a81a30e2c07240cd819a00a405380e0819b029c06680070b5a001c06840e588b622da06ac007117a0ac462040cda40e03342ed8e970b1a001c06a8361000e038485c80070ac2310c6438c790a32208c7318c2c81c3001ca0140d5805202f2066c197000e064c06a802903ae2e1c0668b7881ab16340cb853b01aa342433390f081ab16340cb8252819b15545c040a7819a0a84138800701aa029c02580e5195a317c07082e081cb09c406680a700960a8400380e50a02159c57f8c4c81cb002c06680a7015a481c06a91ef0542001c0728c8718f213a465340e58016033405380ad04e2012c90380d523de0a8400380e101ca15a457a40e5800e15a457684e915d5038605691ef001a065c0038249088a2bfc080831b06ea161a053c0d523de033415082af04e2065c00388b3117e029c45b83110ad2220c124844500ca161c34981ac814f001c15782a100ea22fc00588c70a3a47bc46084b5117202fc2b388c3116a17cc8ea91ad115e0384053811d00cd035615082af000e04fc1508007031e002c13880cd009602b490382b90542001c06a8cab190e31e41e780e325ca2bfc26e40d5819a002c138804b015a481c15c82a1000e15846468c7f01c62bfc63740cd85420aac0038c4305da001c15082ab001612e40cb84711896033461b8c43228e47bc6229207187a115419384e90ace0e4c61c84730771033600382a105560316621856715fe30e2005c00b04e2065c23e812908e1030e228857a80170a841578271000e002c02588bd001a0a84157800708ea22fc2b088c50ad203b2005c2a1055e001c06188bd05420abc00385f504e2031457f800b116a158c46240c5800e0a8415785f5110615ac8d488b48187003423a82a1000e2bfc2ab40ad88e60032025c04b0019013688282772121012e0338007089a013428e920708e611d402580ad193a075c0418c55190a05741888f5307d21b0c4c68609018502b628e8007015a0ae4a0b84a7017a031463c8cab079e4b842b284bd18d22bcc37486bf0486177c8fb40c58a0605742b083110ab63d4c2b38cb50d8631bc9ad86091326030e27785b10cc102f6a018b84815b001c8f780ad094e02f45bb8b8116e63b045bf40bd800e02f428085691e462b9a05ec00723de02b40cb80bd18f631e426786e504b630942b4855b0bee2bac0bb80c2817b001c8f780ad017a329c2748cac817b3d4c35f86e9279102b615b8c8719122de4639815d0622133c1f28e8709dd012e23a8473009a481c28e844d00ce065c15080ad23de012c15b8beb17da2f5c188855b099e175c1f28e8908fe09745c881770e55012e8f782a103ae065c253804b178614045de817d0ace0d4c5d8847f26b625c478982db02ee2e2a025c5d9094e0fac15080bd018a302c0be8327009648641b686cf0c2212ec27f856f099a13441de847e818b1764150928306221af49f391a70d920c9c21c82892536305a05ecbdd17be14d49a19218815b0a84239839d240e0a8423a81d70572136c2ec8067094e0fac22680ad181e4a0c35e91a70d9210e414492c6815b176425383eb079e158425e86eb0c9610e414480f9182101360338007240e11d48f680ad032e001c0c9804c815b250c15092ab015712ac2598c84809b01340d4819b015a441a026d13f036606ec0db90e91f9201348894067817a0a840338bf7005202aa033c0bd05520a840558339017a0a840558029176e0034903806708e611d45f38bd903ae15841888bfd04d64c5205ec007058202ac05ac007001a47bc64a80631926314c01480111176481c23a84731906324418c8c748157001c06a80cd017a324c0558c9108ea4d0405a8c528157001c05e8c3f01ca47bc05582ab16f6018c06a80cd020e16f42ee8c8304fa0294062882318e9041e0038c9300c63a5c63a8c53240e0c441358c8281cb02f406dc007058102f615280e5054a345c05e82a117464f0406d40bd854a345c15280bd01b603966a980dd8ac2353a06dc0d5019a0a949a08e971a62353403191ef0bda02ac23680d99a9e0c6469f40bd854a353c1528d170bb602ac29184cf01aa03342ee85bd02aa02f405a82a5054234fc5d185350e021bdc277827d0622031469840b58b6e001c2b38c65016a46a464840b5800e176c05585dd19060c9c0318455016a0cf48c340d5800e0ac41548c3e817b176c05585e7017a01d415480cd800e110a05ec5e70bba065c00384f101ba133c0aa852b089a) (ReplayFast.packedGroup 6 0x12204fd2070671019e00582a9014e00a4093809080b301648a48169278d01660b88d9a80933efc0da910a808f006c05380590015006e04f80290035008e16c825d0ba60f8c257929b089e0b7200dc00b0552006c15288e1013e156c4728887013e006c00582a5055223848f788e311d2106c0be8175000e14540f48047096a2364188855b11ca008c2f6846911be1134024911706f20c6c90f818d0f16019a023c8e311b614d438086bf0bf6159c7a988d7093e2362011c00b054a0aa48f7801b11c605f4011809f02ea001c28a81e90836065c2de85dd0bce09f446d800525ea11543ab88de8047002c15482a5003623848f788e30a46027c4748007022a17ac2ee88db095e154200dc09f018a16f402385f1019a47bc06285dd008e0cf404f8d8b01ca001c00d85151a11006e04f800b054a065c00381930036008c13481cb000e065c0c9809f0016008c13480b30afe03540b24047818a027c0cb85bd04f6199c04f80c50b7a001c8f785150bce065c2ee827d000a03242db8d8b00160cf42fd80a306360e8402340a387ba0a1c0514047808e44a2064c0c50bce027c2de85dd1b16002c1528197000e344c07a8d191e7e032207ac0e500160a9406285b70ace46a468840e5813e141c00582a523de357c06285dd1a86027c6c58d350b7a065c003845101ca11d406440e58a4e027c00582a51aca350c0038d57017e12bc3068d610e7a480c4438652818b027c6c591ef00160a942f593410bda1474226846d018a141c69a8d431aca355c6af80e304d6145c05f84af1a560c243258d611d761bac1e291dd2792019a062c5ed08da113404f8d8b268247bc00582a5018a35646b58d451a6e3474257860d0ba60f8c7a9873d0d7a499c90140c58bda11b4226809f1b164d042f5851d00160a9406282b71a9634bc6a080f52572156c6a380e500160a9404f8d2f056e0c440be91ef000e2bfc28a831b222d03d600582a5013e352c18885d702fa0d4c6a380e51d8e0de41e4806715fe349a072c007110e02ca062c00b0bae17b42269341013e362c15280c51a7a344c0418535064e12bc38386110c5e1cec99c843c818b002c0be809f268217ac28e82a50ace035468c8d231a2212bc1a980c51a3e265c2b48b0515fe1c6c03382db1975035629a91cf1ea5027e00582a9014e0244152809f174e2e6c5d791ef240e174c5d48ba102fa133c19385350e021c2435f86170ace2e747a98b9f08e6127c74f833d1712097416c832f052210b48af409f813e147400582a9014e024402591ef001a481c056844d08ea075c79180d501ca03d42b48b1b08162b5207acc1717e60ebc5f240e5814e027c28e800b0552024402591ef240e02b4006844d08ea075c06a8f231e260c4499d40e18382088a06ac5011822302c5ee8beb095e09ac07180bf1d760c241af8bcc813f47bc0cb80070326002c15480a701220a9404f81971e4605cc0b181010019030e29185270a01027e5d38ba9173614ac92e817d17420cf475e401b9a4635ac2258d4a8017027c00580070036362c62780c3057203144c38c5f005230dc8f79207056e2bfc03380d523523154411812b014a480461040d58052001c2db85c303ca17b4066c0ff04f903164dc87b88187002c0038600813f006c00580290479008e8e381490e31006e00580a704e5002e00d80c30972002c00881290121006e00d8f2b0045006e00d819700c9008e061801b018a00a41388e8b01ea008c2fa850f00cd008e014801b000e008c0728591019a065c061846f01c241748d480d5013e0912072c1970052006c061846f01c2113406282711d1603d42e8800723de407c0f28067098646a482e84b3030e0c949f380d5861a1372066c2710052030c745801b01ea065c011846f00ea179c06a850b0a0a033407c80e50b9209ec01e86cd1ce103e610881e7086a0902072c1970036008c00380750bce3aaa066c0750bce001c9be827d0b863aaa011c029000e09c40618e8b003603d40cb85ed0b76176c01186f11e4a4d4400281e1042d008e06185ed0b7a09c40148e8b003603d40cb8007019a038200dc0c31d1600a40cb8007268211d46c585db0036322463d845101f215fc011401b818607dc9a085b71b1611d47458029000e006c192832701f241741ab401b818607dc9a085db0052006c06a80e501f34d042de82ca81cb001c0618e8b187a4d042ed80c5184e0cf47ed81a72231035600385148037030c0fb93410bb6001c28a80c32682176c745833d018611d441f819701aa06d40d3801b221e168417b40d58186362c23a8029032e001c7fa8fc308a206840cd8fd11f66104c0b38fda818b030c0cb8007018a00a414d88c71d164d0423a8d8b191e16f464080cd88a20326002827c818b001c0538b868187001c05380c3170e001c0618ca500520a6c4638d8b1902116c0668cb923de32cc6569207062206c464740c3819a001c07c80c51b16030c651808323de327c2e78c9d240e0c44642897f07a5030e07c80c51b16039406680070186312461d8c4323de0c44903816a818703e40628d8b018603940668197000e032463f8cab08b60344646846d000a480461982d3004503266c5800723de481c0648ca7191231ec068c4550a1903269038d8b000e03241d58c7907fe321a064cd8b15fe159c6308c6309ba09aa062c0c301ca)) (q (ReplayFast.packedGroup 6 0x3c8d6808100ba003c8d6806d0012159c5e4400f80f201742fb85f3001e024c12383c3070d024e2f9800b0ab62ab203cc06d00f2023e00582a7094501e603180790016023a03cc06d001210540dc9207093a00045ec809317cd01b614f857d00da001c0058a2f016a105403c40b5800e02d463a857d00c601b464892070002034464140b5800e002c517857d00da06e403cc56100f101b6138801100d901ee292800080ef14a4000405d816a15a403b85670ac20174005807b01d603646948d5308be2962075c123001601ec5fe8bc908be285206cc00b000e0a7c03c8a2f08be319203bc05d02462b6403b8b0c816b001c02e812317ee3d8c6a7407b82460044000807b024602d404880d917b206e408e40d9824602d4048800716f6018c0eb80d90126481c5f340b5800e02d409180eb002222ea075c29f01b102d606c857d000e018c06c807b00ba002c05a829f240e28bc0008c83037203442a540e3a40e34fa06cc05d00f6048c5d18007187e03640a288dd03720a8452c40d980ba011c071805d00f647bc6a880631a9a481c06c800081c7017409180db8022237205ac29f000e324203dc12300f602d45fe407b81b6017403d829f1a9d01ee03d829f01b501ee02e85611aa501760038123001a017423a802d001a01742348475024604ac071800d00ba11d4226807b028a214c45d892904b21984491815f01d901ee006805d08de11d4091807a81c7003402e847501c60aec151833481c7048c05ac56117ed01760008123028202b490380eb016a2f645f3805d17fa0f3c5fb80df00c501765ec91ef17ee2fe4188826b00b902d60718001028203ac05a8147240e386c72391ef1c8613a403140e38002050407580b5028e481c006844d079e018c70d89cf01c6104410e816f0aca39142b78cf327462d3a0a3c0ad1bed02d60a080ad016a0ad42b48f23167102d6031814101d600042b08311240e002c05a8147138a25642748f3113a102d605a8c98828f15a4006844d274e1af4057806304b2174c5fd84e50a8608c49a78f23168903ae0a080ad240e000409181d7139a32440418e1904b202bc0058aa91e6238f471d831101d601720a0c123002200340a0846700160c741b3835a8283051c0a08062828f048c98b8be6828305042578001001a11340a2800b063a3cc4492845712523c8c49185691111051609180108283048c00889208257004448a412780162962091c1270012048c0928029000e000403180090242002c52c8a2f240e2a6c2ad856701262ab453f901b155104860048120824f362c092c029000e00240058a59145e0a9c0ea412380162a32054c009001602a2090c00b155504760058a148057087c015411586aa0002089c351000104461b18000821f0d64000410b80160412083c34d000103d6188800081cb0a2497740d781ae19fa01cc0390af215c473740459cca08ec7334039845e39aa000c0070072011462c80e51a3a0114005829f000200245de40e58a02011415c8f231641011607280f5008a3c8c35440f58a02041c022855b01ea11fa083c007008a14042ad8c5b053e347a022c045020e348c003800b18be000414f8712808b0ae4022810b0a0217cc07280091e46161412382df249215bc0878111039635bc39b8683022646b422f811512e2075c5b98b8b05b60bf45db4115853e31546108987058605b462941138ace4bda088c5f30221043e072810b048e16140aa85f3021e044674f89c3074a067a087c0e51e46492461b800917360b7c2b785011976072c6b785670e6e344433791ad05460e444cb841b015e043a085c50101ca042c00580011e46044c78e410b808a044428080e52492159c0858113848e16142f985fb074a086a088c04502220b9428085f301ca002416f92491e12075c2b78b7302a22e2c6b787370ace1a0c5d891ad05fa25c416d8bb682231404072800b0002002422f8f7081cb011428081130222039458f92491f4d044e0048f128223002c1c4800100520ae4008841b09e24924189410f8372344a01cc03923de0502085c29f1899041e01c8141000e01140148f3100220c4c20d40f980ce075a07ac009008903962b4850081ab004485d40cd854e011a064c90b054631e2062c58d094e083415c40bf8e0213fa05dc00b00220c72053c00b0639012e22a85308093012c0538d45001201245f640a7814e2d242b48e2c814f3c8c71a85611c59012e0058aa08093001c14f8c88808f34d48b28d35008e020c8f78d37099e001c61d800b14aa00249ee8f37173e11342dd85dd04b234f469784af1a2619ec29080bf0ace0ff469c878b1a49011e023800b0022295420a88d8808f00240058a54808b002c000401980320712010c0190761002e0058049032e001c00dd2250295002e053801b00160aa40488049032e001c23983f28037065c00380490326011c00582a9014e0244025801b0572065c0038049279e011460e8be3001a027c23a8bf1181e075c071855b17a6008423f4045814e0114023800b0552029c048813300360ae4023800b0552029c0cb800700924f3c0eb83cf001a027c8f6844d09b63c3c20893f908fd019e15c92cf13b90126033800b054a029c024801b00dd012606280bb00ce065c00d8eb5009103160cb806700363b9c024c2530091028e2b08d568093002c105828b0512) (ReplayFast.packedGroup 6 0xc401a802b009e003425a806b0292126424f84a702ae00dc1bb833d1abe056c8c34037801a0f6401b9192805712d40a484991b1600345e8849f00fe00ac1ec825500be02d401f919322a2055c09e403f8956184a015c07f096a05246c58bd1093e0ddc19e8173007e00ac1a2829f00162862015d0ff220a044c0b08fb90056440a01fc4ab007d01fe24c8d8b001a11f202fc68d001a095403f805f046d01fe0258565229e055c594404fa586075a01bc0b5009634b201acbd10292126424f84b5001a15a41808b3504c6159c2e58b290956055c3484031893e026a00fc00d0942126409a4017896a1bc47578677003e00c42f891bf002e00bc0e780c080634f741ec401f8de219dc2118eaf0026007c03f800d0be212a410d803102fd007e00f84228063362c09a401f8bda176c25a8eb5002f0cf402a4013a052126400a80130126005c25a801f084600c419b8036803f40a401a841d002a004c0498017003e17b201fc4a70c3500f68c191930226400200fc00d0b7a007c081804f012211c49ee83b4806f005c01f803d006e015410d83d90b420ddc08e41a18ba2055c8114123829e048a0bbc15b286d048e0918176833f05541bc419b86da3da40a7419981ca4a6a0c9c4ab01d906468ec93b700f506360ad843680f7056c03d816a826704cc04e418b8a6e02b20bcc5f70016001c1098178831312d4023418780c6053c1d34183943228cc14f8a5c82fb056c9f3409d801200440be870f00ad01e603c8133013a05f629c8002813b01e4004809d00190436816810d212d01e603c817b88ea0032040c029001602020bbc14901b905d60ab821c815b02b403c4171853e305a0b7c12302921082061c07b018604120b6c4af02ae12fa000c36b000105ae1b4800082cb0d04000416387a200020b0c3490001057e1a3800080a30144000415d868600020adc3270001055e22a800082ab116c000400f8916003a0a8c3a3001d053e1bf800e8297125c00741498926003a0a2c3f5001d03fe2fa800e800b002400240238022008a039c00700e502563528064811f0a7c0474093893e0caa039c011012901660038d5c80970f3c000402ba44201840328031020200ac1c293df07b500ae910800700b247bc039804b0b4211240328061002a04040c8924101fe002c000858d028a0c9c015845508a227d404183d7040a024a015d0fd22d244ac8a6905f044200aa0a2cabd13fe2a4c188845120b103fe02c800b00ca481c06fc9f70ad22a7a025c059000e0f140a280df001617ac2f885bd089a019407f84750002199c13f852f08fa012c0a5821d0ade05220a5c06b154e0b545164149849a16920a2cee700190166791814900b2037e92e806480b3001c0a4814500ca47bc03981930cce0164920821b0b3e0f142fb84c301fe480406f8aff07b5037e239800f001614bc23e936901be13cc02440df8002129c279800b0a5e058406f8a92828b05242f840598292001c1e2800100ca018492e80170be211d402c81448293168422492410435051e00080b30bd2059c77d86528097002c025847c828b002c297847d0426012e025825f00d505061a58000826311cc05d412b9e6e02ea049c0932289049e2558e1c824b0b5429840458a42000201cc0390089048e1f7800e8243271c0578dec823b08a400040ed865a003a075c5bf08fd039e611800e81c7075c1798bc681bb122400740db9e2a003a06ccc1100122b0a068cbdd00122a42063c30d0001016e2288000803f016c00f40b587920002054d19d0001027623a846f026204dc2b089ba813714e410c4097917e0a7c4704093a1ea081c82a408186fa3f2a02ac09d0001010618d804100aa126c0d2406b80d635242b08d4280d701ac46d800b14ae06e40238d4323de012426793dd089a3cdc2e68007187a00245d0825900020c4474483fd0b76159c2ad8d270f16351a035c00b081a0042034c00b063a28c41538a5a80c71254007405f846608e4599405d8016084a011c5410121003e02f8001001e01740348081025e35341e78d530046011c0dc809314b1008e02f800f1a9e018c0038c3f00ba00040348081025e35341e48d29235e330401180e280d3017c0078d4f00d6354c007805f00d2049a049c007001e017c61f8d8b05422e8a034c06300be0004007853900d2105492e81b91a9a34fc06f804680d3003c02f806911b90206092800f00be036a035c05f001e037202fc05f010201ac2b18e4680d70204049800b00d6001c04d8aaa8103024c005806b00be001c000808101362aa41e48096813747bc006831306cd024e014801100ba4b4404940818102000402f838d00d60f64187802900220c6c1fc9207013645ca04bc063001600a400080bb151a481c06f8a9a810301ac02f80810001024e02f8567124502061e483cb1c7d017e02f806b8262017202fc05f00d600a4008805d26b604b44948559124d017e02f85dd240e3cdc03cc029017501ae02f920700d5017e02e805f1d1e003202fc00d08ce017496884a100f24d6c0408f3105f617ec02e85c10e52018c2c1805f0482039c16b40818052017496880ba80f30174968806b8052001c632806b179101b6004800b03a9003e0078121001e01b45fb400f801e02a4007806d012d003e036800f00f200242b08bfc80f31584007805d0016031a007c05d0016))) (q (q (ReplayFast.packedGroup 6 0x481c101851a807f001400b8137240e00044e580af1be100de03c80210002005c1728083015e3d1a01ad1d91eaa03d44ae403393ea15a454840319e62006a015c011125900a60088032804f173c2e88048804304b4010800500220ed49ad868a80430014096808b0175000601480050056009c01884db000a00ac0bd81d70002009c01880671e62005c006844d004200d45e98bc503222f3a01ac005005605ec0eb8021004e3cc400b800d089a158c5f18c150baa056c9f384af1839009e0058001000a283c2b38a1880430004002801701c2089a00dc00501750006000812d005500060008005004247bc6078001003600141e0401b8b1a0084798800100520034226800517d6304400d81d7009600d420880eb04390086010800100520034226800517d6302c6088331004d00860108001000a3c8c607401b82f6006a017c00b142500860008005002e2f740008029000a005c0108309007e2fac6058add18220e0c0ad926b005e075c0bd807901a600da017c00d089a001425793ad0abe192c23f86eb005d00fe0008029001a1134002803f0266075c5f58c0f18160cc4608403f800a002c50e402f897a4f241e2818680430014010802f03ae00ee0bd80ba806f02445f58a191816019419e805102b63e3a017c00100520034226800517d6302c6088383005d00860008029001a113400280210266075c01d803f006e018c6688eff09564c3c35e92df0d92012c0c28177182900fe000802100763a7c01b403b80520034226800517e6307460b804b032100de0008029000a00d65f58c0f12f60c2c5ca40218052001429c814317d6304446581d70ade139a000c00100560084018d24909d50086002808d000a00ac0bd81d7004203d40318029000a002c50984a7001a113477f86bd0d920f9400280070016281c51080e5033d00ae002802c80430084000402783ae05ec04e801b8936006a010c017000a3c8c99d40018ac20014007809102f6075c00b8029001a11345f88be307c603d4203855b0d7a11fc8d3800115fa018c60e8f3303362422000c005012205ec0eb801717c603d4018800d089a00a45f883e3080e1b0c308860b0c1200ac29d8c15032e17540ad84cf27ce05ac00084fb09fe13bc2568163004e08b40104031802e00145f1802917e2003422691ed0bd6307460a85cd005f12bc0be402b800a147428f807723da305200dc005002e034c2fd8065003500a60028011013d009602584028037005c04081e2802f005c006802908e61c3c05d4017801a005c01484730212001c00880bb00ae3cc429c81dc802f0034239801700363acc175401b802e01c4056853907be005c05685390056039c0c5800d004a00a42398071096a006c08d8371033a154c24f8bf48057003425a8017031611cc014802502720cec03880ad0a720f7c00d80da802f02b43878f31001a00a42398071096a0cf4175824b07be036c00d84b501b6337c0088075002e25f200dc01b0055009601286e2805700ac7f6900102ca3fda015c02b021e041c8b5402ba2e6057c8c1402580561284006802908e601c425a85c101fe109432f802480571284006802908e601c425a85fb01fe0424012c2410037004400b401980c617ea007c011000b001c0058009000a003c903831c801f00a401880e9026a0024018802901d201a40128005096a006422e801b014a046403e8145001d0096005800914ca0a9c14d401b83ee00ac05b4019819a0b32002c01b006200240058035063a362c015802f000a00fc01b4005805e00240158029006a002c18e8d8b0076428c002920120ca006413e85c9004a2a2c52180412162049c007806314fa07bc05a90ae808300ac8328009089a1014081922121550096004802b005200d4005831d1b1600ec851802f000a480483281a10033002c18e8a651476293c5538a99051a113c1f190b102023e7401280b1095a006417481810d32089431993af00410016017803b005600240058035063a362c01480fd000a42cc0208087154d01066c58009095e0854545402f807600240058035063a362c0148031153a020c01780fd00b60012017c031005609f483282810b920024859802f001e052c031895b2462043201dc0310012002c015804100760104004800b006a0c746c5802b0062498c14581011f7e03f4140827d0b9225f4017815125020dc488b815f1bc901060048031001600d418e8d8b007e25f42188a8b02aa2a7201fca2d1462113c515403b946200de516880d147500d607480091d4e00ac018802901d203cc05b8135019611da00dc0090035005e00b936b1269005e2598016806300ac74581f7005200c49a085db08ea002c2db8d8b001246a418d820522b23f64089833d22a900c6018800900da00fc036803b006205a4004803508de07dc0bc80f72352045c020800b006d00ee01880090076029c01fcd0d016d00ee00580310012410418e803508de1a240fb8179235200de1028fd901de42aa01ac0091d6a03ca018c34f001200a40fb81791cf500be004802f05ea2a72017c009094e12cc55d402b9e5600a4003800900b9007e29986db0679004e00985f0802f12ac48b4013803e127c6c5802b005e14e42f685bb0026005c18f841d1366459c081402fa37200ac2f685bb002e1074250849f020600bc1b9803a8057362c5e88499001a) (ReplayFast.packedGroup 6 0x1ac02d80470026055c0ad84cb1ab101de000806b00b6011c0398007000a15dc000815703ae356c6ab80571882356403b83b30ba615d412c84cf08560b8a03ac001000a0bdc23e4073800201b40058007000a47bc006806b00e24f742f88a5f1416297451280850a3a133c0ad825900e6016c0238043217e10b41458629017d01ce000806b14be056c8c09351008605348b840718002001c226847308ea011c1f18071188635946ab805180a212bc379407187c603d48ec86c30d7a182c0378045015101be00080071ad635640288c4480db000400780050176024403485390b0a0194011888480d300040078005012201942b0807280cb0004003809680bb10bc8da8c8a807300e407a8052805b00b44c14059800200142974057800a000402c81d68087004c25a9351219900de0ab9180805b00bc608802d005e501a016c001005e00b423993dd0a5d00be01b802f08de490c02180570215010e25a84db000201bc017846f07e21ccc25a8027032e015c1788c15181e056c02284cf00864a3c8d94043808627ba02bc02f006e156480d847e809f056c29d9188808700bc80d8036805f00dc0eb802f00861744257815700ba015c0b693130dd21b9c16986d7234e18142b7804f13de01946078b990ad24e8c5714065804a06ba02bc00102ae12bc5d6804b004a05d425e8411175215bc374847f0df21b5c02b405d837200b2021c001096a01ac02181b90a72008a021c4b509b500fe25a84d2805f12d4017803f03ae00dc2578157008605b434886e90dd61b9c36b864b234e18142b7804f13de015c23583bd1ce6171c2dc81230ba205dc14e8b8080af0db48cf814e809f15bc0eb84af18321be42468122808700040eb8157175a012c185841102ea2e2423f856f27460c0a01fd1ef03ae00dc01f816d0dce469c30280a10af2002c50d403f896a00ba01bc4b5006e00fc021804f178e159c5f5404f83ae013c2b786050e7a18cc0b6404f809e075c013805d08fe015c0ba8579179e159c605405d8002075c0ab84af00ae3b1c25e86e72746469c02e85670c4d01760008b9d01c62e3202bc0b50016283a027c6ed07d9010e01f8037017600049ce84b5093202540f285fa807f00fc2378499008617b42dd841e808700fc20a86e0807f12d4016847327ba03e41ec81d7007e01062578157232500fe5e3856317e100de8f786e0802f005c00380090106008401b8001095e011c0ab8691000a2dda01bc0010106011c14f816d0dce469c302856f001628ac28882df006746c463c402b878e28aa004c021005600240058005142100ae00480070055002600b8007001200cc20a8475107e46fc28e80358002011c288829f17c62f7c5ee815b1de6133c1cf40338002002400380d5008d005e0058033002e010a019c001002e011c14f80d0806338246f68a911e32242a015c001008e0a7c0058a2a804300040028007268d005e00280170033001c2818001008e0a7c67440178002011c00380051f3e003600285dd240e04aa000c001006604cc00b8019001a0d9c0028021002224ea010c01700660034099801906ce00042b4800f0e1e2242000c561000200640198133000a012c0154001804200640198133002e00144dd80010062003423b83670ab200ac006844d0386003c49c80ed0769000600c80070002158498d40318ac2005c00c80070192000200cc017006604cc00c80830062481c02b870f006500c600b8033006a006470485690e1e2d0200cc065006a481c0198133004200342268019006238a401f8e3100fa033a018c01900ca00d40108001001a11341f18031095e12fc37486bf23b23d5407a89de8063001c0198133032e00c4000800d089a00dc72c8ca31cba10244b386bc803300642b080408033481c0198133082e0064019870f009d0066032800d01fa0404903803302660084000844d002e031c07a80411c4a370c09081e300fa0062020c065006604cc01880411caa1c3c02e404180ca00cc006844d06621c3c0204065801a03f40809207002e00cc0998021089a001403280692826019c06380f51cb607ac6ee80c503c60062033d1d900ce1b0a034c0310ac239a2033c60b0ac201ec0258e5a80cb003401a9207000e00c4000844d197239d47378e3900bf09642eb80f5099e1352027d20700020034226804b0cb6013a02ec031001a1134198902680af015c5a185691c15015e00b80570aca2cda02bc0170062003422683310aca2cf2027c0210096013c2b28964809f00c4010800d089a06442b28968808300cc0998307006b001c2758033800a02ec0108001001a113400b920702f6002c0198a9d12ae2a9c54580af006a041402581c30ac603fc00c8a7c806b002c90380331e46037a019c00b002e00c4006844d009e00d45498a99066204147918032806b013c0058021006a1af436486c30c220f8c02780410bb20a0c005803100020034226805103e6056c21d828b158601140d140518d92469c2578198809f0104005801702f600c4000800d089a2ad401b808307c6102435e896715650106005817b0b1e0104005803100420004006844d002e001c5158a3b146a253404284af02b647947aa40358002003422680348083002c9038007145900ee257818c80633cc48f7810b0ac2002c7988005006200ec55940319e62002c8f784b90062)) (q (ReplayFast.packedGroup 6 0x61402580a48053010c25a810700a6007401a85c501f6073c0b780570099008600a9207002a4f74010812907bd0086010800527ba46fc0038019067a014c86081fd000a4f748df85f1000e00840048053002a006419e8197005204bc018801701f6074401e803880a7056c00e403d8b32453201ccc8d05e2264c0ad80af211100a60148c8d1972328c0ad8033895e461a014c04b06c1008600c80070be214748df93dd000a0124014802101ea0f8c01983df0012476435e806f006a0a7c2b08cb0806b075c0258c14806704a400a4031800a040c06b8054805301c401f4019800e00549ee800500a6002400c812902ae00a200cc0e9032e007425a8e8b0052012c0aa8019006100a60eb8029006615840404033853e0d82014cca3053e00ca010c0350041007600e856100d6321c14f8bea803b01ac0548c8c802b1b6c8df93dd000a0cf4029801d00520e640038015032a498c00888b9118223144638331117900a600e8053237e0cf439985ed0b7a132c24d82cb0636027a00ec0530aee001c00e8053237e0cf400980db0052042432f8426805300e401e80570131007602993dd00ba15dc0048005003a02e4014405d80a615dc03f4053a7ba09e200ad42b002900e60298039022205847ed40539fba4574089916280733f7c083915e802b005402a814100c211240e4803902a6028c053403980aa050400481c90a7207440fb85830072014c85a917b22d2449427c8cb1006e0a7c60a40538b0605848a2916f0b2e014c02d8155136e3a2c02e806b01530a7c5f840398b06059408a80392315007600e801504dd027e04f80a7814e457c8b1816522b1029e053915d02ba455a053c11502c2455201ec03d014e3fdc0b09004814f0444083918680af129c259805680cf019c03540a5853e3212051c5ed0bba027a04ac09501ea025a045c04701ea031c04540018002060a050c00107ed027e0008146813b000423e409b8002084a04cc0010165025e0008652812b00040b34093800213b2046c0011ab101ae000806a808f0004023408b800234aa043c001133d020e0008d62810300046ab407f800204d203ec00111c101ee00088e680f30004474407780022ea2039c001175901b60008ba680a300045d740418002238a01fc0011abd00de0008d68806700046ad402f8002312a016c0011ac900960008d6a801b03c471c4009800a01440128033053e00b401082d5001a00bc00481d6801b0144016802500660a7c0058005001a2f8c2b080d0805f2f5c79e8530805b0144019802d00da01040dc829f000a00dc0eb812f005e08d201bc051006600b416a8005053e01b402081b908e6458c25a8157007e2fc2016c06d0082047c2398043096a0144019829f000a00b45f98c17025e056c01b805680670104012806d000e00cc01081b9031d00ce003802500e601043568c7f0b0a00ca039c041000e01b40dc84fd008201b40dc80070d1e048c2bb804100e601b42398007037212d400280ab00ee423c08181cf017a09dc88140778082001c0368473023e010c25a80ab2326460c08980fb200101ce95f806c808300040028051004a00ac020857708f90106000800500a2009401584b500ce01b423980410a5d019e005800704bd0096036920700020144012800b000a0a7c0398a2105aa01b4509805b0a6211f423a93410bb6286c19e806680e70144012829f000a01dc7988073181e3054022807b17e2016c03c407b80da00140288025053e01ec16a8e8b08da075c0aa916280e70144012829f00ee001403d85d305aa156423f80731d16075c0aa8ec703261b82039c051004a0a7c002807300b6134a039c06d000a0144012829f00f60b54798856117d614c40eb847500e501ee0288025053e002c06c800500ee0144012829f280d01de0368051004a0a7c0058005001a14e42f88585082a11340eb80771352036203bc2d50a621cac5f540258016001c0028025140e01dc2c2940b16fd01de0028007017a0096012807b00ed019e0ad9180804b3cc4012806d00ee0144002807d08ea016c003807f196632b407a806680ff016c003856100e20cc464e407d804a01dc039c05b08520144002833d2302056c039402580ee001c03d829500ee01440368007000a3a2c95890b90b1a001c2ac8561193a01c46548155004a064c27e407b8016001c1b740778016001c03b807b020a0034516407b800e01dc03d800d0b0a321c2b48aec80f7001c0368077240e323203bc05b07c601b4005800700ee20fc03d807d1972328c2e88823095e09d425e86e90d7e18a48ec84e3195501f6036883f000e161404c805b000e168c2b7821d02b101ee000806d107e002c00281050a5e11f491c821c80ef016c28e807b020a47bc5198077146901ee28e805b0a7214dc6588077195501e66078c1517e201de07a815b23b24edc0b5402b8016001c01540738ac201c60038ca7053e302a028c00100a201b4039846d00e201aa028c00100da01cc239804708da11d422680050bb6014490e847c80a300040358007001601dc2ed83e3000a014490e852e80ef00042ed921d144901ce8db807900ee01cc03d8589232d01ee8b185fd232501e600080731ae215846b24077800201b400280770bb646fc9a0847d02ae05540c4806a80ef00040398077096a3a2c02381550146356a03bc0770002) (q (ReplayFast.packedGroup 5 0x75c03b806d095e056c00fc0f527cd00760008f370b76005c0088009001e11b40018197089a001400e80f5003e075c010822b05aa067c2b3855b178e11fc031819b01b9008629c8009089a4cba00fc009001e005c00e80f5000211b40018013089a007c05291d90d8615a4305829f15e2327c4bf8585008a0f140b5401f8012003c00b801d01ea0044000853908da11349978567003e0a7c631401f803a0024007801701ea0044236844d000214e4997855b1e96004400e8009001e11b4009844d002e000429c80f5265e012402285691e6e16e40cd848f2346007c0ec8aec803f004c8d1813a803b005c00980110012003c2368027000600542268005003a321c6538c9d16fe056c257824f27ce4eb44c780c70c5e31a439e91af012a4a6a00ec01700260044004800f08da009c001844d000a0a7c0eb8c0b17d6056c25792a7253e4eb200bc015002d003e0078001003e177479b801d000a003c0488001003e177479b829f027d007e004800308ee0056002800908e6003c04884b50022004c00080030126019400f8539002a008c022806b095e056c19e918c803f0024239806880230014008801f0052000400480210056009479b85dd053e323a015ce3308da24f2012c3bf08da158471c4021803e00240108473011e231a010c02102b617540018001001211340158cad190203d42b385610ab64f9c6388cb9004a32da015c01f053e00a6010800100060024226800518222e1c2eb800f012211cc2368be517e603d42b3815b0ab615845ea93e708fe3074012c057029e3cdc03185bb01b9008600f8013000a05c4659401f8002007c03585dd1e6e0024236800f0039007e0098009089a0014007802f004a0144016807904b2133c239804701ea071a00ec01d00f5006e1f18009089a001426780f50ac24764039926d0d79004e2ed921d0001002e39891d8800300240028131000600242268005001602ec04e8029000211b407a806723b20f8c35e86c90ac204148f780590062021401d4003801211d400180130a72002423a80688027002423a801a8013001c36d8021001200148db8067006200ac2f8801f0002056c01980130052016c07a916924860c6a009c02b000a002436d85f1003e019c00580131d3e026c10b40338062019c0ad809d02ae00ca015c005001246dc01886db00ce00ac19e80c3009d00c600580a08057002400286db00ce001405d815700e900a601580468003002c00040218012016200ec56100f90066002801c802b00440118040801b00dc025808c8013005409485f1237e008402184b50032001c00a93dd000a0f7c0048029230e036c02b800d00d6) (ReplayFast.packedGroup 3 0x70012003c23680010032000c0088001002e004c004800f08da009c002800d0016075c14f941080170034004844d095e002c198815b27ce4eb407a862f19561cf4953400b801211340058e67194e012c092400b8012113400280f50016012c7a68034801b002422680150036003401f80f50015006e257833102b6007c0414015811a020400d80888003005c00980110012003c236802700060054000844d003a01ac0108023011a020402f8088804714e4257802301ea022c01f815b247e4eb435f862f1eaa1cf4043929b235e025a011c539265d0086004844d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33160 : (runProg 6 (evenMask 217) (s33160,get4 s33160 0) p33160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h79 h80 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s33160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4541,(R Z6875 u111 111),(R u1 Z4 1)⟩,⟨(R u54 Z1080 54),Z5069,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2136,(R Z5397 u114 114),Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),Z5771,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4768,Z7146,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5141,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5472 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,Z5976,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z590 80),Z4854,Z7557,(R u80 Z590 80)⟩,⟨(R u65 Z1701 65),(R Z5229 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2638,(R Z5572 u114 114),Z2638,Z2638⟩,⟨Z3786,Z6400,Z3786,Z3786⟩⟩,⟨⟨Z940,Z4949,Z7823,Z940⟩,⟨Z1914,Z5322,Z1914,Z1914⟩,⟨Z2852,(R Z5663 u100 100),Z2852,Z2852⟩,⟨Z4177,Z6727,Z4177,Z4177⟩⟩⟩,⟨⟨⟨Z35,(R Z4627 u114 114),Z6895,Z35⟩,⟨(R u7 Z1137 7),(R Z5087 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u122 122),(R Z5419 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3357,Z5793,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),Z4791,(R Z7216 u75 75),(R u65 Z421 65)⟩,⟨(R u28 Z1396 28),Z5160,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2393 126),Z5490,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z6052,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u79 Z785 79) 80),Z4876,Z7605,(R u80 (R u79 Z785 79) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5253 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2669,(R Z5595 u100 100),Z2669,Z2669⟩,⟨Z3837,(R Z6484 u111 111),Z3837,Z3837⟩⟩,⟨⟨(R u28 Z975 28),Z4986,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1961,Z5343,Z1961,Z1961⟩,⟨Z2923,(R (R Z5687 u100 100) u114 114),Z2923,Z2923⟩,⟨Z4275,(R Z6757 u75 75),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4711,(R Z6926 u77 77),(R u65 Z71 65)⟩,⟨Z1206,Z5105,Z1206,Z1206⟩,⟨Z2217,Z5436,Z2217,Z2217⟩,⟨Z3443,(R Z5822 u127 127),Z3443,Z3443⟩⟩,⟨⟨Z480,Z4808,(R Z7274 u75 75),Z480⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5180 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5513,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3710,(R Z6180 u75 75),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z840 65),(R Z4897 u127 127),(R Z7631 u111 111),(R u65 Z840 65)⟩,⟨Z1819,Z5274,Z1819,Z1819⟩,⟨(R u54 Z2722 54),Z5618,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3975,(R Z6600 u95 95),Z3975,Z3975⟩⟩,⟨⟨Z999,Z5018,Z999,Z999⟩,⟨(R u7 Z1996 7),(R Z5360 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z5718,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4371,Z6810,Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4751,Z7021,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1268 121),Z5123,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2260,Z5454,Z2260,Z2260⟩,⟨Z3521,Z5847,Z3521,Z3521⟩⟩,⟨⟨(R Z516 u15 15),(R Z4832 u114 114),(R Z7492 u95 95),(R Z516 u15 15)⟩,⟨(R Z1578 u15 15),Z5204,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2551 121),Z5539,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3753,(R (R Z6260 u77 77) u95 95),Z3753,Z3753⟩⟩,⟨⟨Z884,Z4918,(R (R Z7779 u95 95) u111 111),Z884⟩,⟨Z1835,(R Z5299 u114 114),Z1835,Z1835⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5639 u114 114),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4067,Z6676,Z4067,Z4067⟩⟩,⟨⟨Z1038,(R (R Z5046 u114 114) u127 127),Z1038,Z1038⟩,⟨Z2083,Z5378,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z5744,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4451,(R (R Z6853 u95 95) u111 111),Z4451,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4559,Z6880,(R u1 Z14 1)⟩,⟨(R u54 Z1095 54),Z5074,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5402 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,(R Z5776 u114 114),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),Z4776,Z7154,(R u7 Z316 7)⟩,⟨(R u28 Z1347 28),(R Z5147 u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2342 u111 111),Z5476,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3596,(R Z5996 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R Z625 u15 15),Z4861,(R Z7575 u111 111),(R Z625 u15 15)⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨Z2646,Z5577,Z2646,Z2646⟩,⟨Z3792,Z6424,Z3792,Z3792⟩⟩,⟨⟨Z945,Z4956,Z7828,Z945⟩,⟨(R Z1922 u69 69),Z5327,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z5671 u100 100) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4195,Z6737,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4647 u127 127),Z6899,(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z5091,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z5423,Z2189,Z2189⟩,⟨Z3378,Z5799,Z3378,Z3378⟩⟩,⟨⟨Z452,Z4795,(R Z7225 u75 75),Z452⟩,⟨(R u28 Z1402 28),Z5165,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2403,(R Z5495 u114 114),Z2403,Z2403⟩,⟨Z3651,Z6072,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z4880,Z7613,(R u80 (R u79 Z791 79) 80)⟩,⟨Z1779,Z5259,Z1779,Z1779⟩,⟨Z2678,Z5600,Z2678,Z2678⟩,⟨Z3854,Z6508,Z3854,Z3854⟩⟩,⟨⟨(R u28 Z979 28),(R Z4994 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1973 u118 118),Z5347,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z5694 u100 100) u114 114),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4303,(R Z6774 u77 77),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4735,(R Z6931 u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1223,(R Z5109 u114 114),Z1223,Z1223⟩,⟨(R (R Z2240 u75 75) u111 111),Z5440,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3454,(R (R Z5827 u114 114) u127 127),Z3454,Z3454⟩⟩,⟨⟨Z484,Z4813,(R (R Z7290 u75 75) u111 111),Z484⟩,⟨(R Z1473 u61 61),(R Z5189 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u80 Z2498 80),Z5517,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3716,(R (R Z6200 u75 75) u95 95),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),Z4904,Z7708,(R u65 Z849 65)⟩,⟨Z1823,Z5280,Z1823,Z1823⟩,⟨(R Z2745 u61 61),Z5622,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3995,(R Z6620 u111 111),Z3995,Z3995⟩⟩,⟨⟨Z1006,Z5024,Z1006,Z1006⟩,⟨Z2041,Z5365,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z5724 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4387,(R Z6815 u111 111),Z4387,Z4387⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4755,(R Z7046 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5128 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2274 124),(R Z5458 u114 114),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3547,(R (R Z5856 u114 114) u127 127),Z3547,Z3547⟩⟩,⟨⟨Z546,(R Z4837 u127 127),(R Z7498 u111 111),Z546⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5211,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z5551,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3759,(R Z6276 u77 77),Z3759,Z3759⟩⟩,⟨⟨Z895,Z4932,Z7799,Z895⟩,⟨Z1839,Z5304,Z1839,Z1839⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5644,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4083,(R Z6692 u111 111),Z4083,Z4083⟩⟩,⟨⟨Z1049,(R Z5055 u127 127),Z1049,Z1049⟩,⟨(R u57 Z2093 57),Z5383,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z5753,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,⟨(R Z4483 u100 100),Z6858,(R Z4483 u100 100),(R Z4483 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4587 u127 127),(R Z6885 u77 77),(R u1 Z18 1)⟩,⟨Z1114,Z5078,Z1114,Z1114⟩,⟨Z2163,(R (R Z5407 u114 114) u127 127),Z2163,Z2163⟩,⟨Z3325,(R Z5782 u127 127),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),Z4781,(R Z7167 u111 111),(R u7 Z338 7)⟩,⟨Z1367,(R Z5151 u114 114),Z1367,Z1367⟩,⟨(R u126 Z2377 126),Z5481,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3611,Z6012,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4865,Z7584,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1726,(R Z5241 u114 114),Z1726,Z1726⟩,⟨Z2660,(R Z5587 u100 100),Z2660,Z2660⟩,⟨Z3809,Z6444,Z3809,Z3809⟩⟩,⟨⟨(R Z967 u67 67),Z4961,(R Z7834 u111 111),(R Z967 u67 67)⟩,⟨Z1928,Z5331,Z1928,Z1928⟩,⟨(R u54 Z2882 54),(R Z5675 u100 100),(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨Z4211,Z6743,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4663,(R Z6911 u75 75),(R u65 Z63 65)⟩,⟨Z1182,Z5095,Z1182,Z1182⟩,⟨Z2196,Z5427,Z2196,Z2196⟩,⟨Z3386,(R Z5804 u114 114),Z3386,Z3386⟩⟩,⟨⟨Z460,Z4800,(R (R Z7261 u75 75) u95 95),Z460⟩,⟨(R u28 Z1411 28),(R Z5171 u127 127),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2412,Z5500,Z2412,Z2412⟩,⟨Z3674,Z6100,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z800 80),Z4885,(R Z7620 u111 111),(R u80 Z800 80)⟩,⟨Z1790,Z5264,Z1790,Z1790⟩,⟨(R Z2691 u60 60),Z5609,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3875,Z6532,Z3875,Z3875⟩⟩,⟨⟨(R u28 Z984 28),(R Z4999 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z5352 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R (R Z5701 u100 100) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4327,Z6798,Z4327,Z4327⟩⟩⟩,⟨⟨⟨Z161,Z4742,Z6976,Z161⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5115 u100 100),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2244,(R Z5445 u100 100),Z2244,Z2244⟩,⟨Z3498,(R Z5834 u127 127),Z3498,Z3498⟩⟩,⟨⟨Z488,Z4823,(R Z7324 u77 77),Z488⟩,⟨Z1555,(R Z5196 u100 100),Z1555,Z1555⟩,⟨(R u57 Z2518 57),(R Z5523 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z6216 u75 75),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z856 65),(R Z4909 u100 100),(R Z7724 u111 111),(R u65 Z856 65)⟩,⟨Z1827,Z5288,Z1827,Z1827⟩,⟨(R Z2766 u118 118),Z5627,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z4015,(R Z6644 u111 111),Z4015,Z4015⟩⟩,⟨⟨Z1015,Z5031,Z1015,Z1015⟩,⟨Z2048,Z5369,Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R Z5731 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4411,Z6832,Z4411,Z4411⟩⟩⟩,⟨⟨⟨Z267,Z4759,Z7087,Z267⟩,⟨Z1288,(R (R Z5132 u100 100) u114 114),Z1288,Z1288⟩,⟨Z2281,(R Z5463 u127 127),Z2281,Z2281⟩,⟨Z3568,Z5863,Z3568,Z3568⟩⟩,⟨⟨Z555,(R Z4842 u100 100),Z7520,Z555⟩,⟨(R u1 Z1666 1),Z5215,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z5559,Z2613,Z2613⟩,⟨Z3764,(R Z6292 u77 77),Z3764,Z3764⟩⟩,⟨⟨Z907,(R Z4940 u100 100),Z7808,Z907⟩,⟨Z1885,Z5314,Z1885,Z1885⟩,⟨Z2826,(R Z5651 u127 127),Z2826,Z2826⟩,⟨(R Z4099 u114 114),Z6713,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5061 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2117 121),Z5387,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z5758,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,⟨(R Z4495 u100 100),Z6862,(R Z4495 u100 100),(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4607,Z6890,(R u65 Z31 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5082 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2175,Z5412,Z2175,Z2175⟩,⟨Z3341,Z5789,Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4787 u100 100),(R Z7202 u75 75),Z387⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5156 u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u126 Z2386 126),Z5485,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3618,Z6028,Z3618,Z3618⟩⟩,⟨⟨(R u80 Z691 80),(R Z4870 u114 114),(R Z7598 u95 95),(R u80 Z691 80)⟩,⟨Z1756,(R Z5246 u127 127),Z1756,Z1756⟩,⟨Z2664,(R Z5591 u100 100),Z2664,Z2664⟩,⟨Z3824,Z6464,Z3824,Z3824⟩⟩,⟨⟨Z971,Z4981,(R Z7846 u111 111),Z971⟩,⟨Z1951,Z5337,Z1951,Z1951⟩,⟨(R u54 Z2894 54),(R (R Z5681 u100 100) u114 114),(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R Z4251 u127 127),(R Z6751 u75 75),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4683 u114 114),(R Z6920 u77 77),(R u65 Z67 65)⟩,⟨Z1200,Z5099,Z1200,Z1200⟩,⟨Z2212,Z5432,Z2212,Z2212⟩,⟨Z3425,(R Z5815 u127 127),Z3425,Z3425⟩⟩,⟨⟨Z473,Z4804,(R Z7266 u75 75),Z473⟩,⟨(R (R u28 Z1419 28) u60 60),Z5175,(R (R u28 Z1419 28) u60 60),(R (R u28 Z1419 28) u60 60)⟩,⟨Z2454,(R Z5507 u127 127),Z2454,Z2454⟩,⟨Z3691,(R Z6136 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),(R Z4890 u114 114),(R Z7627 u111 111),(R u1 Z814 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5269,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u124 Z2710 124),Z5613,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3883,(R Z6584 u95 95),Z3883,Z3883⟩⟩,⟨⟨Z989,Z5014,Z989,Z989⟩,⟨(R u7 Z1990 7),(R Z5356 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z5712,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4351,(R Z6803 u111 111),Z4351,Z4351⟩⟩⟩,⟨⟨⟨Z165,Z4746,Z7012,Z165⟩,⟨(R u57 Z1239 57),Z5119,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2251,(R Z5449 u100 100),Z2251,Z2251⟩,⟨Z3505,(R Z5840 u114 114),Z3505,Z3505⟩⟩,⟨⟨Z492,Z4828,(R (R Z7366 u77 77) u95 95),Z492⟩,⟨Z1566,Z5200,Z1566,Z1566⟩,⟨(R u121 Z2544 121),(R Z5528 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3737,(R Z6240 u77 77),Z3737,Z3737⟩⟩,⟨⟨Z875,Z4913,(R Z7772 u95 95),Z875⟩,⟨Z1831,Z5294,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2774 54) 62),Z5633,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4039,Z6660,Z4039,Z4039⟩⟩,⟨⟨(R Z1020 u92 92),(R Z5041 u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5374,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3034 57),(R Z5739 u114 114),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4435,(R Z6848 u95 95),Z4435,Z4435⟩⟩⟩,⟨⟨⟨Z292,Z4763,(R Z7115 u111 111),Z292⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5137 u100 100) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,(R Z5467 u114 114),Z2295,Z2295⟩,⟨Z3581,Z5956,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4848 u100 100) u127 127),Z7542,(R u28 Z566 28)⟩,⟨(R u65 Z1694 65),Z5219,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5565 u127 127),Z2632,Z2632⟩,⟨Z3780,Z6372,Z3780,Z3780⟩⟩,⟨⟨(R Z916 u114 114),Z4944,Z7813,(R Z916 u114 114)⟩,⟨Z1897,Z5318,Z1897,Z1897⟩,⟨Z2836,(R (R Z5657 u100 100) u114 114),Z2836,Z2836⟩,⟨Z4123,Z6723,Z4123,Z4123⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5065,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),Z5392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z5765,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4527,Z6867,Z4527,Z4527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4543,Z6876,(R u1 Z5 1)⟩,⟨Z1082,Z5070,Z1082,Z1082⟩,⟨Z2145,Z5398,Z2145,Z2145⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5773 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),Z4769,Z7147,(R Z298 u69 69)⟩,⟨Z1341,(R Z5142 u114 114),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z5473,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3591,Z5980,Z3591,Z3591⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4856,(R Z7558 u111 111),(R (R Z596 u75 75) u92 92)⟩,⟨(R u65 Z1703 65),Z5231,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z5573 u114 114),Z2642,Z2642⟩,⟨Z3787,Z6404,Z3787,Z3787⟩⟩,⟨⟨Z941,(R Z4951 u127 127),(R Z7824 u111 111),Z941⟩,⟨(R (R Z1919 u69 69) u103 103),Z5323,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z5665 u100 100),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4179,(R Z6731 u75 75),Z4179,Z4179⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4631,Z6896,(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5088,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),Z5420,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3359,(R Z5795 u127 127),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),Z4792,(R (R Z7218 u75 75) u95 95),(R u65 Z422 65)⟩,⟨(R u28 Z1397 28),Z5161,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2394 126),Z5491,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3645,Z6056,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z4877 u114 114),Z7607,(R u80 (R u79 Z787 79) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5254 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2670,(R (R Z5597 u100 100) u127 127),Z2670,Z2670⟩,⟨Z3839,Z6488,Z3839,Z3839⟩⟩,⟨⟨Z976,Z4988,Z976,Z976⟩,⟨Z1963,Z5344,Z1963,Z1963⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z5690 u100 100),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4279,(R Z6759 u75 75),Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4719 u127 127),(R Z6927 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1207,Z5106,Z1207,Z1207⟩,⟨Z2223,(R Z5437 u114 114),Z2223,Z2223⟩,⟨Z3445,(R Z5823 u114 114),Z3445,Z3445⟩⟩,⟨⟨Z481,Z4809,(R Z7276 u75 75),Z481⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5182 u114 114) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2491,Z5514,Z2491,Z2491⟩,⟨Z3712,(R Z6184 u75 75),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z843 65),Z4898,(R Z7701 u95 95),(R u65 Z843 65)⟩,⟨Z1820,(R Z5276 u127 127),Z1820,Z1820⟩,⟨(R u54 Z2723 54),(R Z5619 u114 114),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3979,Z6604,Z3979,Z3979⟩⟩,⟨⟨Z1000,(R Z5020 u127 127),Z1000,Z1000⟩,⟨(R u7 Z1997 7),(R (R Z5362 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z5719 u114 114),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4375 u100 100),Z6811,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4752,Z7025,(R (R Z191 u67 67) u100 100)⟩,⟨(R u121 Z1270 121),Z5124,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u60 60),Z5455,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3524,(R Z5851 u127 127),Z3524,Z3524⟩⟩,⟨⟨Z517,Z4833,Z7494,Z517⟩,⟨(R Z1579 u15 15),Z5205,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u54 Z2566 54),(R Z5545 u114 114),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3754,(R Z6264 u77 77),Z3754,Z3754⟩⟩,⟨⟨Z887,(R Z4920 u127 127),(R Z7787 u95 95),Z887⟩,⟨Z1836,(R Z5300 u114 114),Z1836,Z1836⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z5640 u114 114),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4071,(R Z6680 u111 111),Z4071,Z4071⟩⟩,⟨⟨Z1044,Z5047,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z5379,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z5747,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4455,(R Z6854 u95 95),Z4455,Z4455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4567 u114 114),(R Z6881 u111 111),(R u1 Z15 1)⟩,⟨Z1103,Z5075,Z1103,Z1103⟩,⟨(R Z2160 u58 58),(R Z5403 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R (R Z5778 u114 114) u127 127),Z3321,Z3321⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4777,Z7156,(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 Z1349 28),Z5148,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2344 u77 77) u111 111),Z5477,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3606,Z6000,Z3606,Z3606⟩⟩,⟨⟨Z652,(R Z4862 u114 114),(R Z7579 u95 95),Z652⟩,⟨Z1714,Z5238,Z1714,Z1714⟩,⟨Z2649,(R Z5580 u127 127),Z2649,Z2649⟩,⟨Z3793,Z6428,Z3793,Z3793⟩⟩,⟨⟨Z952,Z4957,Z7829,Z952⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5328 u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z5672 u100 100),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨Z4197,(R Z6739 u95 95),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4651 u114 114),Z6900,(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5092,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2190,Z5424,Z2190,Z2190⟩,⟨Z3382,(R Z5801 u127 127),Z3382,Z3382⟩⟩,⟨⟨Z453,Z4796,(R (R Z7257 u75 75) u95 95),Z453⟩,⟨(R u28 Z1405 28),(R Z5166 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2404,(R Z5496 u114 114),Z2404,Z2404⟩,⟨Z3653,Z6076,Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z4882 u127 127),Z7614,(R u80 (R u79 Z794 79) 80)⟩,⟨Z1787,Z5261,Z1787,Z1787⟩,⟨Z2682,(R Z5602 u114 114),Z2682,Z2682⟩,⟨Z3861,Z6512,Z3861,Z3861⟩⟩,⟨⟨Z980,(R Z4995 u100 100),Z980,Z980⟩,⟨(R Z1974 u118 118),Z5348,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z5695 u100 100) u114 114),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4311 u127 127),(R Z6775 u77 77),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z4736,Z6965,Z141⟩,⟨Z1226,Z5111,Z1226,Z1226⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5442 u127 127),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3456,Z5829,Z3456,Z3456⟩⟩,⟨⟨Z485,Z4818,(R (R Z7291 u75 75) u111 111),Z485⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R Z5191 u127 127),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5520 u127 127),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3718,(R Z6204 u75 75),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),Z4905,Z7713,(R u65 Z851 65)⟩,⟨Z1824,Z5282,Z1824,Z1824⟩,⟨Z2757,(R Z5624 u127 127),Z2757,Z2757⟩,⟨Z3999,Z6628,Z3999,Z3999⟩⟩,⟨⟨Z1008,Z5026,Z1008,Z1008⟩,⟨Z2042,Z5366,Z2042,Z2042⟩,⟨(R (R u121 Z2964 121) u122 122),Z5725,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4391,Z6816,Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4756 u100 100),(R Z7048 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5129 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2275,Z5459,Z2275,Z2275⟩,⟨Z3550,(R Z5857 u114 114),Z3550,Z3550⟩⟩,⟨⟨Z548,(R Z4838 u100 100),Z7499,Z548⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5212,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2576,Z5552,Z2576,Z2576⟩,⟨Z3760,(R Z6280 u77 77),Z3760,Z3760⟩⟩,⟨⟨Z901,Z4933,(R Z7800 u111 111),Z901⟩,⟨Z1842,Z5307,Z1842,Z1842⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5646 u127 127),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4087,Z6700,Z4087,Z4087⟩⟩,⟨⟨Z1056,Z5057,Z1056,Z1056⟩,⟨(R u57 Z2095 57),(R Z5384 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z5754,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,⟨(R Z4487 u100 100),Z6859,(R Z4487 u100 100),(R Z4487 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4591,Z6887,(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),Z5079,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z5408,Z2164,Z2164⟩,⟨Z3326,Z5783,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),Z4784,(R Z7171 u111 111),(R u7 Z340 7)⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),Z5152,(R (R (R Z1388 u75 75) u92 92) u95 95),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨(R u126 Z2380 126),(R Z5482 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,Z6016,Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4867 u127 127),(R Z7585 u111 111),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z5242,Z1729,Z1729⟩,⟨Z2661,(R Z5588 u100 100),Z2661,Z2661⟩,⟨Z3810,Z6448,Z3810,Z3810⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z4963,(R Z7843 u111 111),(R (R Z968 u67 67) u87 87)⟩,⟨Z1931,Z5333,Z1931,Z1931⟩,⟨Z2884,(R Z5677 u100 100),Z2884,Z2884⟩,⟨Z4215,Z6744,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4671 u127 127),(R Z6912 u75 75),(R u65 Z64 65)⟩,⟨Z1193,(R Z5096 u114 114),Z1193,Z1193⟩,⟨Z2198,Z5428,Z2198,Z2198⟩,⟨Z3388,(R (R Z5806 u114 114) u127 127),Z3388,Z3388⟩⟩,⟨⟨Z469,(R Z4801 u100 100),(R (R (R Z7262 u75 75) u95 95) u111 111),Z469⟩,⟨(R u28 Z1415 28),(R Z5172 u114 114),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2413,(R Z5502 u127 127),Z2413,Z2413⟩,⟨Z3675,(R Z6104 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u80 Z803 80),Z4886,Z7623,(R u80 Z803 80)⟩,⟨Z1791,Z5265,Z1791,Z1791⟩,⟨(R u124 Z2697 124),Z5610,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3880,(R Z6572 u95 95),Z3880,Z3880⟩⟩,⟨⟨(R u28 Z985 28),(R (R Z5001 u100 100) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1984 7),(R Z5353 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z5702 u100 100),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4339,Z6799,Z4339,Z4339⟩⟩⟩,⟨⟨⟨Z162,Z4743,Z6977,Z162⟩,⟨(R (R Z1233 u72 72) u87 87),Z5116,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2246,(R Z5446 u100 100),Z2246,Z2246⟩,⟨Z3500,(R Z5836 u127 127),Z3500,Z3500⟩⟩,⟨⟨Z489,(R Z4825 u127 127),(R Z7328 u77 77),Z489⟩,⟨Z1557,Z5197,Z1557,Z1557⟩,⟨(R u57 Z2521 57),(R Z5524 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3732,(R (R Z6224 u75 75) u111 111),Z3732,Z3732⟩⟩,⟨⟨Z859,Z4910,(R Z7730 u111 111),Z859⟩,⟨Z1828,Z5289,Z1828,Z1828⟩,⟨(R Z2767 u118 118),Z5629,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4019,Z6648,Z4019,Z4019⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5036 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2053,Z5370,Z2053,Z2053⟩,⟨(R u57 Z3031 57),(R Z5732 u114 114),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4419 u127 127),Z6834,(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨Z268,Z4760,Z7091,Z268⟩,⟨(R u28 Z1290 28),(R Z5133 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u124 Z2284 124),Z5464,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3569,(R Z5865 u127 127),Z3569,Z3569⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4843 u100 100) u114 114),(R Z7535 u95 95),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),(R Z5216 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z5560 u114 114),Z2619,Z2619⟩,⟨Z3773,Z6356,Z3773,Z3773⟩⟩,⟨⟨(R Z912 u114 114),Z4941,(R Z7809 u111 111),(R Z912 u114 114)⟩,⟨Z1888,(R Z5315 u100 100),Z1888,Z1888⟩,⟨Z2827,(R Z5653 u100 100),Z2827,Z2827⟩,⟨Z4103,Z6717,Z4103,Z4103⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5062,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2119 121),(R Z5389 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z5760 u127 127),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4515,Z6864,Z4515,Z4515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4611,(R Z6892 u95 95),(R u65 Z32 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5083,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2177,(R Z5414 u127 127),Z2177,Z2177⟩,⟨Z3351,(R Z5790 u114 114),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),Z4788,(R Z7204 u75 75),(R u1 Z389 1)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),Z5157,(R (R (R Z1392 u75 75) u92 92) u95 95),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨(R u126 Z2388 126),(R Z5487 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z6032,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z693 80),Z4871,(R Z7601 u95 95),(R u80 Z693 80)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5247 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2665,(R (R Z5592 u100 100) u114 114),Z2665,Z2665⟩,⟨Z3830,Z6468,Z3830,Z3830⟩⟩,⟨⟨(R u28 Z972 28),Z4982,(R Z7852 u111 111),(R u28 Z972 28)⟩,⟨Z1954,(R Z5340 u100 100),Z1954,Z1954⟩,⟨Z2910,(R Z5683 u100 100),Z2910,Z2910⟩,⟨Z4263,(R Z6753 u75 75),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4691 u114 114) u127 127),(R (R Z6923 u77 77) u95 95),(R u65 Z68 65)⟩,⟨Z1203,(R Z5101 u127 127),Z1203,Z1203⟩,⟨Z2213,Z5433,Z2213,Z2213⟩,⟨Z3427,(R Z5817 u114 114),Z3427,Z3427⟩⟩,⟨⟨Z476,Z4805,(R Z7267 u75 75),Z476⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5177 u127 127),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2459,(R Z5509 u100 100),Z2459,Z2459⟩,⟨Z3696,(R Z6160 u111 111),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),(R Z4891 u114 114),Z7628,(R u1 Z817 1)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5271 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),Z5614,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3884,(R Z6588 u95 95),Z3884,Z3884⟩⟩,⟨⟨(R u28 Z990 28),(R Z5015 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),(R (R Z5357 u100 100) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z5714,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4355,Z6804,Z4355,Z4355⟩⟩⟩,⟨⟨⟨Z166,Z4747,Z7016,Z166⟩,⟨(R u57 Z1242 57),Z5120,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z5450 u100 100),Z2253,Z2253⟩,⟨Z3506,(R (R Z5842 u114 114) u127 127),Z3506,Z3506⟩⟩,⟨⟨Z503,Z4829,(R (R Z7389 u77 77) u111 111),Z503⟩,⟨Z1571,Z5201,Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R Z5529 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,(R Z6244 u77 77),Z3738,Z3738⟩⟩,⟨⟨Z877,Z4914,(R Z7774 u95 95),Z877⟩,⟨Z1832,Z5295,Z1832,Z1832⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5635,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4051,(R Z6664 u111 111),Z4051,Z4051⟩⟩,⟨⟨(R Z1021 u92 92),(R Z5042 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5375,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z5740 u114 114),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,⟨Z4439,(R Z6849 u95 95),Z4439,Z4439⟩⟩⟩,⟨⟨⟨Z293,Z4764,(R Z7125 u111 111),Z293⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5138,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z5468,Z2310,Z2310⟩,⟨Z3583,Z5960,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z583 80),Z4851,Z7547,(R u80 Z583 80)⟩,⟨(R u65 Z1695 65),(R Z5221 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R Z5566 u114 114),Z2634,Z2634⟩,⟨Z3782,Z6376,Z3782,Z3782⟩⟩,⟨⟨Z917,(R Z4946 u114 114),Z7814,Z917⟩,⟨Z1902,Z5319,Z1902,Z1902⟩,⟨Z2839,(R Z5658 u100 100),Z2839,Z2839⟩,⟨Z4151,Z6724,Z4151,Z4151⟩⟩,⟨⟨Z1076,Z5066,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5393,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z5767 u127 127),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,⟨(R Z4531 u114 114),Z6868,(R Z4531 u114 114),(R Z4531 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4551 u127 127),(R Z6878 u111 111),(R u1 Z6 1)⟩,⟨(R u54 Z1083 54),(R Z5072 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2151,Z5399,Z2151,Z2151⟩,⟨Z3317,(R Z5774 u114 114),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),Z4771,Z7148,(R u7 Z305 7)⟩,⟨(R u28 Z1342 28),Z5144,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2321 u61 61),Z5474,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3593,Z5984,Z3593,Z3593⟩⟩,⟨⟨Z609,Z4859,(R Z7561 u111 111),Z609⟩,⟨(R u65 Z1704 65),(R Z5235 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z5574 u114 114),Z2643,Z2643⟩,⟨Z3789,Z6408,Z3789,Z3789⟩⟩,⟨⟨Z942,Z4953,Z7825,Z942⟩,⟨(R (R Z1920 u69 69) u103 103),Z5324,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2873 u87 87) u127 127),(R (R Z5666 u100 100) u114 114),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R Z4187 u127 127),Z6734,(R Z4187 u127 127),(R Z4187 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4635,Z6897,(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z5089,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u122 122),Z5421,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3373,(R Z5796 u114 114),Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4793 u114 114),(R Z7223 u75 75),Z440⟩,⟨(R u28 Z1399 28),Z5162,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2396,(R Z5493 u127 127),Z2396,Z2396⟩,⟨Z3647,Z6060,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z4878,Z7608,(R u80 (R u79 Z788 79) 80)⟩,⟨Z1765,(R Z5255 u100 100),Z1765,Z1765⟩,⟨Z2672,Z5598,Z2672,Z2672⟩,⟨Z3840,Z6492,Z3840,Z3840⟩⟩,⟨⟨Z977,(R Z4990 u127 127),Z977,Z977⟩,⟨Z1965,Z5345,Z1965,Z1965⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z5692 u100 100) u127 127),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4283,(R Z6760 u75 75),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4727 u127 127),(R (R Z6929 u77 77) u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1219,Z5107,Z1219,Z1219⟩,⟨(R (R Z2237 u75 75) u111 111),Z5438,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3451,(R Z5824 u114 114),Z3451,Z3451⟩⟩,⟨⟨Z482,Z4810,(R Z7278 u75 75),Z482⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5186 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u80 Z2493 80),(R Z5515 u114 114),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3713,(R Z6188 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R Z4900 u127 127),Z7705,(R u65 Z845 65)⟩,⟨Z1821,Z5277,Z1821,Z1821⟩,⟨(R u54 Z2729 54),Z5620,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3983,Z6608,Z3983,Z3983⟩⟩,⟨⟨Z1002,Z5021,Z1002,Z1002⟩,⟨Z2030,Z5363,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z5720,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4379,Z6813,Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z4753,(R (R Z7044 u75 75) u95 95),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1271 121),(R Z5126 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,Z5456,Z2269,Z2269⟩,⟨Z3545,(R Z5853 u114 114),Z3545,Z3545⟩⟩,⟨⟨(R Z518 u15 15),Z4834,Z7496,(R Z518 u15 15)⟩,⟨Z1606,(R Z5207 u127 127),Z1606,Z1606⟩,⟨(R u54 Z2567 54),Z5548,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3756,(R Z6268 u77 77),Z3756,Z3756⟩⟩,⟨⟨Z891,Z4928,(R (R Z7791 u95 95) u111 111),Z891⟩,⟨Z1837,(R (R Z5302 u114 114) u127 127),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z5642 u114 114) u127 127),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4075 u100 100),Z6684,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨Z1046,Z5048,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z5381 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z5749 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4459,Z6856,Z4459,Z4459⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4571,(R Z6882 u111 111),(R u1 Z16 1)⟩,⟨Z1105,(R Z5076 u100 100),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5404 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z5779,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4778 u114 114),Z7158,(R u7 Z335 7)⟩,⟨(R u28 Z1350 28),Z5149,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2345 u77 77) u111 111),Z5478,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3609,Z6004,Z3609,Z3609⟩⟩,⟨⟨Z657,Z4863,Z7580,Z657⟩,⟨Z1723,Z5239,Z1723,Z1723⟩,⟨Z2656,(R Z5583 u127 127),Z2656,Z2656⟩,⟨Z3799,Z6432,Z3799,Z3799⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z4959,(R Z7830 u111 111),(R (R Z964 u67 67) u87 87)⟩,⟨Z1924,Z5329,Z1924,Z1924⟩,⟨Z2878,(R Z5673 u100 100),Z2878,Z2878⟩,⟨Z4203,Z6740,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4655,(R (R Z6908 u75 75) u95 95),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z5093,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2193,(R Z5425 u114 114),Z2193,Z2193⟩,⟨Z3384,(R Z5802 u114 114),Z3384,Z3384⟩⟩,⟨⟨Z456,(R Z4798 u127 127),(R (R Z7258 u75 75) u95 95),Z456⟩,⟨(R u28 Z1406 28),Z5168,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2406,(R (R Z5498 u114 114) u127 127),Z2406,Z2406⟩,⟨Z3656,Z6080,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z796 80),(R Z4883 u114 114),(R Z7615 u111 111),(R u80 Z796 80)⟩,⟨Z1788,(R Z5262 u114 114),Z1788,Z1788⟩,⟨(R Z2688 u60 60),Z5605,(R Z2688 u60 60),(R Z2688 u60 60)⟩,⟨Z3866,(R Z6524 u111 111),Z3866,Z3866⟩⟩,⟨⟨(R u28 Z981 28),(R (R Z4996 u100 100) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1975 u118 118),Z5349,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4315,Z6793,Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z159,Z4738,Z6974,Z159⟩,⟨(R (R Z1229 u72 72) u87 87),Z5112,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2242,(R Z5443 u100 100),Z2242,Z2242⟩,⟨Z3458,(R Z5831 u127 127),Z3458,Z3458⟩⟩,⟨⟨Z486,Z4819,(R Z7312 u77 77),Z486⟩,⟨(R (R Z1498 u77 77) u94 94),Z5193,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2507,(R Z5521 u100 100),Z2507,Z2507⟩,⟨Z3719,(R Z6208 u75 75),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z853 65),Z4906,Z7714,(R u65 Z853 65)⟩,⟨Z1825,(R Z5284 u127 127),Z1825,Z1825⟩,⟨Z2761,Z5625,Z2761,Z2761⟩,⟨Z4007,Z6632,Z4007,Z4007⟩⟩,⟨⟨Z1009,Z5029,Z1009,Z1009⟩,⟨Z2044,(R Z5367 u114 114),Z2044,Z2044⟩,⟨Z3018,(R Z5726 u114 114),Z3018,Z3018⟩,⟨(R Z4399 u114 114),Z6828,(R Z4399 u114 114),(R Z4399 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4757,(R Z7049 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5130 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2278 124),Z5460,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3563,(R (R Z5859 u114 114) u127 127),Z3563,Z3563⟩⟩,⟨⟨(R u28 Z549 28),(R Z4839 u100 100),Z7515,(R u28 Z549 28)⟩,⟨Z1659,Z5213,Z1659,Z1659⟩,⟨(R u54 Z2579 54),Z5556,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3762,(R (R Z6284 u77 77) u111 111),Z3762,Z3762⟩⟩,⟨⟨Z902,Z4937,Z7801,Z902⟩,⟨Z1871,(R Z5309 u127 127),Z1871,Z1871⟩,⟨(R u54 Z2795 54),Z5647,(R u54 Z2795 54),(R u54 Z2795 54)⟩,⟨Z4091,(R Z6704 u111 111),Z4091,Z4091⟩⟩,⟨⟨Z1058,Z5058,Z1058,Z1058⟩,⟨(R u121 Z2112 121),Z5385,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5755 u114 114),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨(R (R Z4489 u100 100) u114 114),(R Z6860 u111 111),(R (R Z4489 u100 100) u114 114),(R (R Z4489 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4595,Z6888,(R u65 Z22 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5080,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2166,Z5409,Z2166,Z2166⟩,⟨Z3328,(R Z5785 u127 127),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),Z4785,Z7172,(R u7 Z341 7)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5153,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u126 Z2382 126),Z5483,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3614,(R Z6020 u111 111),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4868,Z7586,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1735,Z5243,Z1735,Z1735⟩,⟨Z2662,(R Z5589 u100 100),Z2662,Z2662⟩,⟨Z3818,Z6452,Z3818,Z3818⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4965 u127 127),Z7844,(R (R Z969 u67 67) u87 87)⟩,⟨Z1937,(R Z5334 u114 114),Z1937,Z1937⟩,⟨Z2885,(R (R Z5679 u100 100) u127 127),Z2885,Z2885⟩,⟨Z4223,(R Z6745 u111 111),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4675 u114 114),(R Z6918 u77 77),(R u65 Z65 65)⟩,⟨Z1195,Z5097,Z1195,Z1195⟩,⟨Z2207,(R Z5430 u127 127),Z2207,Z2207⟩,⟨Z3390,Z5808,Z3390,Z3390⟩⟩,⟨⟨Z470,Z4802,(R (R Z7263 u75 75) u95 95),Z470⟩,⟨(R (R u28 Z1416 28) u60 60),Z5173,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨Z2415,Z5503,Z2415,Z2415⟩,⟨Z3689,(R Z6108 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z4888 u127 127),(R Z7624 u111 111),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1805,(R Z5267 u127 127),Z1805,Z1805⟩,⟨Z2699,(R Z5611 u114 114),Z2699,Z2699⟩,⟨Z3881,(R Z6576 u95 95),Z3881,Z3881⟩⟩,⟨⟨(R u28 Z987 28),Z5007,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),(R Z5354 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5706 u100 100) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4343,Z6801,Z4343,Z4343⟩⟩⟩,⟨⟨⟨Z163,Z4744,Z7009,Z163⟩,⟨(R Z1234 u72 72),Z5117,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2247,(R Z5447 u100 100),Z2247,Z2247⟩,⟨Z3501,(R Z5838 u114 114),Z3501,Z3501⟩⟩,⟨⟨Z490,(R Z4826 u100 100),(R (R Z7350 u77 77) u111 111),Z490⟩,⟨Z1560,Z5198,Z1560,Z1560⟩,⟨(R u57 Z2522 57),(R Z5525 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3733,(R Z6228 u75 75),Z3733,Z3733⟩⟩,⟨⟨Z864,Z4911,(R Z7769 u95 95),Z864⟩,⟨Z1829,(R Z5291 u127 127),Z1829,Z1829⟩,⟨(R Z2769 u118 118),(R Z5631 u127 127),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4023,Z6652,Z4023,Z4023⟩⟩,⟨⟨(R Z1018 u92 92),Z5037,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2054,(R Z5372 u127 127),Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z5735,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4427,Z6835,Z4427,Z4427⟩⟩⟩,⟨⟨⟨Z270,Z4761,Z7100,Z270⟩,⟨(R u28 Z1291 28),(R Z5134 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u124 Z2287 124),Z5465,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3570,(R Z5867 u127 127),Z3570,Z3570⟩⟩,⟨⟨(R u28 Z560 28),(R Z4844 u100 100),Z7539,(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),Z5217,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z5562,Z2620,Z2620⟩,⟨Z3775,Z6360,Z3775,Z3775⟩⟩,⟨⟨(R Z913 u114 114),Z4942,Z7810,(R Z913 u114 114)⟩,⟨Z1894,Z5316,Z1894,Z1894⟩,⟨Z2830,(R Z5654 u100 100),Z2830,Z2830⟩,⟨Z4107,Z6718,Z4107,Z4107⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5063,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 Z2121 121),Z5390,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5761,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4519,Z6865,Z4519,Z4519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4619 u127 127),Z6893,(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z5084,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z5416 u127 127),Z2180,Z2180⟩,⟨Z3353,Z5791,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),Z4789,(R (R Z7206 u75 75) u95 95),(R u1 Z392 1)⟩,⟨(R (R Z1393 u75 75) u95 95),Z5158,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u126 Z2390 126),(R Z5488 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,(R Z6036 u75 75),Z3632,Z3632⟩⟩,⟨⟨Z696,Z4873,(R (R Z7602 u95 95) u111 111),Z696⟩,⟨(R Z1760 u100 100),(R Z5248 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,(R Z5593 u100 100),Z2666,Z2666⟩,⟨Z3833,Z6472,Z3833,Z3833⟩⟩,⟨⟨Z973,Z4984,Z973,Z973⟩,⟨Z1957,Z5341,Z1957,Z1957⟩,⟨Z2911,(R Z5684 u100 100),Z2911,Z2911⟩,⟨(R Z4267 u100 100),(R (R Z6755 u75 75) u95 95),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4695,(R Z6924 u77 77),(R u65 Z69 65)⟩,⟨Z1204,Z5102,Z1204,Z1204⟩,⟨Z2214,Z5434,Z2214,Z2214⟩,⟨Z3428,Z5818,Z3428,Z3428⟩⟩,⟨⟨Z478,Z4806,(R Z7268 u75 75),Z478⟩,⟨Z1447,(R Z5178 u114 114),Z1447,Z1447⟩,⟨(R (R Z2475 u46 46) u64 64),Z5511,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3707,Z6168,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4893 u114 114) u127 127),Z7629,(R u1 Z821 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5272,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2719,(R Z5616 u127 127),Z2719,Z2719⟩,⟨Z3885,(R (R Z6592 u95 95) u111 111),Z3885,Z3885⟩⟩,⟨⟨Z993,Z5016,Z993,Z993⟩,⟨(R u7 Z1993 7),(R Z5358 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z5716 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4359,Z6807,Z4359,Z4359⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4748,Z7017,(R (R Z188 u67 67) u72 72)⟩,⟨(R u57 Z1248 57),(R Z5121 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z5451 u100 100),Z2255,Z2255⟩,⟨Z3514,Z5844,Z3514,Z3514⟩⟩,⟨⟨(R Z514 u15 15),Z4830,(R (R Z7396 u77 77) u111 111),(R Z514 u15 15)⟩,⟨(R Z1574 u15 15),(R Z5202 u114 114),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2548 121),(R (R Z5531 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,(R Z6248 u77 77),Z3739,Z3739⟩⟩,⟨⟨Z879,(R Z4915 u114 114),(R Z7777 u95 95),Z879⟩,⟨Z1833,(R Z5297 u127 127),Z1833,Z1833⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5637 u127 127),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4059,Z6668,Z4059,Z4059⟩⟩,⟨⟨(R Z1022 u92 92),(R Z5043 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5376 u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R (R Z5742 u114 114) u127 127),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,⟨Z4443,(R Z6851 u95 95),Z4443,Z4443⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4765,(R Z7141 u95 95),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5139,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5469,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3585,(R Z5964 u75 75),Z3585,Z3585⟩⟩,⟨⟨(R u80 Z585 80),Z4852,Z7548,(R u80 Z585 80)⟩,⟨(R u65 Z1698 65),(R Z5223 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z5567,Z2635,Z2635⟩,⟨Z3783,Z6380,Z3783,Z3783⟩⟩,⟨⟨Z926,Z4947,Z7818,Z926⟩,⟨Z1903,Z5320,Z1903,Z1903⟩,⟨Z2848,(R Z5660 u100 100),Z2848,Z2848⟩,⟨Z4163,Z6725,Z4163,Z4163⟩⟩,⟨⟨Z1077,(R Z5067 u114 114),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z5394,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z5768 u114 114),Z3231,Z3231⟩,⟨Z4535,Z6869,Z4535,Z4535⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4555,Z6879,(R u1 Z7 1)⟩,⟨Z1088,Z5073,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z5400,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R Z5775 u114 114),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),Z4773,(R Z7149 u111 111),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5145,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2326,(R Z5475 u114 114),Z2326,Z2326⟩,⟨Z3595,Z5988,Z3595,Z3595⟩⟩,⟨⟨(R Z620 u15 15),Z4860,(R Z7564 u111 111),(R Z620 u15 15)⟩,⟨Z1706,Z5236,Z1706,Z1706⟩,⟨Z2645,(R (R Z5576 u114 114) u127 127),Z2645,Z2645⟩,⟨Z3791,(R Z6416 u95 95),Z3791,Z3791⟩⟩,⟨⟨Z943,(R Z4954 u100 100),(R Z7827 u111 111),Z943⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5326 u127 127),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z5669 u100 100),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨Z4191,Z6735,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4639,(R Z6898 u111 111),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R Z5090 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u122 122),Z5422,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3375,Z5797,Z3375,Z3375⟩⟩,⟨⟨Z450,Z4794,(R (R Z7224 u75 75) u111 111),Z450⟩,⟨(R u28 Z1400 28),(R Z5164 u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2402,(R Z5494 u114 114),Z2402,Z2402⟩,⟨Z3649,(R Z6068 u95 95),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u79 Z790 79) 80),Z4879,(R Z7609 u111 111),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1773,(R (R Z5257 u100 100) u127 127),Z1773,Z1773⟩,⟨Z2676,Z5599,Z2676,Z2676⟩,⟨Z3841,(R Z6500 u95 95),Z3841,Z3841⟩⟩,⟨⟨(R u28 Z978 28),(R Z4992 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1971 u118 118),(R Z5346 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z5693 u100 100) u114 114),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4291 u114 114),(R Z6771 u77 77),(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4733,(R Z6930 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1221,Z5108,Z1221,Z1221⟩,⟨(R (R Z2238 u75 75) u111 111),Z5439,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3452,(R Z5825 u114 114),Z3452,Z3452⟩⟩,⟨⟨Z483,(R Z4812 u127 127),(R (R Z7284 u75 75) u111 111),Z483⟩,⟨(R (R Z1472 u30 30) u61 61),Z5187,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u80 Z2495 80),Z5516,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3715,(R Z6192 u75 75),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R Z4902 u127 127),Z7707,(R u65 Z847 65)⟩,⟨Z1822,(R Z5279 u114 114),Z1822,Z1822⟩,⟨Z2735,Z5621,Z2735,Z2735⟩,⟨Z3991,Z6612,Z3991,Z3991⟩⟩,⟨⟨Z1003,(R Z5023 u114 114),Z1003,Z1003⟩,⟨Z2035,Z5364,Z2035,Z2035⟩,⟨(R u121 Z2962 121),Z5722,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4383,Z6814,Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4754,(R Z7045 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5127 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2271 124),Z5457,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3546,(R Z5854 u114 114),Z3546,Z3546⟩⟩,⟨⟨(R Z519 u15 15),Z4835,Z7497,(R Z519 u15 15)⟩,⟨(R u28 Z1611 28),(R Z5210 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2570,(R Z5550 u127 127),Z2570,Z2570⟩,⟨Z3758,(R Z6272 u77 77),Z3758,Z3758⟩⟩,⟨⟨Z892,(R Z4931 u114 114),Z7798,Z892⟩,⟨Z1838,Z5303,Z1838,Z1838⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5643,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4079,Z6688,Z4079,Z4079⟩⟩,⟨⟨Z1047,(R Z5050 u127 127),Z1047,Z1047⟩,⟨(R u57 Z2091 57),Z5382,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 Z3105 124),(R Z5751 u127 127),(R u124 Z3105 124),(R u124 Z3105 124)⟩,⟨(R Z4467 u127 127),Z6857,(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4575,(R Z6884 u75 75),(R u1 Z17 1)⟩,⟨Z1108,Z5077,Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5405 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,Z5780,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),Z4780,(R Z7164 u111 111),(R u7 Z337 7)⟩,⟨Z1358,Z5150,Z1358,Z1358⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z5480 u127 127),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3610,Z6008,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4864,Z7581,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1724,Z5240,Z1724,Z1724⟩,⟨Z2658,(R Z5585 u127 127),Z2658,Z2658⟩,⟨Z3800,(R Z6440 u111 111),Z3800,Z3800⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z4960 u114 114),(R Z7831 u111 111),(R (R Z966 u67 67) u87 87)⟩,⟨Z1925,Z5330,Z1925,Z1925⟩,⟨(R u54 Z2879 54),(R (R Z5674 u100 100) u114 114),(R u54 Z2879 54),(R u54 Z2879 54)⟩,⟨(R Z4207 u100 100),Z6741,(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4659,(R Z6909 u75 75),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5094,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z5426,Z2194,Z2194⟩,⟨Z3385,(R Z5803 u114 114),Z3385,Z3385⟩⟩,⟨⟨Z459,Z4799,(R (R Z7260 u75 75) u95 95),Z459⟩,⟨(R u28 Z1408 28),Z5169,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2407,Z5499,Z2407,Z2407⟩,⟨Z3663,(R Z6092 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z797 80),Z4884,Z7616,(R u80 Z797 80)⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R Z2690 u60 60),Z5608,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3868,Z6528,Z3868,Z3868⟩⟩,⟨⟨Z982,(R Z4997 u100 100),Z982,Z982⟩,⟨(R Z1976 u118 118),(R Z5351 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2945 57),(R Z5699 u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4319,Z6795,Z4319,Z4319⟩⟩⟩,⟨⟨⟨Z160,(R Z4739 u100 100),Z6975,Z160⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5114 u127 127),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2243,(R Z5444 u100 100),Z2243,Z2243⟩,⟨Z3489,Z5832,Z3489,Z3489⟩⟩,⟨⟨Z487,Z4822,(R (R Z7323 u77 77) u95 95),Z487⟩,⟨Z1554,Z5195,Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z5522 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3721,(R Z6212 u75 75),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z854 65),Z4908,Z7723,(R u65 Z854 65)⟩,⟨Z1826,(R Z5286 u114 114),Z1826,Z1826⟩,⟨Z2764,(R Z5626 u114 114),Z2764,Z2764⟩,⟨Z4011,Z6636,Z4011,Z4011⟩⟩,⟨⟨Z1012,(R Z5030 u114 114),Z1012,Z1012⟩,⟨Z2047,Z5368,Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z5729,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4403,Z6831,Z4403,Z4403⟩⟩⟩,⟨⟨⟨Z247,Z4758,(R Z7051 u75 75),Z247⟩,⟨(R u121 Z1280 121),(R Z5131 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2280 124),Z5461,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3564,(R (R Z5861 u114 114) u127 127),Z3564,Z3564⟩⟩,⟨⟨(R u28 Z554 28),(R Z4840 u100 100),Z7518,(R u28 Z554 28)⟩,⟨(R u1 Z1663 1),Z5214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),(R Z5558 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,(R Z6288 u77 77),Z3763,Z3763⟩⟩,⟨⟨Z904,Z4939,Z7802,Z904⟩,⟨Z1879,(R Z5311 u127 127),Z1879,Z1879⟩,⟨Z2825,(R Z5649 u127 127),Z2825,Z2825⟩,⟨Z4095,(R Z6708 u111 111),Z4095,Z4095⟩⟩,⟨⟨Z1067,Z5060,Z1067,Z1067⟩,⟨(R u121 Z2115 121),Z5386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z5756,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨(R (R Z4491 u100 100) u114 114),Z6861,(R (R Z4491 u100 100) u114 114),(R (R Z4491 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4603,Z6889,(R u65 Z23 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5081,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2173,(R Z5411 u127 127),Z2173,Z2173⟩,⟨Z3339,(R Z5787 u127 127),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),Z4786,(R (R (R Z7179 u75 75) u77 77) u95 95),(R u7 Z344 7)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),Z5154,(R (R (R Z1390 u75 75) u92 92) u95 95),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨(R u126 Z2384 126),Z5484,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3615,Z6024,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z689 80),Z4869,(R Z7597 u95 95),(R u80 Z689 80)⟩,⟨Z1743,Z5244,Z1743,Z1743⟩,⟨Z2663,(R Z5590 u100 100),Z2663,Z2663⟩,⟨Z3823,(R Z6460 u95 95),Z3823,Z3823⟩⟩,⟨⟨Z970,(R Z4979 u100 100),Z7845,Z970⟩,⟨(R Z1946 u46 46),Z5336,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2888,(R Z5680 u100 100),Z2888,Z2888⟩,⟨Z4227,(R Z6750 u75 75),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4679 u114 114),(R Z6919 u77 77),(R u65 Z66 65)⟩,⟨Z1197,Z5098,Z1197,Z1197⟩,⟨Z2210,(R Z5431 u100 100),Z2210,Z2210⟩,⟨Z3422,Z5811,Z3422,Z3422⟩⟩,⟨⟨Z472,Z4803,(R Z7265 u75 75),Z472⟩,⟨(R (R u28 Z1417 28) u60 60),Z5174,(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,⟨(R Z2427 u15 15),(R Z5505 u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3690,Z6116,Z3690,Z3690⟩⟩,⟨⟨Z811,(R Z4889 u114 114),Z7626,Z811⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5268,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u124 Z2701 124),Z5612,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3882,(R Z6580 u95 95),Z3882,Z3882⟩⟩,⟨⟨(R u28 Z988 28),Z5013,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1987 7),(R Z5355 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R Z5711 u114 114),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4347 u114 114),Z6802,(R Z4347 u114 114),(R Z4347 u114 114)⟩⟩⟩,⟨⟨⟨Z164,(R Z4745 u114 114),Z7011,Z164⟩,⟨Z1235,Z5118,Z1235,Z1235⟩,⟨Z2249,(R (R Z5448 u100 100) u114 114),Z2249,Z2249⟩,⟨Z3503,(R Z5839 u114 114),Z3503,Z3503⟩⟩,⟨⟨Z491,Z4827,(R (R Z7364 u77 77) u95 95),Z491⟩,⟨Z1564,Z5199,Z1564,Z1564⟩,⟨Z2530,(R Z5527 u100 100),Z2530,Z2530⟩,⟨Z3735,(R Z6232 u75 75),Z3735,Z3735⟩⟩,⟨⟨Z873,Z4912,(R Z7771 u95 95),Z873⟩,⟨Z1830,(R Z5292 u114 114),Z1830,Z1830⟩,⟨(R Z2770 u118 118),(R Z5632 u114 114),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4031,Z6656,Z4031,Z4031⟩⟩,⟨⟨Z1019,Z5039,Z1019,Z1019⟩,⟨Z2070,Z5373,Z2070,Z2070⟩,⟨(R u57 Z3033 57),(R Z5738 u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4431,Z6837,Z4431,Z4431⟩⟩⟩,⟨⟨⟨Z291,(R Z4762 u114 114),Z7103,Z291⟩,⟨(R u28 Z1302 28),(R Z5135 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2290 u100 100),Z5466,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3579,(R Z5870 u127 127),Z3579,Z3579⟩⟩,⟨⟨(R u28 Z562 28),(R Z4846 u100 100),Z7541,(R u28 Z562 28)⟩,⟨(R u65 Z1692 65),Z5218,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5563,Z2623,Z2623⟩,⟨Z3776,(R Z6368 u95 95),Z3776,Z3776⟩⟩,⟨⟨(R Z914 u114 114),Z4943,(R Z7812 u111 111),(R Z914 u114 114)⟩,⟨Z1895,Z5317,Z1895,Z1895⟩,⟨Z2833,(R Z5655 u100 100),Z2833,Z2833⟩,⟨(R Z4119 u127 127),(R Z6722 u95 95),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R Z1074 u69 69),Z5064,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2123 121),(R Z5391 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z5762 u114 114),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4523,(R Z6866 u111 111),Z4523,Z4523⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4623,Z6894,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1135 7),Z5085,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),Z5418,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3355,Z5792,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),Z4790,(R Z7208 u75 75),(R u1 Z398 1)⟩,⟨(R u28 Z1395 28),(R Z5159 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2391 126),Z5489,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R Z6040 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z4875 u127 127),(R Z7603 u95 95),(R (R Z703 u77 77) u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5252 u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2667,(R Z5594 u100 100),Z2667,Z2667⟩,⟨Z3835,Z6476,Z3835,Z3835⟩⟩,⟨⟨Z974,(R Z4985 u114 114),Z974,Z974⟩,⟨Z1959,Z5342,Z1959,Z1959⟩,⟨Z2914,(R (R Z5686 u100 100) u127 127),Z2914,Z2914⟩,⟨Z4271,(R Z6756 u75 75),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4707 u127 127),(R Z6925 u77 77),(R u65 Z70 65)⟩,⟨Z1205,(R Z5103 u100 100),Z1205,Z1205⟩,⟨Z2215,Z5435,Z2215,Z2215⟩,⟨Z3430,Z5820,Z3430,Z3430⟩⟩,⟨⟨Z479,(R Z4807 u114 114),(R Z7273 u75 75),Z479⟩,⟨Z1461,(R Z5179 u114 114),Z1461,Z1461⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5512,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3708,(R (R Z6172 u75 75) u77 77),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),Z4895,(R Z7630 u111 111),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5273,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u54 Z2720 54),Z5617,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3886,(R Z6596 u95 95),Z3886,Z3886⟩⟩,⟨⟨Z997,Z5017,Z997,Z997⟩,⟨(R u7 Z1995 7),(R Z5359 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z5717,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4367 u127 127),(R Z6809 u95 95),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4750 u127 127),Z7018,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1265 121),Z5122,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2257,(R (R Z5453 u100 100) u127 127),Z2257,Z2257⟩,⟨Z3519,(R Z5846 u127 127),Z3519,Z3519⟩⟩,⟨⟨(R Z515 u15 15),Z4831,Z7490,(R Z515 u15 15)⟩,⟨(R Z1577 u15 15),Z5203,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2550 121),Z5534,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3741,(R Z6252 u77 77),Z3741,Z3741⟩⟩,⟨⟨Z882,Z4916,(R Z7778 u95 95),Z882⟩,⟨Z1834,(R Z5298 u114 114),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5638 u114 114),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4063,Z6672,Z4063,Z4063⟩⟩,⟨⟨Z1023,(R Z5044 u114 114),Z1023,Z1023⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5377,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z5743,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,⟨(R Z4447 u114 114),(R Z6852 u95 95),(R Z4447 u114 114),(R Z4447 u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4767 u127 127),Z7145,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5140,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5470,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3586,(R Z5968 u77 77),Z3586,Z3586⟩⟩,⟨⟨Z587,(R Z4853 u114 114),(R Z7549 u111 111),Z587⟩,⟨(R u65 Z1700 65),Z5227,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z5569,Z2637,Z2637⟩,⟨Z3784,(R Z6392 u111 111),Z3784,Z3784⟩⟩,⟨⟨Z938,Z4948,(R Z7820 u111 111),Z938⟩,⟨Z1905,(R Z5321 u114 114),Z1905,Z1905⟩,⟨Z2850,(R (R Z5662 u100 100) u127 127),Z2850,Z2850⟩,⟨(R Z4167 u114 114),Z6726,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩,⟨⟨Z1079,Z5068,Z1079,Z1079⟩,⟨Z2131,(R Z5396 u127 127),Z2131,Z2131⟩,⟨(R (R Z3232 u61 61) u64 64),Z5769,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4539,Z6874,Z4539,Z4539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33160 ok33160)
