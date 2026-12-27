import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139652607492186) (lf 155653) (lf 155653)) (node (lf 11611234445) (lf 126450682888256) (lf 11611234445) (lf 11611234445)) (node (lf 53332287332425) (lf 7969849220534656024624) (lf 53332287332425) (lf 53332287332425)) (lf 3482023)) (node (node (lf 112709673787525) (lf 918820090991411228) (lf 112709673787525) (lf 112709673787525)) (node (lf 1414164371814629402) (lf 9150539935839179931724) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7181475939) (lf 98965106638900)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 8191102041038283653128) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114734799) (lf 1080983766665396314)) (node (node (lf 125906229436549) (lf 112155286831158) (lf 125906229436549) (lf 125906229436549)) (node (lf 62127843418185) (lf 720658410730946582) (lf 62127843418185) (lf 62127843418185)) (lf 3227913) (lf 136351522422836))) (node (node (node (lf 1597603) (lf 7822176177757792567324) (lf 1597603) (lf 1597603)) (node (lf 1564847) (lf 1144030862041055296) (lf 1564847) (lf 1564847)) (node (lf 52232909840411) (lf 7674737355146901635140) (lf 52232909840411) (lf 52232909840411)) (lf 3473791)) (node (node (lf 1695879) (lf 8486457122796149047324) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 9150593983432754987092) (lf 35738356244535) (lf 35738356244535)) (lf 1603336999258325028) (lf 102263909990454)) (node (node (lf 18143888187405) (lf 9371900847131911159852) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 882780300735184904) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792259289136) (lf 98966515908636)) (node (node (lf 1384489) (lf 1008918473160097846) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 891795196571336726) (lf 6107619411) (lf 6107619411)) (lf 3309861) (lf 12482773050))) (node (node (node (lf 13221798021) (lf 8486313007608072929308) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 1144042956669141056) (lf 3959873587) (lf 3959873587)) (lf 794653) (lf 15033491552)) (node (node (lf 11879587985) (lf 9150620974244193681436) (lf 11879587985) (lf 11879587985)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (lf 15503777959) (lf 1080966174479351866)) (node (node (lf 10625612834976808796176) (lf 1116991671687970868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129206375243971) (lf 6272586616372495335436) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479) (lf 98967321215016)) (node (node (lf 97318121808009) (lf 1144031961552699446) (lf 97318121808009) (lf 97318121808009)) (node (lf 117112149942421) (lf 7969885240535582031904) (lf 117112149942421) (lf 117112149942421)) (lf 3547567) (lf 15704342592))) (node (node (node (lf 92368171745412) (lf 1144000075715231772) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228309015) (lf 1144031961552699464) (lf 4228309015) (lf 4228309015)) (lf 140202699612375) (lf 774711504212951080)) (node (node (lf 10182836931262867980292) (lf 1035920280117575720) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 117111747289221) (lf 7305604282303086018568) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642281) (lf 954875280248963148)) (node (node (lf 8338730055520019054755) (lf 8265123228703135580212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713499443340) (lf 7674737324360576057356) (lf 112713499443340) (lf 112713499443340)) (lf 1693419988264484952) (lf 119858310889516)) (node (node (lf 129205167022243) (lf 918836583665762362) (lf 129205167022243) (lf 129205167022243)) (node (lf 122609976631495) (lf 7969849215037097885734) (lf 122609976631495) (lf 122609976631495)) (lf 3457381) (lf 136353133035596)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1008918473160097856) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 7969876249829001691198) (lf 123709622509781) (lf 123709622509781)) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 7896125283639350624284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824091) (lf 9150593979034708475980) (lf 12550824091) (lf 12550824091)) (lf 15369789635) (lf 918833289358835764)) (node (node (lf 85232590957989897410068490) (lf 1008900880973873196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 7305676339897124077576) (lf 48933166964805) (lf 48933166964805)) (lf 15772475567) (lf 1144037459715145824)) (node (node (lf 8412526040113556504708) (lf 125351036977206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353743) (lf 7969741119849947774998) (lf 132506252353743) (lf 132506252353743)) (lf 3211535) (lf 589878))) (node (node (node (lf 2483101701) (lf 7527046286976412385308) (lf 2483101701) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 1053962166686400576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410684874907) (lf 7969930296323065118788) (lf 120410684874907) (lf 120410684874907)) (lf 10470121500)) (node (node (lf 2214731789) (lf 8412679153700431380508) (lf 2214731789) (lf 2214731789)) (node (lf 12819316910) (lf 8412697199984778100822) (lf 12819316910) (lf 12819316910)) (lf 125909249589412) (lf 117656804573238)) (node (node (lf 10805813403) (lf 9150620983040286703660) (lf 10805813403) (lf 10805813403)) (node (lf 48933703852041) (lf 8191246156226359771144) (lf 48933703852041) (lf 48933703852041)) (lf 974899) (lf 10469572636)) (node (node (lf 3288670247) (lf 963886874261880886) (lf 3288670247) (lf 3288670247)) (node (lf 14295916691) (lf 7010528444612839030810) (lf 14295916691) (lf 14295916691)) (lf 3244331) (lf 119859250413626))) (node (node (node (lf 581639) (lf 837755296490635292) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 963882476215304264) (lf 12550824099) (lf 12550824099)) (lf 12839366270349736509468) (lf 16644137080)) (node (node (lf 1812111379) (lf 7822230227550390878248) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 6051162634893771505672) (lf 14161633475) (lf 14161633475)) (lf 57731273498697) (lf 117656804573248)) (node (node (lf 15033704592) (lf 7822338320538517733428) (lf 15033704592) (lf 15033704592)) (node (lf 8043708269824413548682) (lf 7010483400919983849484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800631) (lf 11274879016)) (node (node (lf 96768366002312) (lf 1035951066443415606) (lf 96768366002312) (lf 96768366002312)) (node (lf 117112082825364) (lf 747687705076613156) (lf 117112082825364) (lf 117112082825364)) (lf 3195211) (lf 13690830920))) (node (node (node (lf 221195) (lf 9371783744745506291740) (lf 221195) (lf 221195)) (node (lf 3691421737) (lf 1144037459110920264) (lf 3691421737) (lf 3691421737)) (lf 1144037465621446862) (lf 837761898996252712)) (node (node (lf 117108525670533) (lf 8265060171711282511912) (lf 117108525670533) (lf 117108525670533)) (node (lf 954875284410613892) (lf 6272631650169745866760) (lf 954875284410613892) (lf 954875284410613892)) (lf 199018786078762) (lf 1026932874287022156)) (node (node (lf 55528894308389) (lf 8855446060660679245876) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448519) (lf 7010456383720266088468) (lf 14027448519) (lf 14027448519)) (lf 2040024) (lf 102266661453876)) (node (node (lf 8633913991695749628042) (lf 1035930175722225722) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191327264458147414166) (lf 891803992664358950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408231) (lf 125358553464916)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 963886874261880896) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454570708) (lf 8191246185913173721150) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473785)) (node (node (lf 81605370723245044590002182) (lf 8633995046589074866204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855786745484361882) (lf 9150621000632472748108) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007331) (lf 981883684142137396)) (node (node (lf 837755303000948874) (lf 918828887084367916) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 57729796874311) (lf 7305766411889671651336) (lf 57729796874311) (lf 57729796874311)) (lf 1144046262452797614) (lf 1053968765970890854)) (node (node (lf 88859811084653856798556166) (lf 139646432968758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353681) (lf 7010555464011580047382) (lf 132506252353681) (lf 132506252353681)) (lf 3227925) (lf 14630469686))) (node (node (node (lf 10000343173) (lf 9150359765465805717532) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833297) (lf 1080987063388209216) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410617757850) (lf 8191291226307494019142) (lf 120410617757850) (lf 120410617757850)) (lf 1105984)) (node (node (lf 3288604689) (lf 9150566931048665137180) (lf 3288604689) (lf 3288604689)) (node (lf 4362592289) (lf 9372062999808240975958) (lf 4362592289) (lf 4362592289)) (lf 57731273252903) (lf 136348502523958)) (node (node (lf 10805813389) (lf 1008905279020384308) (lf 10805813389) (lf 10805813389)) (node (lf 1663051) (lf 936823496263729160) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 119857237147676)) (node (node (lf 2751766537) (lf 1035944469373550646) (lf 2751766537) (lf 2751766537)) (node (lf 14698569923) (lf 7010528447911373914144) (lf 14698569923) (lf 14698569923)) (lf 3473717) (lf 589888))) (node (node (node (lf 1630343) (lf 963856087936057372) (lf 1630343) (lf 1630343)) (node (lf 1387137825643986964) (lf 963886874261880904) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825498701911) (lf 85771235688476)) (node (node (lf 12013707411) (lf 1008898681950617640) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 7010393326728413020168) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 112159246352456)) (node (node (lf 11476967587) (lf 8043735278220454035508) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 765688909446594572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114800375) (lf 126455112319016)) (node (node (lf 32438613270563) (lf 1144037459110920246) (lf 32438613270563) (lf 32438613270563)) (node (lf 52232641372183) (lf 7231979450987862016036) (lf 52232641372183) (lf 52232641372183)) (lf 3277149) (lf 15301640264))) (node (node (node (lf 1269899) (lf 963856087936139292) (lf 1269899) (lf 1269899)) (node (lf 8120623145) (lf 1080990361923141704) (lf 8120623145) (lf 8120623145)) (lf 123710025179297) (lf 981877087072370728)) (node (node (lf 954848892909928580) (lf 9150539916047970631720) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1026937276964839556) (lf 6272640657369000624136) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 129207784521898) (lf 1117009265149542484)) (node (node (lf 125905424130211) (lf 9150666023434607001652) (lf 125905424130211) (lf 125905424130211)) (node (lf 14966972619) (lf 7010528441314304147476) (lf 14966972619) (lf 14966972619)) (lf 1720444884563509310) (lf 116560312827956)) (node (node (lf 24741897609229) (lf 9371864826031473524794) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 7305766430581369323562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391851) (lf 119861129461846)))) (node (node (node (node (lf 1335435) (lf 139654620758136) (lf 1335435) (lf 1335435)) (node (lf 1450159) (lf 1035944469373550656) (lf 1450159) (lf 1450159)) (node (lf 136354476007636) (lf 936853183077679166) (lf 136354476007636) (lf 136354476007636)) (lf 3359103)) (node (node (lf 1695889) (lf 7896161312436369653788) (lf 1695889) (lf 1695889)) (node (lf 1482925) (lf 9150566961834990714964) (lf 1482925) (lf 1482925)) (lf 1876069) (lf 1080962875944468532)) (node (node (lf 1286173) (lf 1144008871808335916) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 855758702970912776) (lf 57729259986953) (lf 57729259986953)) (lf 1144042963649282222) (lf 1144042957541720170)) (node (node (lf 783718705347707014) (lf 131948912115766) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1080987069898670224) (lf 8191210135125922136086) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277083) (lf 15704342582))) (node (node (node (lf 11074117765) (lf 7527082315773431414812) (lf 11074117765) (lf 11074117765)) (node (lf 1080961229026295952) (lf 1080989262411497536) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 745549) (lf 972891875701358672) (lf 745549) (lf 745549)) (lf 13691314252)) (node (node (lf 14026940557) (lf 9371954881531346681884) (lf 14026940557) (lf 14026940557)) (node (lf 5033746499) (lf 9371954915616207143002) (lf 5033746499) (lf 5033746499)) (lf 15504007367) (lf 102263910105146)) (node (node (lf 4228112411) (lf 8264979113515059462196) (lf 4228112411) (lf 4228112411)) (node (lf 113813212455107) (lf 6272559594774731063308) (lf 113813212455107) (lf 113813212455107)) (lf 135255098540210) (lf 128653330300956)) (node (node (lf 7046766601) (lf 1144030862041055286) (lf 7046766601) (lf 7046766601)) (node (lf 5973385285) (lf 7969849211738563002400) (lf 5973385285) (lf 5973385285)) (lf 3522875) (lf 14630469696))) (node (node (node (lf 92918464454789) (lf 1035913683047727132) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517749035156) (lf 981902372551442504) (lf 99517749035156) (lf 99517749035156)) (lf 123710025195727) (lf 1008892087766876188)) (node (node (lf 14161240211) (lf 7822257249148155150376) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 7305586267904576503816) (lf 117111747289283) (lf 117111747289283)) (lf 62129454227529) (lf 125353654517832)) (node (node (lf 12013854883) (lf 8634031088580233429044) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 7674701295563557027852) (lf 114912724082829) (lf 114912724082829)) (lf 17114783959) (lf 11543248940)) (node (node (lf 90067113590792198824411146) (lf 1144040757645852726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122610110881991) (lf 7010528451209908797478) (lf 122610110881991) (lf 122610110881991)) (lf 3514795) (lf 17046683720))) (node (node (node (lf 42333143932933) (lf 1035913683047809052) (lf 42333143932933) (lf 42333143932933)) (node (lf 8120705065) (lf 8265096220299510841420) (lf 8120705065) (lf 8120705065)) (lf 123709957996704) (lf 810742500255236140)) (node (node (lf 10256632915856606773254) (lf 9371954888128416448552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 118211393151171) (lf 7305658325498614562824) (lf 118211393151171) (lf 118211393151171)) (lf 16175161519) (lf 1035945571099918422)) (node (node (lf 99517145063557) (lf 1026922976333217846) (lf 99517145063557) (lf 99517145063557)) (node (lf 1827023) (lf 8191210134026410508308) (lf 1827023) (lf 1827023)) (lf 3195139) (lf 125356405981236)) (node (node (lf 1351106279510409228) (lf 9371981919621785370682) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882133) (lf 855777394668585002) (lf 66526426882133) (lf 66526426882133)) (lf 3375473) (lf 136353804124246))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (node (lf 11879686309) (lf 131948912115776) (lf 11879686309) (lf 11879686309)) (node (lf 66526963769429) (lf 855780693203468336) (lf 66526963769429) (lf 66526963769429)) (lf 3359091)) (node (node (lf 112710479126669) (lf 954848888547246108) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414162721943142426) (lf 9371900864724097204300) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7181492323) (lf 98965106720820)) (node (node (lf 50031738724379) (lf 837764092583657516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035945575865442438) (lf 747672311913824264) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17114734767) (lf 1117012563684425818)) (node (node (lf 6641602578041397330052) (lf 116553870213174) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62128917192777) (lf 6125057705276382412822) (lf 62128917192777) (lf 62128917192777)) (lf 3293449) (lf 139650057355316))) (node (node (node (lf 7158066364012550996100) (lf 8264898035527627112476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1008923970718318656) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 7969885260326791331908) (lf 122610245066955) (lf 122610245066955)) (lf 3506559)) (node (node (lf 1695919) (lf 8855392004271011168284) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 8486529211176512684116) (lf 69823350956091) (lf 69823350956091)) (lf 1603338648727093284) (lf 9060220982)) (node (node (lf 2214830101) (lf 8265123224305089069100) (lf 2214830101) (lf 2214830101)) (node (lf 48933166948361) (lf 7453376393276635529224) (lf 48933166948361) (lf 48933166948361)) (lf 16174948529) (lf 10469425180)) (node (node (lf 26940786663461) (lf 1026932871938015286) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 6125039693076896153626) (lf 14430150867) (lf 14430150867)) (lf 3211559) (lf 12482838586))) (node (node (node (lf 7231862348606289805445) (lf 8633886960198017777692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550840499) (lf 1117024657037197376) (lf 12550840499) (lf 12550840499)) (lf 696397) (lf 15033524320)) (node (node (lf 14027071633) (lf 9150359772062875484200) (lf 14027071633) (lf 14027071633)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590) (lf 1116994971498381370)) (node (node (lf 10805805200) (lf 918833285130944564) (lf 10805805200) (lf 10805805200)) (node (lf 129207314784459) (lf 7010456379322219577356) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447) (lf 11274731560)) (node (node (lf 792726454291169416) (lf 1008926169741606966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307415701) (lf 7969930276531855818784) (lf 119311307415701) (lf 119311307415701)) (lf 3162439) (lf 16107044928))) (node (node (node (lf 92368641532038) (lf 837755296893321244) (lf 92368641532038) (lf 92368641532038)) (node (lf 3691307031) (lf 1008926169741606984) (lf 3691307031) (lf 3691307031)) (lf 1008928926708973774) (lf 810740301231980584)) (node (node (lf 10182981046450943836164) (lf 1080956277062369320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840311429) (lf 6125039683181291503624) (lf 125907840311429) (lf 125907840311429)) (lf 66527500509225) (lf 954875280517398604)) (node (node (lf 1351717) (lf 8412724202890844700724) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 5682272796012252938260) (lf 114362968211596) (lf 114362968211596)) (lf 16712122584) (lf 123156845821996)) (node (node (lf 6862972516324592599178) (lf 954865381221597242) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804653068487) (lf 8191210143922015158310) (lf 135804653068487) (lf 135804653068487)) (lf 3506533) (lf 117661971955796)))) (node (node (node (node (lf 1138821) (lf 136354475212896) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 1026932871938015296) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043093) (lf 882809987549134910) (lf 136903762043093) (lf 136903762043093)) (lf 3375481)) (node (node (lf 7527046280383705464964) (lf 8265060165114212745244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550758555) (lf 9371954907919625748556) (lf 12550758555) (lf 12550758555)) (lf 15369789603) (lf 954862086109429812)) (node (node (lf 120407060603027) (lf 1144008871808253996) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 7010555456314998652936) (lf 57729259987013) (lf 57729259987013)) (lf 17114685647) (lf 1053967666459263076)) (node (node (lf 8412526040113757855876) (lf 126450682822710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 132506252353741) (lf 8191102048734865047574) (lf 132506252353741) (lf 132506252353741)) (lf 3260687) (lf 13690830902))) (node (node (node (lf 1409392645) (lf 7822194192156302082076) (lf 1409392645) (lf 1409392645)) (node (lf 132503030849709) (lf 1026943867054456896) (lf 132503030849709) (lf 132503030849709)) (node (lf 122060489244874) (lf 936856481612562500) (lf 122060489244874) (lf 122060489244874)) (lf 12080701492)) (node (node (lf 3288473613) (lf 8486466129995403804700) (lf 3288473613) (lf 3288473613)) (node (lf 17047216314) (lf 9150566962934502342742) (lf 17047216314) (lf 17047216314)) (lf 125909249589412) (lf 125353386082358)) (node (node (lf 10537361557) (lf 9150666019036560490540) (lf 10537361557) (lf 10537361557)) (node (lf 57729796874249) (lf 891787499989942280) (lf 57729796874249) (lf 57729796874249)) (lf 1666396739890462770) (lf 112160655638556)) (node (node (lf 2751782921) (lf 981901273039798326) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 7010555466210603302938) (lf 14698602707) (lf 14698602707)) (lf 3375405) (lf 123157785346106))) (node (node (node (lf 1122439) (lf 85766202376220) (lf 1122439) (lf 1122439)) (node (lf 12550824083) (lf 1008918473160097864) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 17046757502)) (node (node (lf 1812127763) (lf 9150395800859894513704) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 6124949611188743929864) (lf 15235375299) (lf 15235375299)) (lf 57731273498665) (lf 136348502523968)) (node (node (lf 2885984291) (lf 8265060178308352278580) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 7010501415318493364236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986798679) (lf 116559507521576)) (node (node (lf 96768365985928) (lf 1053965465221333046) (lf 96768365985928) (lf 96768365985928)) (node (lf 118761551593620) (lf 765702103586127908) (lf 118761551593620) (lf 118761551593620)) (lf 3260747) (lf 14227767368))) (node (node (node (lf 352267) (lf 85766739329052) (lf 352267) (lf 352267)) (node (lf 8120623157) (lf 1035953265466703944) (lf 8120623157) (lf 8120623157)) (lf 1144036915530088654) (lf 92368305389608)) (node (node (lf 117110136348821) (lf 8043735271623384268840) (lf 117110136348821) (lf 117110136348821)) (node (lf 1026932878448541828) (lf 6493992579054663139336) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1630361895557480490) (lf 1117004867103031372)) (node (node (lf 55528894341157) (lf 9150593965840568942644) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 6125039689778361270292) (lf 14966989007) (lf 14966989007)) (lf 2089087) (lf 12080119860)) (node (node (lf 1417261) (lf 1053944574500143162) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 7010555475006696325162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424615) (lf 128657088397396)))) (node (node (node (node (lf 1138823) (lf 136354877866086) (lf 1138823) (lf 1138823)) (node (lf 11879702699) (lf 981901273039798336) (lf 11879702699) (lf 11879702699)) (node (lf 123159866687700) (lf 891817186803892286) (lf 123159866687700) (lf 123159866687700)) (lf 3187075)) (node (node (lf 1187979) (lf 8855355975473992138780) (lf 1187979) (lf 1187979)) (node (lf 1532085) (lf 8265105231896812109908) (lf 1532085) (lf 1532085)) (lf 15772442819) (lf 1008905281906409524)) (node (node (lf 981886983818403978) (lf 954857684640202796) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 44535120453641) (lf 7453340364479616499720) (lf 44535120453641) (lf 44535120453641)) (lf 1080992568866095278) (lf 1117019160754192486)) (node (node (lf 96218610196643) (lf 116553870278710) (lf 96218610196643) (lf 96218610196643)) (node (lf 1080987069898670284) (lf 792716004769005590) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3162391) (lf 15033172022))) (node (node (node (lf 11074084997) (lf 810733698457960476) (lf 11074084997) (lf 11074084997)) (node (lf 132503030800529) (lf 1117015860944044096) (lf 132503030800529) (lf 132503030800529)) (node (lf 999919527894007962) (lf 936857581124190278) (lf 999919527894007962) (lf 999919527894007962)) (lf 1138752)) (node (node (lf 9731940489) (lf 9371927859933582409756) (lf 9731940489) (lf 9731940489)) (node (lf 35738356162593) (lf 8412724223781565628506) (lf 35738356162593) (lf 35738356162593)) (lf 13208400238713586335814) (lf 136348770959414)) (node (node (lf 720662262378037388) (lf 1080962874132054068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 972852293282758664) (lf 58829979623499) (lf 58829979623499)) (lf 1859795) (lf 123155772080156)) (node (node (lf 7046766629) (lf 1053958868151468086) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 7969786161343779700768) (lf 14698569875) (lf 14698569875)) (lf 3359035) (lf 13690830912))) (node (node (node (lf 1122313) (lf 981870486713974812) (lf 1122313) (lf 1122313)) (node (lf 12148170917) (lf 1008922871206674504) (lf 12148170917) (lf 12148170917)) (lf 69825364451415) (lf 918820095219302428)) (node (node (lf 14161191059) (lf 1035920280117493800) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 6124994647185017716744) (lf 55530505183301) (lf 55530505183301)) (lf 66527500754985) (lf 117656804573256)) (node (node (lf 12013838499) (lf 8265096207105371308084) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 7010555458514021908492) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 136350717116456)) (node (node (lf 58827831877675) (lf 1080989262411497526) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 7305766427282834440228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211615) (lf 15435874376))) (node (node (node (lf 1400971) (lf 981870486714056732) (lf 1400971) (lf 1400971)) (node (lf 4362510377) (lf 1117019159478976584) (lf 4362510377) (lf 4362510377)) (lf 123709622460577) (lf 1053934681110429736)) (node (node (lf 954862087519248530) (lf 9371900844932887904296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 56630687899719) (lf 6494001586253917896712) (lf 56630687899719) (lf 56630687899719)) (lf 16175161575) (lf 981902375571374166)) (node (node (lf 125906229436579) (lf 102259413696566) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695947) (lf 7231979442191768993812) (lf 1695947) (lf 1695947)) (lf 17114783967) (lf 117659824472116)) (node (node (lf 26941055082509) (lf 8265096210403906191418) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 7453340383171314171946) (lf 1777753) (lf 1777753)) (lf 3441003) (lf 123159664394326)))) (node (node (node (node (lf 1597579) (lf 756690502929416220) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1053958868151468096) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8191327250706466537534) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1433739) (lf 8043735265026314502172) (lf 1433739) (lf 1433739)) (node (lf 1482909) (lf 8412724220483030745172) (lf 1482909) (lf 1482909)) (lf 1603338648727339076) (lf 1116991672695062580)) (node (node (lf 18143888236565) (lf 7822338316140471222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 7305793433487435923464) (lf 48933703852101) (lf 48933703852101)) (lf 1974385) (lf 1117024658312331376)) (node (node (lf 8486285992611741450374) (lf 139646433034294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080987069898653840) (lf 855766399552307222) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3326235) (lf 16107044918))) (node (node (node (lf 13221601413) (lf 7822230220953321111580) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1144039658134208576) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 999913473465630800) (lf 745501) (lf 745501)) (lf 14228185172)) (node (node (lf 10805715081) (lf 8486529180390187106332) (lf 10805715081) (lf 10805715081)) (node (lf 13356277955) (lf 9372063002007264231514) (lf 13356277955) (lf 13356277955)) (lf 15504007335) (lf 1026922978950807610)) (node (node (lf 4228112407) (lf 954862082686713908) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 7010429357724455305228) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 131951865233436)) (node (node (lf 97318121824421) (lf 1008923970718318646) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933972254741) (lf 8191210140623480274976) (lf 48933972254741) (lf 48933972254741)) (lf 3350935) (lf 15033172032))) (node (node (node (lf 756683911430455428) (lf 1053928081825644572) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228309043) (lf 1008923970718318664) (lf 4228309043) (lf 4228309043)) (lf 140202833862875) (lf 1035913685531148316)) (node (node (lf 7748434236364146507923) (lf 8264979106917989695528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 7674521149379438624776) (lf 125907840311491) (lf 125907840311491)) (lf 62129454227497) (lf 131950724382792)) (node (node (lf 15235080355) (lf 8855392017465150701620) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 7969849200743446724620) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975) (lf 11543314476)) (node (node (lf 90068884478223274941366282) (lf 1117024657037197366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804653084887) (lf 792724800862027814) (lf 135804653084887) (lf 135804653084887)) (lf 3375461) (lf 116561923440716))) (node (node (node (lf 42334217805837) (lf 1053928081825726492) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 8412670172889455689804) (lf 1531963) (lf 1531963)) (lf 123709555343520) (lf 1035922481624170540)) (node (node (lf 10134634630) (lf 9150611973642008690728) (lf 10134634630) (lf 10134634630)) (node (lf 127008023044291) (lf 7453232278088559411208) (lf 127008023044291) (lf 127008023044291)) (lf 17114734823) (lf 1117010364661170262)) (node (node (lf 125906229469349) (lf 1035930175722176566) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 855765300040679444) (lf 1712209) (lf 1712209)) (lf 3293443) (lf 126455917625396)) (node (node (lf 97318390292645) (lf 9372062984415078187066) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 7231979457584931782704) (lf 53332287348809) (lf 53332287348809)) (lf 3408241) (lf 139652339056726))))) (node (node (node (node (node (lf 286739) (lf 126458870415456) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 139646433034304) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 7305793463174249873470) (lf 66526426865737) (lf 66526426865737)) (lf 3391859)) (node (node (lf 112710479093893) (lf 1008892084880998428) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819325083) (lf 8412697194487219961932) (lf 12819325083) (lf 12819325083)) (lf 15504023779) (lf 98965106786356)) (node (node (lf 85231410240267290920763402) (lf 94562295398444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486466157489704943750) (lf 6494019600652427411464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114685671) (lf 1144034161180262490)) (node (node (lf 8412526040113757855906) (lf 119852807749686) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 123709085573325) (lf 7010501420816051503126) (lf 123709085573325) (lf 123709085573325)) (lf 3195149) (lf 12482723894))) (node (node (node (lf 1089541) (lf 9150341751067296202780) (lf 1089541) (lf 1089541)) (node (lf 62126769446957) (lf 1008926169741606976) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 8191246189211708604484) (lf 122610245066907) (lf 122610245066907)) (lf 3539327)) (node (node (lf 927837190414745734) (lf 9150539909450900865052) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 69823350956087) (lf 9150611997831264501844) (lf 69823350956087) (lf 69823350956087)) (lf 15369781444) (lf 9060286518)) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259970569) (lf 7674737322161552801800) (lf 57729259970569) (lf 57729259970569)) (lf 16174940336) (lf 102265050841116)) (node (node (lf 2751782949) (lf 1053954470104891446) (lf 2751782949) (lf 2751782949)) (node (lf 14698586323) (lf 6272613645666841002010) (lf 14698586323) (lf 14698586323)) (lf 3309863) (lf 116560715481146))) (node (node (node (lf 73735) (lf 9150395794262824747036) (lf 73735) (lf 73735)) (node (lf 12148170915) (lf 1144050653250650176) (lf 12148170915) (lf 12148170915)) (lf 696349) (lf 15436144742)) (node (node (lf 14027202705) (lf 810740295527727144) (lf 14027202705) (lf 14027202705)) (node (lf 14161600707) (lf 9150666049822886068324) (lf 14161600707) (lf 14161600707)) (lf 62129454243941) (lf 1144016569262653498)) (node (node (lf 15033704604) (lf 954862082686779444) (lf 15033704604) (lf 15033704604)) (node (lf 129206509461699) (lf 6125039685380314759180) (lf 129206509461699) (lf 129206509461699)) (lf 8523800679) (lf 102265856147496)) (node (node (lf 96768366002340) (lf 1026940568519524406) (lf 96768366002340) (lf 96768366002340)) (node (lf 118761551708356) (lf 972865487422292000) (lf 118761551708356) (lf 118761551708356)) (lf 3227975) (lf 16643981376))) (node (node (node (lf 1138699) (lf 7822257242551085383708) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 1144034160575987784) (lf 34638307581975) (lf 34638307581975)) (lf 1144037465621479638) (lf 92368036872232)) (node (node (lf 117108525670547) (lf 1116985074618204200) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182341) (lf 7969714090555602108424) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 963882479503720524)) (node (node (lf 29140078370853) (lf 8486511179185817124916) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214727) (lf 6125012668180596998164) (lf 5302214727) (lf 5302214727)) (lf 2040054) (lf 136350985551916)) (node (node (lf 8633859947400709554314) (lf 1008908577555349562) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653068439) (lf 855775195645329446) (lf 135804653068439) (lf 135804653068439)) (lf 3539301) (lf 119860995244116)))) (node (node (node (node (lf 1204357) (lf 139653010145376) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1053954470104891456) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930391) (lf 7674737351848366751806) (lf 136904298930391) (lf 136904298930391)) (lf 3408249)) (node (node (lf 7527046286980976582794) (lf 8412634117704157593628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (lf 15772475619) (lf 963869285364187188)) (node (node (lf 120409073885339) (lf 837764092986343468) (lf 120409073885339) (lf 120409073885339)) (node (lf 40136939708425) (lf 792708308187611144) (lf 40136939708425) (lf 40136939708425)) (lf 17114685615) (lf 1080989264223535204)) (node (node (lf 56628540153895) (lf 131948912050230) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556881) (lf 747680008495218710) (lf 123709085556881) (lf 123709085556881)) (lf 3326223) (lf 14227767350))) (node (node (node (lf 2483134469) (lf 8412490002516081475612) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849705) (lf 1035951066443415616) (lf 132503030849705) (lf 132503030849705)) (node (lf 122060489244826) (lf 972885278631592004) (lf 122060489244826) (lf 122060489244826)) (lf 12080734260)) (node (node (lf 5435957261) (lf 8265123215508996046876) (lf 5435957261) (lf 5435957261)) (node (lf 17047216302) (lf 8412724221582542372950) (lf 17047216302) (lf 17047216302)) (lf 15369535652) (lf 126453166161974)) (node (node (lf 10537361549) (lf 98960341909556) (lf 10537361549) (lf 10537361549)) (node (lf 57730333745161) (lf 7969930263337716285448) (lf 57730333745161) (lf 57730333745161)) (lf 2023651) (lf 116558702215196)) (node (node (lf 7046766631) (lf 1008922871206674486) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 7231979445490303877146) (lf 14430134467) (lf 14430134467)) (lf 3522861) (lf 136351925076026))) (node (node (node (lf 1237127) (lf 918820090991263772) (lf 1237127) (lf 1237127)) (node (lf 1482805) (lf 1035940071326974024) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 756690508633669660)) (node (node (lf 10134659219) (lf 92363809013800) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (lf 66528037642343) (lf 136348770959424)) (node (node (lf 2886000675) (lf 9150503893848021368884) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 738667311682322444) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986798647) (lf 117659019165736)) (node (node (lf 1400875) (lf 1080987063388209206) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7010555471708161441828) (lf 1761367) (lf 1761367)) (lf 3342667) (lf 14362001480))) (node (node (node (lf 614411) (lf 918820090991345692) (lf 614411) (lf 614411)) (node (lf 4362526761) (lf 1080989262411497544) (lf 4362526761) (lf 4362526761)) (lf 1843297) (lf 92368037019688)) (node (node (lf 117110136283269) (lf 8265096200508301541416) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026937276495052932) (lf 7010501413119470108680) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772442827) (lf 1008922874092453972)) (node (node (lf 88253503491431971867082756) (lf 9371954894725486215220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712335) (lf 6272613642368306118676) (lf 1712335) (lf 1712335)) (lf 210015244697694) (lf 12080185396)) (node (node (lf 26941055131685) (lf 1116994970222854202) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 792726999885283370) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457383) (lf 136353669906516)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 1008922871206674496) (lf 11879702695) (lf 11879702695)) (node (lf 136354006221012) (lf 7969930293024530235454) (lf 136354006221012) (lf 136354006221012)) (lf 3219847)) (node (node (lf 1187975) (lf 9150503880653881835548) (lf 1187975) (lf 1187975)) (node (lf 1532077) (lf 8265123246295321624660) (lf 1532077) (lf 1532077)) (lf 15772442787) (lf 1035926879670681652)) (node (node (lf 8043618171440365453450) (lf 1008900880973955116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 7674701293364533772296) (lf 57730333745223) (lf 57730333745223)) (lf 1144046262452601006) (lf 1080992562758418538)) (node (node (lf 127004935774371) (lf 123151745351734) (lf 127004935774371) (lf 127004935774371)) (node (lf 1008921229322190992) (lf 7305766419586253045782) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293463) (lf 15301640246))) (node (node (node (lf 13221568645) (lf 810733699129049116) (lf 13221568645) (lf 13221568645)) (node (lf 797232803100295312) (lf 1144037459110920256) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 794715) (lf 972886378143219782) (lf 794715) (lf 794715)) (lf 1105992)) (node (node (lf 10805715085) (lf 8412724189696705167388) (lf 10805715085) (lf 10805715085)) (node (lf 4362477601) (lf 8634085152666482901082) (lf 4362477601) (lf 4362477601)) (lf 13208400238713586335782) (lf 139647037456438)) (node (node (lf 2214846491) (lf 1116991671687888948) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 999873891047030792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 125354795368476)) (node (node (lf 3288670217) (lf 1080980466318344246) (lf 3288670217) (lf 3288670217)) (node (lf 1744981) (lf 7231979448788838760480) (lf 1744981) (lf 1744981)) (lf 3391803) (lf 14227767360))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880850972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12148170901) (lf 1035944469373550664) (lf 12148170901) (lf 12148170901)) (lf 105785658223678075989245982) (lf 954848892238331932)) (node (node (lf 10403111059) (lf 1080956277062287400) (lf 10403111059) (lf 10403111059)) (node (lf 55531042054213) (lf 7010438362724686807048) (lf 55531042054213) (lf 55531042054213)) (lf 57731273269289) (lf 119856096297032)) (node (node (lf 15235063971) (lf 8412670159695316156468) (lf 15235063971) (lf 15235063971)) (node (lf 5167996997) (lf 792710507210866700) (lf 5167996997) (lf 5167996997)) (lf 16712130775) (lf 139649252048936)) (node (node (lf 58827831894059) (lf 1144039658134208566) (lf 58827831894059) (lf 58827831894059)) (node (lf 122610110882003) (lf 8191210142822503530532) (lf 122610110882003) (lf 122610110882003)) (lf 3244383) (lf 15704342600))) (node (node (node (lf 1663115) (lf 1008892084880932892) (lf 1663115) (lf 1663115)) (node (lf 8120705077) (lf 1117024657037197384) (lf 8120705077) (lf 8120705077)) (lf 123709958062288) (lf 1116985075893731368)) (node (node (lf 954862087049461892) (lf 8265123222106065813544) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98530627489893313900199942) (lf 7010510420318724866056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114734827) (lf 1026938371845161046)) (node (node (lf 99517413531813) (lf 954865381221548086) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966972615) (lf 7674701299961603538964) (lf 14966972615) (lf 14966972615)) (lf 17114587327) (lf 119858847760436)) (node (node (lf 1351106279510458404) (lf 9371900854828492554298) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287348821) (lf 7674701312056231444522) (lf 53332287348821) (lf 53332287348821)) (lf 3457387) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 756690503600504860) (lf 1335443) (lf 1335443)) (node (lf 1433771) (lf 1080980466318344256) (lf 1433771) (lf 1433771)) (node (lf 6376087627) (lf 972881980096708670) (lf 6376087627) (lf 6376087627)) (lf 3408255)) (node (node (lf 1695883) (lf 8265096193911231774748) (lf 1695883) (lf 1695883)) (node (lf 1417373) (lf 8486511196778003169364) (lf 1417373) (lf 1417373)) (lf 1603338648727339044) (lf 1116991672963498036)) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 7674728314962298044424) (lf 57729796874309) (lf 57729796874309)) (lf 202317723664464) (lf 1144050654123114616)) (node (node (lf 1035923583082487942) (lf 954875276826345526) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 7674728322658879438870) (lf 1728595) (lf 1728595)) (lf 3211553) (lf 16643981366))) (node (node (node (lf 11074183301) (lf 8043591149838238384156) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1080990361923141696) (lf 3691421747) (lf 3691421747)) (lf 794709) (lf 14362402902)) (node (node (lf 11879456905) (lf 9150611967044938924060) (lf 11879456905) (lf 11879456905)) (node (lf 13624713411) (lf 9371972933313251541088) (lf 13624713411) (lf 13624713411)) (lf 16577781959) (lf 1035930178205564986)) (node (node (lf 1318945) (lf 1008905279020466228) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 5682272791614206427148) (lf 129206509478091) (lf 129206509478091)) (lf 8523817079) (lf 136349911810076)) (node (node (lf 92919941079177) (lf 1035945568885194806) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530437) (lf 855771897110446112) (lf 119311307530437) (lf 119311307530437)) (lf 3473729) (lf 15301640256))) (node (node (node (lf 79174032212100) (lf 1080949679992520732) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691405335) (lf 1035945568885194824) (lf 3691405335) (lf 3691405335)) (lf 140202833862871) (lf 1080949681804935196)) (node (node (lf 1220629) (lf 92363809095720) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 6125012661583527231496) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738633) (lf 136348770959432)) (node (node (lf 12013887651) (lf 9150539922645040398388) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260804) (lf 8191210129628363997196) (lf 114362968260804) (lf 114362968260804)) (lf 1144050661371723990) (lf 116559775957036)) (node (node (lf 129205167038635) (lf 1144050653250650166) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610110881943) (lf 7231979452087373643814) (lf 122610110881943) (lf 122610110881943)) (lf 3391845) (lf 123158993305676))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548437532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 8486457149184428113996) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 1080958477897957420)) (node (node (lf 117657878806662) (lf 7822230229749414133804) (lf 117657878806662) (lf 117657878806662)) (node (lf 963883583311200390) (lf 7674593206973476683784) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175128783) (lf 1144031962157006934)) (node (node (lf 125905424130181) (lf 1116994970222805046) (lf 125905424130181) (lf 125905424130181)) (node (lf 62127843434569) (lf 7674737328758622568468) (lf 62127843434569) (lf 62127843434569)) (lf 3482023) (lf 128654940913716)) (node (node (lf 11611234469) (lf 116553870278720) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769431) (lf 7305766433879904206896) (lf 66526963769431) (lf 66526963769431)) (lf 3441009) (lf 123159932829786))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 128657893703776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 954875276826345536) (lf 11611185293) (lf 11611185293)) (node (lf 66526963769417) (lf 7674728344649111994430) (lf 66526963769417) (lf 66526963769417)) (lf 3424627)) (node (node (lf 112711552966797) (lf 7822338307344378200092) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824107) (lf 9150566957436944203852) (lf 12550824107) (lf 12550824107)) (lf 15772459235) (lf 98965375221812)) (node (node (lf 85232590831888008332066826) (lf 954857684640120876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 7010528434717234380808) (lf 44535120453701) (lf 44535120453701)) (lf 15772475599) (lf 1117015862219309152)) (node (node (lf 8412490009117514285188) (lf 123151745286198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132505178595533) (lf 7305658333195195957270) (lf 132505178595533) (lf 132505178595533)) (lf 3244301) (lf 524342))) (node (node (node (lf 872488965) (lf 774704901438930972) (lf 872488965) (lf 872488965)) (node (lf 62125695672337) (lf 1026940568519524416) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245001371) (lf 891820485338775620) (lf 122610245001371) (lf 122610245001371)) (lf 136348770959367)) (node (node (lf 1140957193) (lf 9371900838335818137628) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 9371999948313946046548) (lf 69823216705591) (lf 69823216705591)) (lf 15369781412) (lf 116557292929078)) (node (node (lf 88521223397517) (lf 9150611975841031946284) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333810761) (lf 7969885227341442498568) (lf 57730333810761) (lf 57730333810761)) (lf 974947) (lf 10469507100)) (node (node (lf 22542605918217) (lf 1144026463994478646) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 7010483408616565243930) (lf 14295916739) (lf 14295916739)) (lf 3195179) (lf 117660227125306))) (node (node (node (lf 319495) (lf 9371756723147742019612) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 954875276826345544) (lf 12148170899) (lf 12148170899)) (lf 630813) (lf 16644104312)) (node (node (lf 1204243) (lf 810740296198815784) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 116557292929088)) (node (node (lf 123156108116112) (lf 1008905279020531764) (lf 123156108116112) (lf 123156108116112)) (node (lf 129207314768067) (lf 6272613637970259607564) (lf 129207314768067) (lf 129207314768067)) (lf 8523800663) (lf 11274813480)) (node (node (lf 92919873962120) (lf 1026943867054456886) (lf 92919873962120) (lf 92919873962120)) (node (lf 118761551708308) (lf 7010510435711887654948) (lf 118761551708308) (lf 118761551708308)) (lf 3490121) (lf 17046683712))) (node (node (node (lf 106507) (lf 8264979100320919928860) (lf 106507) (lf 106507)) (node (lf 4362526773) (lf 1117015860944044104) (lf 4362526773) (lf 4362526773)) (lf 1144037465621479630) (lf 92368305307688)) (node (node (lf 117110136283283) (lf 954855485617012776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1026937276964839618) (lf 6125057697579801018376) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 199018786078794) (lf 981896878281670732)) (node (node (lf 55528357437477) (lf 8634085131775761973300) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 6272586620770541846548) (lf 14027448523) (lf 14027448523)) (lf 16712122584) (lf 12080037940)) (node (node (lf 8633913990596238000266) (lf 1026922976333267002) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002144061571270) (lf 7674737338654227218470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359079) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 131956697071716) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1144026463994478656) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 7969885257028256448574) (lf 136904298930389) (lf 136904298930389)) (lf 3449251)) (node (node (lf 7527046286980775231620) (lf 8486421093999130017820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 981883683873701940)) (node (node (lf 120409073868947) (lf 9371783753541599313964) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933703852103) (lf 7231979435594699227144) (lf 48933703852103) (lf 48933703852103)) (lf 1144046262452797646) (lf 1117018061242564708)) (node (node (lf 88858040197222780681601030) (lf 136347495432246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178579089) (lf 7010528442413815775254) (lf 132505178579089) (lf 132505178579089)) (lf 3195157) (lf 14362001462))) (node (node (node (lf 9463472261) (lf 8486276978811053899804) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833321) (lf 1053965465221333056) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060489179290) (lf 7969930297422576746566) (lf 122060489179290) (lf 122060489179290)) (lf 1105974)) (node (node (lf 2214731785) (lf 8412697168098940895260) (lf 2214731785) (lf 2214731785)) (node (lf 4362592305) (lf 9150593984532266614870) (lf 4362592305) (lf 4362592305)) (lf 1892455) (lf 128652189450294)) (node (node (lf 88521223348365) (lf 954862082686631988) (lf 88521223348365) (lf 88521223348365)) (node (lf 99135754527527676485877828) (lf 8191291192222633558024) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2023635) (lf 117658213859356)) (node (node (lf 57727112241161) (lf 1026937269984591926) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 7969849208440028119066) (lf 14430134419) (lf 14430134419)) (lf 3211569) (lf 139650460008506))) (node (node (node (lf 1368199) (lf 954848888547098652) (lf 1368199) (lf 1368199)) (node (lf 3557072917) (lf 1144026463994478664) (lf 3557072917) (lf 3557072917)) (lf 69825498701915) (lf 810733704162213916)) (node (node (lf 10403094675) (lf 954855485616865320) (lf 10403094675) (lf 10403094675)) (node (lf 55530236715075) (lf 6493884492663606050824) (lf 55530236715075) (lf 55530236715075)) (lf 62129454243913) (lf 139647037456448)) (node (node (lf 11208532131) (lf 7896161325630509187124) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 7010528436916257636364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986667575) (lf 123156577386536)) (node (node (lf 32438747504683) (lf 1117015860944044086) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106488855) (lf 792723701350400036) (lf 48934106488855) (lf 48934106488855)) (lf 3490135) (lf 15033172040))) (node (node (node (lf 1155211) (lf 954848888547180572) (lf 1155211) (lf 1155211)) (node (lf 8120705079) (lf 1117018059967332424) (lf 8120705079) (lf 8120705079)) (lf 123710025179345) (lf 963862688562855976)) (node (node (lf 810733704834072708) (lf 8486457129393218813992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412670172895966150788) (lf 738665112659066888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772246187) (lf 1026937272333533268)) (node (node (lf 99517145063587) (lf 9150611980239078457396) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (lf 210015244697662) (lf 112162266251316)) (node (node (lf 26941055131661) (lf 1144016568389795898) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 7231979454286396899370) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359083) (lf 139652204838996)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 1026937269984591936) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007638) (lf 8191291221909447508030) (lf 136354476007638) (lf 136354476007638)) (lf 3416479)) (node (node (lf 1433745) (lf 9371864809538799108124) (lf 1433745) (lf 1433745)) (node (lf 1532061) (lf 8634058127770183745620) (lf 1532061) (lf 1532061)) (lf 8634112179769926238370) (lf 1053941278180196404)) (node (node (lf 981886983751221386) (lf 1026915279751872556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964745) (lf 7969849198544423469064) (lf 48933166964745) (lf 48933166964745)) (lf 1144046262184165550) (lf 1117021359777448042)) (node (node (lf 127005338443943) (lf 126450682888246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1080978823360118928) (lf 7969849206241004863510) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195163) (lf 15435874358))) (node (node (node (lf 10000375941) (lf 810733699665920028) (lf 10000375941) (lf 10000375941)) (node (lf 1080961229026328720) (lf 1053967664244621376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 745557) (lf 999907975907491910) (lf 745557) (lf 745557)) (lf 1138760)) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047604256) (lf 9150593986731289870426) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 108203214755541699262988326) (lf 102263910039610)) (node (node (lf 2080595991) (lf 7822257255745224917044) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691) (lf 126454307012636)) (node (node (lf 7046832169) (lf 1117009263874179126) (lf 7046832169) (lf 7046832169)) (node (lf 5704933397) (lf 7674701306558673305632) (lf 5704933397) (lf 5704933397)) (lf 3473723) (lf 14362001472))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658768412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148056213) (lf 1144030862041055304) (lf 12148056213) (lf 12148056213)) (lf 123710025195735) (lf 981870490002604060)) (node (node (lf 12013756563) (lf 1116985074618122280) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 7231799291609604079624) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642341) (lf 125353386082376)) (node (node (lf 11476983971) (lf 8486457135990288580660) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 7231979437793722482700) (lf 114912724082885) (lf 114912724082885)) (lf 17114783975) (lf 98967589650476)) (node (node (lf 58827831861283) (lf 1080990361923141686) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311441748167) (lf 7674737337554715590692) (lf 119311441748167) (lf 119311441748167)) (lf 3318163) (lf 16643981384))) (node (node (node (lf 1155085) (lf 1026906483658850332) (lf 1155085) (lf 1155085)) (node (lf 8120606761) (lf 7896161338824648720460) (lf 8120606761) (lf 8120606761)) (lf 123709958062240) (lf 1144006673658003496)) (node (node (lf 954862087519248516) (lf 9150593959243499175976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 98531217785703672605851654) (lf 7231871349203642138632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175161551) (lf 1026938372113596502)) (node (node (lf 125905692598437) (lf 1008908577555300406) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695943) (lf 7969849205141493235732) (lf 1695943) (lf 1695943)) (lf 140204243140798) (lf 123157382692916)) (node (node (lf 1351104630041640972) (lf 9371972912422530613306) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106603593) (lf 8191210146121038413866) (lf 48934106603593) (lf 48934106603593)) (lf 3285391) (lf 128657222615126)))) (node (node (node (node (lf 1597587) (lf 7527028272577902870556) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 1117009263874179136) (lf 1433767) (lf 1433767)) (node (lf 6107521051) (lf 999903577860980798) (lf 6107521051) (lf 6107521051)) (lf 3441023)) (node (node (lf 1433735) (lf 8412670146501176623132) (lf 1433735) (lf 1433735)) (node (lf 102266662387868) (lf 8634085149367948017748) (lf 102266662387868) (lf 102266662387868)) (lf 13134550210374361710628) (lf 1144013270459334708)) (node (node (lf 15944730714125) (lf 8265096202707324796972) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 7969876220142187741192) (lf 44535120437257) (lf 44535120437257)) (lf 202317723664432) (lf 92369446043676)) (node (node (lf 1035923583015338118) (lf 981896874993221686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 7674737329858134196246) (lf 5839167571) (lf 5839167571)) (lf 3227941) (lf 17046683702))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 1144040757645852736) (lf 3959857203) (lf 3959857203)) (lf 794701) (lf 14630871130)) (node (node (lf 14026940553) (lf 9371972895929856196636) (lf 14026940553) (lf 14026940553)) (node (lf 14161584323) (lf 9372063005305799114848) (lf 14161584323) (lf 14161584323)) (lf 16577781927) (lf 1053944576715079738)) (node (node (lf 53330676293661) (lf 1080962874132135988) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410282221763) (lf 6125012663782550487052) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495) (lf 139648446742556)) (node (node (lf 97318121824393) (lf 1117010363385823286) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311307530389) (lf 7674737335355692335136) (lf 119311307530389) (lf 119311307530389)) (lf 3522881) (lf 15435874368))) (node (node (node (lf 756683911430455428) (lf 1116978477548355612) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228309031) (lf 1117010363385823304) (lf 4228309031) (lf 4228309031)) (lf 122610245099727) (lf 1116978478823964700)) (node (node (lf 46732801187861) (lf 954855485616947240) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377247941) (lf 7010456377123196321800) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642313) (lf 139647037456456)) (node (node (lf 15235113123) (lf 9371900851529957670964) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260748) (lf 855760901994168332) (lf 114362968260748) (lf 114362968260748)) (lf 2039929) (lf 117659287601196)) (node (node (lf 102816082649251) (lf 102259413745722) (lf 102816082649251) (lf 102816082649251)) (node (lf 135804250415303) (lf 7305766428382346068006) (lf 135804250415303) (lf 135804250415303)) (lf 3424613) (lf 131955086458956))) (node (node (node (lf 81000834017453136398098442) (lf 1144000075715313692) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1414164371814629418) (lf 8855392030659290234956) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6913040483) (lf 1116987274916986924)) (node (node (lf 14362534022) (lf 8264952087519248678956) (lf 14362534022) (lf 14362534022)) (node (lf 1035941177349128326) (lf 7969741112153366380552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175128751) (lf 1008926172627337306)) (node (node (lf 125906229502117) (lf 4832362550) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395977) (lf 5903651740395191353366) (lf 53331750395977) (lf 53331750395977)) (lf 3178761) (lf 131953475846196)) (node (node (lf 95119232770189) (lf 123151745351744) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 7453340386469849055280) (lf 66526426882121) (lf 66526426882121)) (lf 3457393) (lf 136354072559706))))))
set_option maxRecDepth 524288 in
private def p18376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a105c20b0452169c0ec40d581aa03f2671c3d919c30dd41814cd586de3352045c0b701152e261308b8899bf11fc24e45a18b42176a2d1c47f0b4533761d5842c81ef033c08840f381ee00340794cdb874a0f1266cc21d03f9335e2078cc899ab0b0c17f4cd3878a14bc2b342f1893617042f942e785ce00441784cd1857a0ba2667c52d094d33361c58524999715542b34cc9874a0f1a663c3a5079133160b8802299870e8c1e34cc18ba216aa65fc343086132f616f84aa99770e2c23d4cb9868610aa65bc10d085932d6245802281d303a41e44cb389161224011422b874a10aa0a0c22b028132c628180a4995f0b341ae4cad890e129a655c23f050532a60a881e4994f0dac1c880a4869b120427542f7831e015415e836280af0ae418c82f7069a015a652c2190a460db42894ca381aa03ea22fc45f19430eac2154c9f81aa044264ec0d7048604422ddc3ab08ae10aa25ec0cf024a044206cc1110226036421544b9892a16ea082c4b9097a14e2035c06b041e041264dc36905fd32661d183c4992f148c11b4c958a5a1592647c37705fd321e2ac845d0aed31e6005805a98ef121c2524c6f853a08d2634c00b18bd31860518394989f03040a1461b8a2e1454307c48d09e1182605e8c5e83b700ac0ed460789ee02920edc1f103b5180612782ec8bef0aec17e4591890e13c22c3c5910b0d17d601082ea8bdf31ac0c345ed98d606222f5c37718a104c609880888b5315d42cfc22105590afe11082a8849f0b0415f853883b7052c12781db02da167c2d440338066317a103c0390262081a1f4c03118bd08361f483ea808f08340234335865231ba02bc04500ad076e03581da820f01a4083410980d2042217bc04905ed0bd602482f480fb01b419a406780ce01f203fc06700fd0cde03683368bbf183c30345d98c1e17aa2e0c60f0bbd167e304859e8b2318242c845bf8b8216fa2dcc5c10b7116b62e085ac8b8f17642e345e78c0217d22f0c6010bd9175e30085e08ba3186c2f745a18c36179a2bdc5d70b4111262fb85d10891001e2bd8006989715546434c3d80e631e2424c07318ed07f603981fc869301d41a4408f80de023a045c06f011506660278198869701d41a5434f80ea0d3a0cfc04f033d066e027819a833b013c0ce41e980e607a20f1c07303c5079603981e48c2f01cc62541e780e6079a17fc05105fd03fe02680fe80c7012c031408980de0222046c06f011903f602680fc822301c4088411580e20452180c05106010c0e028830285fb014417e4615858631a2302c03518c117360278c3c8b93088464745bb8926008a2d7c0cd01f5081e05a806f040e022207dc04d01f5169e2d785a68b4b00cc630430580a20c122cbc46708d20eac21845958b7617322c7c0710a551636067802280bf00cc02f458b806a313a2c1c21d0a3115fe267839a8123162c048452b818a0dac052435190920a94431405d814a002c02e434d8b2e15fa118c6150b91069e03982130149063e03a834c828308c4052405580ea0d42000c265000100a62c68090800b185c302852a800701140d3802900a9000602280010bae16940c7800500060502000c0450b0616540004579800e02442c785789927086428c462381460e622c9c151030516262c48090820b09f40488593020916062c0858683b301ac0ec45cf8c3a16d630b85b4829b01bc05b8205029915c62e785d90c4502ce2a384510ae100be01780b318bd324612082a7050104be05a812e8c33186c30c8c82991f0db4052482f86f2119a2ffc0b30bfd160630485808b67186c2d945858c2a1612301cc450bb5168e24e81918a56180c2ed414d80720222023c06b008e05340c881db0b46184e30a85a68bff01bc01780888b8b20bc420816b1175170e30485c4832305340c840f980623182000c055000203e22d7c6150b5d167603a8367014904be037812f0bfd16662fb859880b7012c02d45978c26170a2c9c5970b1f18542c4411380e2044a0a0c0f900aa164c309857e81c30504070859d0c2a163a301c61b0c05319e03a8c668be318740c5c6170be106160c2800f031517fe01b808880c3012c030457d8afa17fa623c53d0ade311c2b04c8d802200840c1411780e2045a645c37508d532261ba8474990f102c2b3415982b2056c29c4c858a7e13442b04c838a7a15c21e9c54b05e60f4a640cc6b004531fe07583c68c0f181c2954c7d8aa6159263dc0c1046931e60af821d03c931de10d81e498eb0d0c1ae439b8ada147430c861b0bf10e4e1c98099073531ce006801f05d107f60a881fd03c52f0e03a836f05860d42193c32717820c445e14327864e0c545df4c7198e22cb41888b2698e331bc5988315164931be193830f165531b604e80a1004531ae0a981550a710fa62ad83e900a20dbc17f4c6980a20dbc17e4c6786e20d42632c0bb0285318e292821906f20292630c0bb18bf012c02e4c5d8aa2159a62dc5530acd017e02580bd0382017a62cc0c1046d315e10c851687df0fbc29783e898ab05ec2564c5387d60fa42ad8c52989b01d415e8c4c98a70da4628c05105760bfa627c04b017e0172626c35706ce0d220c0c18102e6008a625c15703c5312630685dd8c2e1772623c60b188b186c30c4c43874e0ea40114c41844a148261fc241054209fa61ec1570436067a197c2f3065d) (ReplayFast.packedGroup 6 0x110c22288391b320a5c44584450886225c4488d89066222342408d8d112a0dcc1a582c905963584216888905120e7c2a385390aa621346a38d9c9b3f00e40474d9d99ea223a6cdc5310ac934461648d109b33357c6cbc3730695363622284431b19365614b883a9b270ba42554d91911629e4443843f113929e6220844714f1222e221843d088a222a6c1c8a5088e2a026b2ca07088e21ba51cca3912ba360c50f4a39947235926c7c5b104a1231e13888c69b1b09d44364d8b8766043c2164d8985860dbc1a54d87982a303c1838c089b0b0dcc28c4d8384ce26da6c0c26710bd24d6465826d126935fe1ab8367078a0e9c1d280549afb04fc4014d7b86ce11d26bcc0e5004535de02a836706c5350603a802301de35026bac13f0e71163603a83c5078e0af42c64aa988a22aa26b9c011057a35ba074c2e101d135c62f985c11a0535be1e480cf01dd35b625e84768d4709ac3514d6b871e0d8a51cc27504d6260a4e9ca3904de274a6b1c0151ac535a61d680229acf1524152856e9acb24ec137892e9ac7028402a4d61881a0f9e2aa83e69abf0b2c15e84a49abb137c2b04d5b8a8a15b225ac6170a3e068c25a4d59833e071a537c3af0a7129b65368a6e9aaf09d455040df81be1c9a6aac04105d9354e13389c69aa3114c5cc4d4f87160bda358c2670d61353616a8c0a9a970bcc2594d4984ce272a2f3c5e70c4215ba6a3c23d0bbe17ca6a2c14308f1350e3db82f30f7d297e137883292e315442bb43f58802100c1fa8a5e927f10041fa87cc926724fc499826f12e134ae3c0876b04de1d9a68fc21d0a2904e6137868080d704e40354ba58a8a12ca5a5cba51695337e05f83e8987b14d461e4c3986f630e2538c2151a3d161e18c8586865b34ac1964067898e29c2015c02b00cd185e2628cde8983087c260421b8436185a6a0c2bd079134fe1bc821d014934f60868d349a77103c2b34d398a82158269bc4cb02ce337a61ec291052a30f2098c0b5026134a605c808c9917118466e4c718e5a1ca4202873c8fcb1f9421d872c9587136426784df158530e618980a894db29b46384a738f6209d43b64a6f94da2cc419a8b3294db30e46944a6b898a136426b8a72905b29bc5368a6a87c30f846454829905220b416b882a830f05440c34d35874a10b2699c539049e2126248802282af055c4244c6f86e2109c2334c27818231bc0a14511829e067a287c50f014614425cec03b011101a603480cb026e15e256bc03518bd04ee0268ad7061a0c4c5ce40a981520c7c1928c32815330841958c26800304ec0004067824202a403340e3805602a40714d31894a34be29983c895b701440258adb16362c9418e8b2a95b7161c590830716612b5e026804b15ae0c1c56d45878622161a696c485094916060e98c3e86430c541908b1a80071604001432d9a5a308c1968c269a5b0c8c1928c349a570c3418c8317185930e618b8313063230e2377c29d046d1b86595830916411b4636886e105a61bba694cd2906520cac61a4d29985e0cb4619458786162c72108c485094d0006108800081c70484033858701c5349e028804b166a30dc1958b28966b0c4c1888b349a4715542b2464b8c9615a207ac0f1053603d2325c62f0c82349432580a1013e013c0268631055a0a945cc84690816348a692c5510ac918f6322863505e618f2691c43d0c75348624284c29a3f06fc02d800f03313476299853702c1018601a80609a3731b417f4d198e7a1c9c13a87209a2f0af41a44d1582b20662689c2970111049e05a81270111344616585389a1f00fc175445f8676117a095c12b01ed343622289b49a170dcc27682cb069511762048bcd0b5e1172684c797098e1e52683c53f0ac1341616a8d038902126a680c3ab085633541f84cff85a6137424d4cfd8a7a158266cccd90b2133ee1a1836099a3129c252804119a133e624082f109cd33de2ed85d109cd33d624184e697b300ec047460f80ea01cc30745fd8b8217f25e3c261178d1c2e03a80730e152e3e5ec8263171d33ce5b184350e0533c6383843d0de12f8e03a8071085d2e665cc826317c533be209856699971034665445d874611742ac83ea99db31142b7470b8a5a13c2339c07500e613c438586730d2e05ec25346e7888e10ec3734b3d96722d0c13e8b3c8b63175c2d84bcd8812330a59ec06f00e22cf45a14ba583e207b45a94b4b969607bc5e64b7f80ea01bc1c5835e96db120424e4b4783a62ce25a0c07500e2116c2174b3980e62d0459c811d023e2db259ccb4100de01cc59c811b168d2d8e03a8071074a10c259ecba504ca2d8c5bf812116792e9e32f843b0e052e96037807117462d940908b3e96df005c07d4b678bce16da5a4c4d90db92d06037807300e22d045d2812116cd015e1b28056968701bc0388b3b96862cec5b7811f16912d0e5a18ba699d70e641af4ce9975e2ee408e8b5a99cf1acc3668b6984ce1a725a1cb6902422d0a59dc11b023a2cea0cdc215029e06ec0cd4ce582ba057c29c4c7f8a8a15ba5edc0c101492c361bb830283f7084c0fd81b582a2078a0d4c1a9161a06ac5ed41a9836e06a40da8b0294e3137426b8a7094db133426884c714d9186630c860a8dd310241d18c7e8943120425046d199ca1b4416a86e899cb0b5c16886d68b4f147c2be8610898313040cf42298082)) (q (ReplayFast.packedGroup 6 0x15446ce428589aa34f41d2842d1ae6365c26a83a5085a1b1c144833b1b1634f403a84b3050a154c27f887905c218ac699428586760a141ab8c92850b135436383a519aa0f9c2598d3d085a20e41428295066235bc4a7886b108e110441a85c5054a2162423c441108d21ae4b6893d126221ac4b248799ade0f2400480371ad60292059c2a5016512ce3638c7d09aa1b1c69e83a5085a12cc1ab833b192517162f888ab0b8a11445ea486b854a17c21f3c40b07cd12ce41c83a5067601d46b783c9078a002401b840b06c60e3c05284ff11520cc445d8441117e21e44358871096621fa45fc73f04ce216642c8a9b10a122ee45d8a2d144627fc2598a34917722ec13389c9137612cc4ca48bb84ce2742454c3311192110445d88a9117e2a6e2288a9a9193354c5154839874a0b7c256894f1add1b1e41c88c9052e1b1c41c8960955b00dc05b80889513114c2278aae92c3258455b843b116d258621a8441116120f62ad841685e3120467a84c705e11b1e14b86c71072232441e483f81460ab241ec83d107e10ec4b0483d886a110441e499384ea09ac3c346c790721b1c14b899294bf31242b04993919209d443ac873086a21d2363c1191072264c14a86c6932720e44c949a988a62ab24c9c43b0882264a363c94508f2331436345f3859a0f22259c547090233d417984c90be617642594841874a343a41cc9a91b32135441c89a9052a2102436ca33088221f2420cd3d10da0b7c1d283c914be202a41cc9a909aa0e9469e883905be0f24420829514be09d43dd886d88823462420c3a505be0f141f98d2d079234f4198829514be2a242208837108221b46424a8992ca2a24436c4831a9d20e626a83a51b1634f467b886d10712a762458171094d2a264b28c85128d297e1c58479025e0d8a4d4c4d5135234f468c49a989aa26a41d28d3d1b16297c6b084411015297e67b8a889353135469e89a91b0a1c9a4d4c4d51a7a362c14a8a5f13520cc46c287bd1b4a0e2c54e87589b4b11043dd8d8584ea297a6a2c55b0a7126a61d28cf710db26a413a886d10e926a622384411351297e26a8d3d1a8a20d469e8a5e9a9f18340c584e69a8b13541d28d3d1b1620e42208d3d1ac21dda41cccf71071343e1e28cc9057a343a67bccc50696008400a80111a81331604c83671a892a565448895087e22da544c44708822a22545c86d1412111c43a486d887e11044364a7194e22a2c22388b894e310fc2208896907320e44a58447107d20e621f84411071253e1d28041007a0f2226ac29514e2135414b894f113917c667a85f118fd247e4d584351359247648e8435123d227654a84350876227254aca950882226a55ac4391501254621a8950953733d42f88d5a915b11144564a79886e10f455a4a71888a135414a894f052e22b621b843d115923264a28295119125161b389448d8f015436382f6935309d4504499384ea28924acc437087a25824a7c373119225161c5818e91930dcc0c7847906e601543638d4e905734146c246c7802204c2353c26f1225170605e8a7089ab20ac19d8a9b0a0633dc2e08da514f213ec03a83310d4e23243638a1913fa284405284830a9a0bcc1c784e70be6176425984d50a4a08cc46f48c989f6099c353c075066226c435389a91326120c052854b05e6139c1c785f30bb212cc26a85250466233a345c52f0aed170667b8a9b1056140c27d8d8b06760cfc14a8075066223f4345895912ae24bc241854d09ce17cc2e085d91b5a25544a28da5129e0bcc25984d5196a33144644dad89f6255c3458d37119202941c78d949b5710f442a4da984ea217a6d3c6110bc212ca6d2c5591916367614285769b2b08cc2924a9b953633dc6ca829710de099c4274a9b905604646b08a9a9aaf120c6a54a9b99ee20ac54d8d8b1b3a0cfc03a8d8d04e6099c3538d57119d368e6828da198fa14626abccc5196933062208aa0996b12b425382e319692a6e67b882b052a0cc454d838b198224ec4898a17153a286a660ccc11aae1fa454e87ea9aaf099c4834cc192b2257c4aa8481125e139c2f88d66953b05ac6604a9b99ee0a541988d571b1a110454f8a9b123e05ac2408a531b4212742648a9c9b4311042ed85d119ea2a7663e8a9c9aaf33dc6ab8d9d888228526abcd8d0882355a6c6c44112a533de41582971ac233da682c2190a4933de14b84451a8e341414b8445087a33da649cc930a4934164158297088a34146b0c38b08f235140608524998b05f46624cc18902330267bc26710a9330667b8cc09a8f10f443a4cc18902128416683630a4a01dc11184e7198207e2682c29717a710f441f4a7b871611e253bc38b08e92246119822d0149221e26e8d0490570a5c443882b109e21bc133883a905720ac4438a77112129e64d98267143529de53b898304d6349450f4a77888e099c4ce491b888e29ea448c887088e2522443c445110e0a5c444844304ce2132445c44311192226221886c910f0a5c22188389057366414a82971112222c415883b113e05ac443843f113a229c6c4886f04ea22941b9834b0042004416481891ac210b444c82851122213a445cd99052a222453c84471506252448d82971b1229ec0b5888b150235941b9834b0042004416481891ac210b453b8285133a224606a82a5170a2f541e88bd2911709d46b24889852e) (ReplayFast.packedGroup 6 0x35ec21546c98082062235ac17b0b111ac60bd8210859714cc21684310596264a2fec51d0bfa126a310c36307320cf41b046138bc218822c4cccf0ac916161a3842a83b3087c0e2410398fe180c30b407f808235aa036c461194100a615c8365009201b409b80290b121654309858500fa0764081807e8d4702ec23d469b89de347a341c62f04ce18c2323c64704de18ba09cc1390d06192c323468382721a0c32086a30d3615442aa88ad04ce1a3234dc69b0d051a8e09c86830d461a6e358869a8d47190422881390d06154434f82670d691a0e32086cb0c9615442aa86cf08a21b2209cc68304ea04e2341c6a30d052f7e277834a971708fc14046fd84c22f7a379c30d18551b7e32086fd08a2113c37946d38da6114436f48ad8d52114435a45d984c2097c5c544b78b4212da25ac47f0c3a187c31085dd0bb215f425a4087810e0d8244ec8ad113931ce01f8c7301e136d611282b6996314046584db384322f6a6d8c45b08f1186630c8cfc9b5f025c04c85149b5b0a6c4544da580de01d41b04b3380e201d421849ed865a2c7c4f68b329b3b335464d835c956f2adc04b822d18be072a55bc19f156e08cc0e24d9380e201d42cb8be29b1f1b3413386b29b0b14bc29880da9aff0b7c252492d85c624b2600c2750c590b7624482dd09490abe1578c01056a2ee210ac1c7039608540cf4d7785ca24b26b1c643080e18da55bcc5f038d12fe25f853885d3002400a82e895130a8c3c24a45890e33446b148e791ce10f42218a4a8e0b2a243828ab693f727ec52240a1812a02841ca4a7394e61d1a0fac1d303e904a622b8d73025211da6b9c45719b929be2ad8a6e9ac7353c6b14d6b80ea35aa479c43d11e5240e15282a312052456489843d122935c61b584689adf024c04d8234918b025404f82348217042c4624a9781462a5a109c21303c5164e24384a70b2601042524a97813208d20a9c53502a62a5a6b5c2bd0045358e2438d49001e00846c94d6185920d226a9c2210a310dd61ba82fe93f727ec15089dc9a9f121c27881511a9127b61858b2692fb27b4292470992fa1c2250fcd410a7125ce151897287fb0ff450f4a338ba213a215dc2bb1a810ff621e8a3284970ff41254c3b986e2cd461d43d587aa0f6c6354d4989e213e40f14593890e13c42c984a69a83091412380229557025c04c851893db0db41ca44038f96100c3e7498f843e067a384c9ed054e263a382c45115551bf63848705089a1bf25d9c3a108a60f4a072cc43004603941e34a558f120ffc3c742b18eea114c3b942af855e0ac45d947af85421eba3f8c7f10ffa114c3f9493f927e2952400c801089a1fea69ec55d0a7134ce3e28d198f3a09b43a94d1584de09e43a14d0f93c60a9c4c1497d854a0a8c4be41b799ee06a60d481b9036e06b45794cf791561d02068c0d101a614e24dfc53d137d23161d9842c917709dc43cc879117509de13b88c48ebb0ec41a5433999ee1fb217bc35f05ee0ce4633475b8eba10143ad47d58fd610143ea47e3880a1f8a1fbc3f70ee533de3eb83f70ff133d607d83ec99df157c4544ced8ffe10e43f0416982d605a44614ceb85760c02273c48109cd33160e4803303892b1e2648ac6842f085c15645ad84de28a22d3c5a719f907e62d681f8937f151c2a489be956b02642354a87950e10dc55a4a879532110c54349c3886e270a250c16b1b1e1282657c55b0a722126247884898a70b641e44c4982de05e401148df91be09bc4674bd584de286a5b6cd710bc92a862b08c4916d917e667685f892e30dec1af45df92e22a84231423d847a153c2ef4aaf887a24723f8c44f08a21fc22f3c5e70bc922ae455826704e61d0a2f2c48109d107de0b581f716da16b62d685e492a310f44a84aa98aa233ba550c37912e12a6e10f8d14952f1294020818294ab29543e54a5d94ba1f3a549c09908d116f62be85bc94e709c43c3418f86ce063a533c331195d29761fb87f294ab0fec3f14a238aca15a42aa841293ff151452e49bb844a147a4a4c43f087a25224cac5490ad9264e1b8834a91df003c01082e891cf291c21f8a5289a723bc26884d311cd24b60be84ac918f100c20287ce918b231413788c6918b231413c892c91df295427188ee92cf16bc629494594e61f5a472c43d086e289243cc87904ce09a4472427784ea09dc3a3440190161f5c20087ec915322a4695494180de01d4049809d19d524d61c1876c87eb24d41fa83fd0fd924d64a28941126925165498aa107fe294a4a0c3f9080a296a49aca6707ee2aba464c53d0a8614fc4ec48bf8986065c28a48bb926a25021fec3fd080e1f32125c7cf07fe1fca124c2490496008a455c78704d21d1a454c8a91326099c3ce48a993261f1243cc8d704e6263a435cd7706c121663c982670f75211e2a085431375210e15e834a877b14bc1de85629073122c2428d1a8e7309ac3c9437786ee0bf2363cc6b030518ae21e8435152d17162ab8d3289ab008c1248d3285130af41a7428589aa0a2426a8285074a362c69e8d6119ed0a1626a8d3d050a1714421844112cd171626a8d3d050a1ce42208d49145d12ce1b38d5f06950a1626a86c7050a103c23a83671afe25141a583a5057a0f12142c285051213521f3c44f15510a266b1829706e60154010801f00220b246a042858d8e13541d2842d050a))) (q (q (ReplayFast.packedGroup 6 0x1c14c8355013a026c43c85650aa21462048c00700520d5404e809b045e144a024c0ab053201240488dcc8157024c005805b013600640cf835500e6070405586b505261acc38b867f0d862dbc08481d30d9a0a845c740ab894e0246296856519cd00a6014810900f30a4c04d82ad00d7349467340658dba019456481ed159d01960f781f115d500a6003835500ea01bc032807300e201ac0de86270d661c5c36682ef16de1b0c08e82a115be2c1c5688b1316162b540ea81d303ae02ac1b282b9026e032c01480910af20ccc2cc8079020d0bbe36682310d65083e36686b301360064389819f041e1b0c118c29316d1083e08e82a109622bd20decd25000e0d5404e809b1b41066604d800706aa027428c411d80e601c4584861b15c101ae08e806a82db366c148411d86aa027404d8d251b4101ae36686b300d609b433a406b81360064035819f037a0842035c6b3038a1b340bd8b68800f01ac003410981360aa2056c07500e214bc218406b812631a2024c09318f1001e00382ef02da012403584b10aca1c4a035c09b0032067c04e807300e22bc456e8519086614d41568af5052209f435b86a1054a1b12024c049096201aa024c04900d734943894049813600640cf804916de2b4a024c09b0032067c03a8afb05720d940378acb00e22b740398af10ad6012404e8065019604dc0cc8b010aea2bd4107827d04620f341e78aff00d6118c20d81090b3616642ca8091066e02ac05684e515e6329457e406b88de11c457e8ae3015a047403542318036002c31b84c9062a0c2c38786f715fe2bdc20582ec833301c456e813700ea2bec15c83650036002c1e8842108aa17542e985c304620bd403e830b06a60bac57b416d813600640cf801702da15442ac871301fa1bec2588ad307a215cc580416d8a5a14c404d8019033e01cc03882ad052205b421981990d5d10ce03a807309e1066638887190d7e12c41538af482db026c04e84e50a31052e1d1840907d9001e219800701360ab2003cc7d000d00b62338ccb08d5001e219871d05de012404d807500de0194039801900e2363c34e82930d861acc5b782a715aa2b445898adf160e032c13182b915ea06640d0871515da00b40a581f1000e15ec0b6471580e62c1c0378ad1037605d458581ef0cfd10ce69284330e1d19f633e871503a61b0236ecacd15d207cc582461b84fa2c42177c7fd18fa1c3c307871705de10ce27d8b490e350bbe039807516461c3c04e809b0866186c5bf86eb05de1b741698b1a8ffb1ff440088658e1e132436e42ef8036002c37582ef06662d8c38144338e3a027403a80710e0e165c0388ae100ea2ca46bd84510e061bec1d58432900334942b2809d01361c2c28c47fd8e26026c00c819f0d5a2be404d8d25055a097c58847f399aa326c1af47f185be34bc65e47ab89ba150427547398e72219c21e88648e73110422289f28e67007c1d885d7822210c22e8ca15088221ba275ca5f1a051286452843d116d1166220843d113d0f2e459844115710ee643a8441087628921acc33b08b210aa1aac07300ea1642164c35901720d9c1cb41918322126a11dc19f038507de3f88801101901b60368dd481cb37243a740dd8592108c02a406d80da1414403406d9b9e01b414c876280db01b41668739100613ec40484d701ba1eac0e981f71ba203920fbc2cd09ca0fcc1dc87e719b60f141e587fd1bae0e9c21d87dd0e6621ac075807703ee1dda072c2cd0e72200c24084fb1012135c2b0860d0c22062c2be84eb06620d543ee835d06f631043dd40dd8e72200c27d880909ae0a5c399843b088a1ff43f38cdb07e63744550816b05261dda036c739100613ec40484d71a06175c3088dd30e72200c27d880909ae340c2eb86110bb617442d984810aae37643d581d309d60cc46ef873300da1f9c06e80e519b60f2c3fe80eb083e32ac3bb40dd8a6e08ec1e380dd01d612843bb406d8e72200c27d880909ae10dc3fe806d0fe6297469c40e58c86190407283a30fe61504125856081cb093c29c83c7092200fc0724ddf823210ec22287fd0fce37761d283c71bb703dc2184dd98c86190414b8733088e10ec22287dd0ffa1f9c1d28cdb078e0b6417082490b8a039c6e74dc984da1eea6e2cdc5080a37222fac00f0be9371e01b808e8e7308446e3874f02f61ddc39c8c7d1015375e21c84430ffa0e943f34dd59a4a202a6e9c3f30ac237462a187929b8f34946e34dcf8e721dda6e6c177094d371e6e3880a9b970b7c1e24dc9878a1f9a6e3c2790f7536ce1bc8db29b8b101412583a30fcd352e1d58d60899f133c6a54dc3910e101452f4dc1979a10246dfc03f07892dae153824104fd2d96262854507352cfe1c5835c966f1c9c39e826f0e4528fe090811b167d27a60818818931728fc4f482a7131507a610e81e892df0da418148cb88ea030c23b48c3966e2d9408e8b6a82cf23ec465816b118505960b2816712dd36f60528019033136ee00d82ea9b7308642954db799ca078a147c28f01b135ee59484211645210e1b388429a3f0444667c00d199d0a0612082808417052c0f6820a999f007c1754b8390a610e442646fd84be2e0a254c2630df90dbe05f8062860b1ddc3b984510f050b0e1b782c306090b2e1658431085a12a4650c2bd132522b622d842c8d9f087c0ce46cb88b2) (ReplayFast.packedGroup 6 0x119c02980a48013035c0884001800213d404a800880d30a944b9402b937227d41508a20801315546b840018ad20004279800918ee00ac665840f00d601a4054844b0ada187c30e87d30f961f443c4839f08fe08f4002876d04820a4c3d140a994a2110c21b8a4918ea2962035c4f514ae110c21b8a4f18ea2992015c009000213d4691846518ea239c1d283c900d6292c223888501d600ac4a3406b888210fc44080eb0056250a034c54713fd00ae3c482670f61005605e8ad6800315a4000800980d613dc00484f50aca15546318ab501ea11a2000c4f3002a0004015858700ba30ac1868b3080bb0c4c1838b208057149400480bd18be149405e800b18c500566718ce107c6158a000c001001213dc682852500ba29b459580a900d630cc19a84f3089613d40528233005601a42b28be90aaa06ac00a402b881e00aa057c2ed057a0d7a035c00b00360d5403582ec80bb13dc6828525001202f402e400189ee34142928009000e0004016c0bd0149000627b800709ea29b40008b25063a2c6c01680af01eb13dc2928009081e05046318233016e03d41a18d0b000503d61af82e7195a33641498592815f13d427b8d2308d1000e66882e6800313dc19580a909ea0004001802b881611a2001c00909ee3414292800717b62efc279806917ce03d41738353020e2f5c00182ed05820af41af802109e2080408e4003815e00fc01d8b7d16c2000c015411d85ce0bb416082bd06be352405b8d12820f010410182ed00420b0415e86c90526352207ac5251a0a002427b84f5195a010410180f5020e08cc05241078a4a32b410181830526353c5228343105d03d6656817102e623bc1ea859306861192000c00909ee3414292800717b60cac5df80a909e6103c0008be700d3066c656819f001e0084176400199960cac0d78000802b1d443a5874d0eaa15141cf856d0ae20f4a000c0af01fe16a45cf800118190026025804d009e01440048ccb002a01a4279863501ea16a431e862f09522e8456c832b173d03d6028804b1a4e30ec065cb2f063230c2050c40f0ad101a60048069012b11bc2b4406980120e2c00a8ccb00a218d42b48565081e14b42a982e9094a1b4431e8c24802b159422580091996025427a852f002a0e2c65c847902861a0c14d868f0d1a114c34f4015801215a4207863b088618e2004c09500a2005400484f50c82192c2b285530aaa04e403486d3014225f406582eb15b602a407a83d1027503d637c86e506fe1bd416984c91855032e65686b500f305fc46240698c96112c297855519721b7a02bc445088e29f200bc3a31a89004e21985331665001e003806f00e2015c03c80cb023a0d5400b806901ea1a4434c86970026138426681330cc61a543278485167237340e9867881eb005c065800701ea004c38084df0da903d608e829900d209ec1aa80cb00f2015c07a800680d3041c034401780d2005c083c0cb000e0a4c36084df0d71005e0348057002e09ec08e8355019601e4003829901eb041c27084cd01ea121414c806f00e204cc24c82110ce605ec3268b470cc103d603780710266196c3888b470cf5005e06580790876005c34c829b0cb9005e21d8079000e005c00584df01ea1a1c0758650823b032c003811d09ba135c36d411d800e032c38684df0db1041e03780710266197433e8b388197015c03c80a7823a032c053829b0cae10e421a8106814f1a44053843516fe1a4a08ec06f00e22d8c0098133023a111422384410dc62dfc376411d8caa110c21e81078ca62dfc32c40cb888210ec3738b7f0dfd01e603c800681570b7c6d2405780ae01a60348006814f1a4421c868880f309d43194069980218ca02bc0930536050a009cb63002e002c07a40078026001c3838cf3000e004c6784053813a364a003c0070036005c005801918fa346a009c007013a006c0098ccb05f9004e0098b7f0dd6014c5b184430de1014e21c87028027004c3078007013a006c17e86b301361b340228c8704620aa2022c09d004f026c28a4013800e006c0058019002e346a003c04500f20a4c00980070d861af435a86bb09921ae2003c045000e20043664007808a009c400809b00f2011400c819f0026001c02981c702f62192013c09b00f20a4c15480450032067c00981a1000e014c38986ad0542071c01381750cf6074c388870b0ac9011663e8044804f01bc0398b4f004e029c03a807317e6015c5f84045800e01e4149829916de1acc36180450136024c03a806f00e601c433f81090d9a0a84055871b046e08945d58beb17fa2d4c5ff8b9103a2073c1b282b9014e009c03440ab89e613ec38b871d03a62dac2e78d66812307d40e9809080f3001c00980790c91024651985aa80f331f404d8d2500a602740058019033e07240e38079045e06241aa851880f3349404d809d0a2d012618c80a88027001c009804880d702745b1840f0816118a009c09b00e601c469282ad0aca14c42aa80ad052206e404e846b002e03f404d82ad0026024c6de866b0cce19dc33486710cde0a846a84049800e06e433a4029823e2d12003c00700520124242809d0136004c049806b053237346de8d210aa6339a035c09b012608d4108817b18fa339a024c029000e01240488d6f00f2042410786b500d6066203cc00700520124039807100f205b410740918122)) (q (ReplayFast.packedGroup 6 0x1e624184ce80a31a4c37e8b84809f14dc1e4404b8c62012c323404d88fe0bcc24d85a11749012e04f8d25055a18c4028804f009a18d403c82610d8a012c18c84a91729012e027804d00962bd41318ad484c30144027804d00961b44130825f15a60c645c340798c62027c69282ad0c5e013c02586ab0c8a19941398139035201e434046458d6a1a0c34046358c5e1a9436b826704da1a1435a866c8c5f18d42b285530aaa191426486a90da218ba354c0510d8a304c17986a88da3013c02686c984c2097c5c646c5809e0134348c69117c9017602e8b310de630ca360c5350a6214dc54d84c28d7f13c410e8db680bb30e402e8b2a8a3b0b7c698437d86fa147201ec0d1078200f235ec44511691aee03880a48d730844176442388460dc46b046b784c2304a31ec5410c791abe62183c885672e045cd82b317251ab629c86a187660ec401142798d4209e4425827110f909e6136827910bd1a8640d882504de207223ac4870a1216aa061c57708ee030c23a469f882e210234ec37317bd1a6e0398d3e851b0a340044657949a29f416a8a8c86a30d4432b88688d3326a455e4697889e11345304695850a08aa349c263178d1a461318b9a8d1f111c22188828d1b111c3ed46899b06111422188948d0f092c3eb467f871614941af80b70cfb0d7c5ce835c8cf710dc45846799b9614cc65e4677886a1dd233ac06913dd19ce0058dba8ce310dc439436986d23222337cb430cbd19ae3b884450e4119a63ff843b0e79199e6d4883286a30d4432bc65710fe0a9c42546639196050c23b46619a460a64454464f8812193c5e6465d88823604422465b9016110439e465997ca011c5fc428185420a0232bc2a30542218232ac4610ab2118a329cc4b1b2119462228bd28ba317442228d4686df00bc030836f06c508361d5820d08550fae1d584611916156464f83ea8bfb17f4403420d8756337464f820c87bb0f74680464b822235ca1eec3dd193e33720d7c64b0ef106760ce81ae8c9f35cc22b8d6c8c9b0a8c5c5464b84ea1ef20f4c5310a6e33940f4464181ae045231ec5430a7a270231dc9bf0a9e27722e4c7051575030e06185c88b7b13142de426984d213a202ec31100b918e619f8732841f0314107402d80ea00b215cc0c5057118de1b9869a87f30e8c6e0433987f20ce2319cd151a3111b62368aae8c4f122441c461f94b229942288a62807b00f4640461b80760af41ad82ea8c0f109c63343cd843a13bc65441d1879a074418b830f06122c721e6c3cd0c0e0c8c18d8b248c0f30841948b1a879b0f346114603881e11d22fecd750f8104b6096835e81d30b7c16e84a50a66122c1e480e91af1176620b8cc8896b12d46ad45b1881e0f1a2bcc5790789127601d8130879b0f34617439791960e5c23a4251893a16c412845d5926617544c6827513b51756133826b1485083e1b6820e8ba70d0c08945cf8aaa352c29c45c38686376c1d980f1007e00dc67d45bd88fe356c3098ba48b5713c410e85168b3717e428e43f987f20ffc3f143f98f960fe43e645999b6614922cac93f14ba1f9a2c9c099012e08a428b457b874a2f3420484570b760af42d7820c8af3259c23a4573890a35121f6c3ed019a33d22b6c40f19b5094611f82508ac70904002451f88c20eac65c451585ea14cc65f41a5897213c209cc139034913a6136876a89c30f7407f41ff89920bcc61b40b9890e0bd411e8cfb02a200e40ff80b8879f0dc41e742bb80a20aea26bc78904da1ec225fc00f003a03c2258c097028512ae00e802111de32d417644a3807e1802250c03b0c0112664ca86031a05118e15f857688ab0a841538a04828f024c0a3442181a635a2201c3ff05e6369c642440189d22d9c13f41ab8e0a2afa09cc1ad0271019e0338ac3035613742688ac083572b0c2008ac4834b04e40d581a515dd100624c8ac3158d0bf617e84dd14bd0f8e01083df843a078a1ebc49505e907e60fc849c87a713e430343d185c20f221e7c2bd00a907ce1128db50b7a147a0f6c1f316aa2d340f68b50879b074418f8b2686cb131423f85fc866f0b34275427d820209f421883310be10cd61d18dca859732b4165433383a62daa18ac417078d0bf626e84a283bb077427842f5868613c205cc089012e02e463a81e485df12842228cc085d30d741b0816d81720222048c4830121047608e816d054a0a9c3d041f383e62fb40f88bce83e707cc0f78bca8573086464b4067905a019c5358a7484f7143c28b837309e100b61b98219005908f624384aa846313bc0f4422f8ae614e2114c4bb097d083e29183988403004462f402d809600b20fac24f045103761b880dc83af0d5c42141a3834607b402341d58466149405f81ca83a3074458f831318510746183830d1659073e2008403118e101c3f341bd880e37120d9c43b150906c64c589f9054227620d7c9d514760a844fb419d833a262415389e6833b0a9415189788333262c15282a312f505fe1ef83d70a7105d60ba8905121a0a9c48c41759206242c150890e82db04743d787c6827704ec0ce411d823a1e7a0a9c70913f5050613789d4827714440e5405b806a016a09cc139179206e45734139836206cc58141378bb22e6208eca890f0d041e0a98184800300042b240f585460a944bb40a9887a110441040958e9e1d1c09f871e80d7) (q (ReplayFast.packedGroup 6 0xa64618a3f00522e8a402c26f0a7f28ac21e8a16899b133440e42dd8a7e0b72263cd09100a131c376481f8e2609bc16d481d9236227a40dc05711410c9e1938a8a900b175468445118396072410f8510900325244a9844312951ffe4d3844313710a860158443134e283c15089f08ffb1e7c13787c6890b12143c347a18f42268422189ac8fa7272c21e89b28f9f065468e47a1887e10f44ce46eb946a10f4510432784de0c9c22086ea8e2b1c544538443112d1c56222844715051c4e6b2844511111c262738a408ccf199c13786df8f1a111439146678abe2cdc32bc4450f69161e4258445130514062e8826f09c71f3c4d68441109d134e220843f103d1336222888a88c7118c48944858f821d6419987a088c7278c1998a1a88b327841998a0c864f213421f885485b70b6c4ce8447109d0b6e2228443109906be505844710ed02a633380a911d904c616d8327035e04c42668463090904c619381af02610c9e26f82db09a206bc4eb826f147904c6098899685b71ff4677829905360b6a16ec5410a8626f216dc2db19de001c36f82dd064e05ec6bb8a9d0d0a1af412c432789a2138c0d7858685b713440d782db0e2a1c0c45042db89a213742718cef035e157c28085d108b2134c62a82db191e073c20c81450e220c9c5e0858b0e25134e33384d288b31164551450189a2138c0d780070e02333428086d30b0d175613787be8a0f115c283458791a609bc470457785a2195a242c997099a26620d7c1af0ff90ebe3cd826f0f850a3622d828c835f138c26f81af090a13744e986b1075d13fe55a8478851b0a342bb43af89be06bc2af85d4809301242c38b1b063a2c920d7c4e30dbe08440d783af02f61d1c1378742875f09dc27e84ff000e1c22172c4470876267a0d7c6df035e34b417282dd0422157c0038cef02e60ebc35e864506291bae22389a08dcb245c51b833313cd10e6457843911191b7e26e86ea8d831b9442b8441138d1216471826f11a909e62228443112506be0d7821104f2157c51c817b0dbe138c46f43af842205cc0bd8d2d0082001c242855b0d8214e41d781f48ccf111421e882284f306bc108866702f6157c6d6844504f1199e2af8dad088a199c135826f1069199e333884a8f9f11146d54141828228ea376c26f0f7906be3e781af0fa60a6c376826f088a21da372c26f0dc91f4e4d7829b0fa51ff62af809e8dd71e5413786ea8fd3025c0cb8cc48ddb09bc37647e3935e1f4e22288568f9f157c26e809e8f9b10143f446c1800e1b0417d86848f93026411b446d88da247421b89228e131c2405247af843207223d1c50b0691034606880f08ca319446c6883a88c31184680475d8c8a0f12399c3a90e351c76350842a8e372a740be80228917122424586bc8e331b5423c47179286111c41b47158c62134402b471386322b92388c737027e2012387c0230d561c3616d84a48d0312b416d86808e170e3c1c380a48e131b4c383c3910a491c0e221888e8e030e2c415867e8dff1b4c052838f0a491bf6549867c8d331a6455946fb998e347c69a46f9874a376a37bc6450a711bd604c84668de70e9429c43b387620ecc1a58111085d1636378858c8d7b03b435e44a186ba12841af46e787f21b9a378cdbf078d1bb64fe84dd142d1bae3de84dd0f611b9e1758c98835f157c4a284dd035d1a3e1d2868e8dcb28ac2208876822b033c08a46bd81ce008a347c94f0bd919d62b78a3a88b3116435e43ad875a1b12317c645019116862d0862e8c6318c43478a468a0f0e8c283457988123262283cbcd081215e2227c61f089e114c52d44558a0e1424052406980d225fc034845513bd01a633a82a100d2266a0f3cce503cd182630487b08dc7074c2f2441f883e0d3236fc78904e21d2236ec3a30d891b6636c87288db7349404f46d988821f3a04fc09f0f611b5e06d83d100450f7623083dc8dab02640a146098eda099c3c441c7881e3172046c1c70c12071200ac1c7002a0712025c0b7011900f6025803c8d5f012c357469b80961a6a35dc04b0d751a8602586a08b33012c2cc40e9809603a2369c04b1121069602581a48957012c255442180961082368c04b10911b160258cae8d5b012c50f43d380960f4a2cec04b0b3907d602581f480ff012c03f46ab809632ca035c04b00d51aa60258db88d4b012c6584693809635aa342c04b1a811a0e0258c488493012c12445c58096171226ac04b09a91a060258cb48b1b012c2c641a78096069a336c04b17b519960258ca68b1f012c2c7452b809614aa323c04b18c506060258180814b012c05240238096008a322c04b18850b5e16b87c88c6b116c65c43eb88b622b43ae842e87bb15641ee83ea8c63111422188808c5f294c22088828b43111421e88848b0b111439444cf8902074c20044b981b210ba254c48103a612a2231c26f14050bde22d8462826309bc50040b5871629dc23d82f7016a04c433e801118cd12a6120840088ef299c27340b988ee14bc05c44778686121c278828b197d0786040835e8173012c14b8355090e078405c428f86860bd4147842e83c30bd417181e1050e1ab216cc04b0d42161401142b588b614cc276842a84c3154420780c2826b012c25c40c38096116c5a080c281c3116c23b40c985b20f12058c0c9016204d408d82b501c1027e3eb826f0f11) (ReplayFast.packedGroup 6 0x1844172857d07d90ee624c80ab0b0d0a0e15d812708c20cdc20183a9026233bc03683b905f6183430885dd0afa0a0c1f6c8271376343442e43b987520aec20183b9066d049e1d48403066e1184093848b057633bc0bd84a70a6614b416d8409179a0fe41f680e70c4d126642584471301122e1c58b7f0cfe3334682823306e60292093c2bb08c20cdc20183a9026233bc03682fb0c1a177414182db0fc60d341498d0308ae35cc32582cd14f6003409384488773212c21d85870a0e2612141c579059a340c2bd828285cb10242bc83350af60b9219bc2bb080620944c3844110950bee683879685771a6415d84030ccd0aee13783a9066e33bc0bd846d015604c42a185610c1a16d4036840307720aec623829305f5118633083a88773117423083b8866f100c19b83b50ccd04f609e8a7a866f20ac677826f0a860ea409886ed0536118c24583370af1122e22087ba88c315642308ca319151226222870285cb0b945c14403853633ba1d4c3a905ba04c42b086110bc2157c04f840305ba04c43c787991aae1e5a236c29919dd100e2af809f05ba09bc2ea87c10f6e120c20144638abe2cda055ccbd0156122c3f8445f8e6a35f43de44598a8218ea1ffc54507fd0f4600c83d0835f14c40d7444987160d8a20fc4890e1910761d38c528807134420143ff89b612d21e8c00f095503a605580e886ab0d5435440798a9601e21d4c06d19dd0e8601b886a851b1ed420287b0837b304c58c830d181501b614c806c835f14dc14688ac82830b5416987da814f155c0de406d8d6201b203ec53707520e9c341825880db0a4c03e806d014e13ec20e855f013e04c417381af02821ffc29e879519fa18342ee83a1133a370c4d243a18262110c1698d031365050609885430ac218342da814104de118c22183a082830aac09881410542353439541af85561f34202811d0fb60b4c605407d852601f20a4c3ff0f6d01f6053806d0abe052404f829b09f601f40d783d1083b2dfc666841b89fa1b4a1e8c82107a2214442d884d05a61eaa1e8c4470f1506be098863d00fa1584306818b0b6a06bc33f833104de0f4462386e5054e139c4f543d18e1205020d7c1310c7a01f42b0860d0b6a09bc0d782bb0742111c16984eb10f50e8622c891085f70aec0ba8351088e116215dc87f088e283a0a4c55b07461ba45e6864f08120fb417d80b50dcd029e14980a700da04c42af84fb0556092c20b811d1839029e126806d0576024c0a480a685770a6c036882515160ee422f820d8da614943f4870a80db01b41d7420b939a10f44da41bd8da21bda036c1bd00da0a4c2af809f041a06843fe81310416089e34c8798841b0ffc3fd87a70f1e1d7c3fa87f704820a9c267420b99fa18340c5853d188e169c0ce81750bca089c550822503a6082a0dec1bd0abe027c036820d05260aec09883d119fa18342ee83a10f2a1e64443878c874304c41e88cfd0c1a16d420d83a117aa10dc2d68d730202324413789ea883704c467e860b188a14f4137867487a305043cf81310a86158430683a104de29021d0c5b50bba221c20f42bb880a1d6c3e687d50f1a1e943f781d30a860a9c2f3420d8ab61ba420483a3179a0fe41e280e707da15ec1068629087618fa106c2bb0d8906f614d806d037a0a4c098855f039e138c2a185610c16311444e8d9108321ce431c820d08961cfc1538c82837b0a4c14d81bd16c620d20dec06d0abe027c0de83a087970f2c21a843b11710e861d18131106a0f4420d860d0bba0e8419380170c7220e220dcd5d19fa150c412899087a304c40ce8c4702810f3e5e183cf07e10e8623e848f0922126c35e85f2837b0e8c2ad813107e6358c20381bd19861bc43c98763100e200c40682cd01ce0fb467c849916da1b4417d82bb083a074c37984d50f510df621a863e80db0a4c036434d869a111421b8852869b26ac21d884e823314dc62983d080db20dc2ab806d05ee046414d879108761c8a141c8570876271208cc557106e01b417b81310db601f414d82830a861584306826f023212043dc843b10e2218c1d08562850709bc43d843b1451046643b843b144d01f61ff878f04de1eda036c6db0262157c41984170b8a01f43e985430ac218442be806d087a0e0c50d8c410d4d01f609882830836140408c807d059e0d3421e878c869b211c6e189ac859f26bc21e89c680fb04c42a185610c1a18442ee818b0afa0df440284811a06221c67f82cf0fd61a9c1a6807d0b9611241c18c410f690a0e098882d08da150c2b0860d0bba16d40c58805050629e43154283910e0a0c41745c5853620d45b183a51992336c6ee86f101ce171415e8684906f20dc14d8666906f0a4c41b483987a20c9a41bc29b106d0f4612286bd07a21a1241bc45d0caa20d641283b89067101c036469984de1f0220fc26f0d310a0e120858103a60a0c20f8a128fd71a9c3f581d3105f09bc4f1482d923e10f44e1482b84de1ed2315c62b153d1cfe3f784450e7d209e4838445104d19d60ce8674904b09bc39184410f25206e4b2843d12ad1cae55389f5144216044904205846e2072045c205011510e600f834a836710e422381b28e07110c395469988c6288202bc81b00ae1c0a13cc2790d3120864d1844710ad1a6653f844711450f9e1f3869883630a142174199833206c240ec13b0391))))) (q (q (q (ReplayFast.packedGroup 6 0x8640e540cd81ea143c16380cd00d20a4c14d84130b2a0c3a066c0f504aa01a414c829b05260b1c06686b50aaa128c20184bf05c6125c29c80d107560e82171c32d0806367425f85c305c60c6a196c5ff19be0d8a18dc57d06590b8e4a085330842122c01b80970c410336163829b022a01a41638293053203d418d823d05c60a6c066425f86862272066c4870556051420c81cf097e03c4245898f019a086412f431b81ea0a4c155829b00ce00ac20c81cf18390b1e07a806901da039c04685cd0a1e0fe410f827a81eb01a4149829b18fa084407a82c7022a0fd4208830f80560aac2e1849a858f0a4c15582990536105c125811d09361be41a1813e81eb0a4c63e825505560a6c013802b01ea045603682ee81eb156c24685390756045420c80f485432ab411b80c506c503d60a281cf01a200dc25a402784aa113c013406980d203d4132cd9b04b103d614d80f51b2108ee18f83030602028c04c8021047503d614d86d900d215a407a829b054201a463e839305260aac132830f00420b1a187c29b04ca03d407682a100d231f41c9829305560c1c10a83a9060503d6149829b01e90be66c382f9180e0c3c60242f986120c6c60642c786020c1a150c29b0ca601a2144c28919421bea0ccc219038503d61a88a8b14e2110407a406985260a6c14c839300d2096429b809f023a364415583c917b205141bf8b75176e2d64091c12302421cf2091c12308c501a614d806909d5009e12a801701da039c24886d1091e31b4013406980d232b414d8d9105260a6c20b84fb095505d666a8c8f058e0be42d5406982ea01a41498cad07260aac04f806706fe30620bac2550536113c6c8406984aa0a6414d829300d205d40a985bb0332134415083a301da023404785cd03da164c2c245bb889e0a820f7c7e108861fb20e0c1c103dd07c65f78bd103e22d5a2a1c585131e07121d8c5a70b0a08ec10f81c2863b337c23d410d821a0ec41a38430860f0c1c2a18c05063a3032183cc13060e30622d9c17b04790f8e249834187c60d022d6c5ab0146122a2d3c0970132145a226c50f026a026c2264587892635222c2c219046d137626e821f0f5d137628b87c91039111646482fc869b09bc1a640cb81960cac59a8b28875f134426e8aa286272c6460c831318250b461d782d115490cde26e84c9075e2d5c548892900f62302015c351088a00aa17dc337153210ec452428385060bea015c02b1a1e0a8c15289748ac70f7c27842d185a20b5454743af85a60b545404147828e19ba081c103102e204c4f488108207158c1d782af04de175408187c688ef0474155814508ca07dc23b8bbb17ee074c2fe44c78cb6131c30c87fc8afb119c37a80a3047510ce29984330c8907be5fc8c0303de2d7a2bdc13509e634f21becb6306f90c1e1838c0a8a870c441858c068773150c1dc45638f361e5c3ca81030f3d137e26f83ae85b7302458b832518390a8638982a1054a0b6a2a5cb3b166d150e26f84dd101d150660a8b170626303a29ec06d19d906ce676863d05fa06ca27ec46b08f10df61be864289f7210437c44eb80da2a52273cc4b152907ce2a9883c827f0474036809f0eca1cf440b880b0f8a0ee409f81f2899f025c0cf44998826348c20c424384861a141f18498896b33a459b42af90221bb43ca425f855e097c3c34279803e09e2255c2ab0496105c08e849a861b2c5c1868c0e893711940fb8c1a847708dc11d44998a6a0d04342448b83c609ea13cc3470bad015e266827900ae040c38a44858fca111421b8730889b124c636851686830d0427843ed87da205a0d5c705035617242268ab088ef1d8c21a8760829715e4073814b049e346a236c92709b224aa204c60f08c10fe64a08134865b16bc1f84265878631ca014c02904ca2cea190c9ed065a0c841fc431f88da1024186831f181911b66038b0f06263012230c48d08b329bc1d68022889f123400b44478eb61d921ccc35d19aa0122041c08307311026588830716290dfe1bf880907021f721dcc81709b22042125c24b0d0d0dfe1bf83830fbd092e12583b8880f1c7c222874a880b00fc17642638e921f5c138878884bf1014131825f172d10165c48be08807007c00880f087f7113c30f869714d101762c287ca8093012402e43f9865a1b821f6c7f9103211642cd43b990160fec3fc43a98132317a19bc4450cf5064616a839f03210cd659f805518ce1b5453d42fb90de10ec50942f18bba062c23b8d0285cb23a42238822857715f4620412f825e02241c6847a851b241c21e8908809f013c12c4283888a19c2113c227140e10fc50a4227887a110c5044149913222841798882826323f421e88fe824f24dc21e893880db089c093813100da1e34202878880db04c409383f300da052419a878b0806111c391406d82621e1c2af87950292100c3918cef0c6601b43cb88250af20b34178843b066216ec3c8414982622954093413184de04c41468126826309bc20181310e4e33bc141817b0156111c3d9413184de11b409887bd057605242bc845d059a1f1c68185db04d616cc3b5829309090aee15d81268293049c0a487b085771eec20387b0824f049c15d8d150f0d0aee09382ba81bf037c3da42bb8abe18cc141c2710e8d049e15d879905760ea40988403066e1184093828319de01b40bd83b905f6) (ReplayFast.packedGroup 6 0x9641f18404808f007c034829900aa096411484dc804f007c2878027003e0a6c14985b300ce015412c8175008d015614c82930a6a091424580970a85011e155802b060e337c0de4027809e03b400f82990b4e317c26e401f98fa027c023806d18fa0a6c149802702f605e40d1812b003e075c176401f85360a6463e8047004e068c095817905d20a4c1558069008e31f40368153004e06cc0d1825302f205ec0b780450536007c350805500b218541c6808080ab156c22b8d73193e04141f8401f86ce2f0c0c78055071a007c1d6808083670c1c6c48bc30c2a0d8c22b820708f1068e149806918fa011c013825702f62f34036815303460a4c14d8c7d008e0a64022802704ae05bc0bd817900fa070435781b30bae333c6d7867c83670a6c0348c7d008e0a64022802704ae05bc0bd817903821abc5e681b3199e0d7c33e820709fd06ce12b807d078e0fcc0bc816f0d5e0b340bd816305361a0c20e81b283831abc166806d066220441dc8cf91029010e65184e11a69009e0348c7d0526011c036815305560a6c10880270086070411882e705360a4c20281d78c720bea0e0c2bd080a0bb412c800d006a14dc29880fb83ae03ec30a84150672150207dc64b01f60f3a021cc7d004e0a4c023806d0536010c0e0823184b214dc12385d705f507060218027008e01b412a8c7d0536070401b83610d11070607880d30199010e021829b053201a463e8047004e17fc0e08259046202fc1b385310a6a317c00880550486185445f4243993a35ca118c06d06c61a220e0c2990536010c2ff802700d2011c07c8cdf02070d8c23c84031325010e03a806918fa009c149804700da054c155829b0206096412381ab0592010c342812b067e0bea0d5c31f1786192c30a4103804e01a463e8293008e01b40a982ab05320a6c08181aa825701b4344410386ce0dec108806d02a6100c02a8103025635ca0d5c31f1b12072c5568362804f0844023806918fa0a6c14981ab0382009a114c3c301f20c72013c29300da0a6c01382590a6e091c2eb8ced0c920462013c29300da054c14c829b004e03b437c83c30a7a04bc0d1835e8383084403a81d7057a07f41e181c101f211ea0fec07504b2046414441c187861af423d8195189e070a0d5c211008e01a463e81ab009e15e4149806d02a60a6c37c81a300da0d7467641ab80d215e41088c7d0526011c0368153055601d430a81ab0382071603e83c8838303b46d78c5e835715e418f81a386f6040e1dc83ec808f0a4c63e819d0206011c129816f0c1e05e42308299053601640fe834305f6065e1a68282827f0c8c1848b108103105419c81ab00660c3202cc02b05ce027c15581410355011e0ce8103052601a463e848d0c1e0a6414d813f04b214dc2988245048e1afc0cb8243068619041a1809f055600ac02c804709820204626803507720c4a040c21b013e183c155808117de302c2ff85c11696137c236404780560aac023861b006a070c10c8c590a95011e015860f09ca12bc15581a101022f742ff83df008d016604f802b0c1e0aac16680810bfe01641b181c10982068c67a8339183a0c2c60741a388e6068a0e0c5850389068e59d8463117a0b54452419785260a64246813f04b214dc29886bf033a040c0348c7d053606841738245013e13941558141005606ac0cb821b09820c1c6058d2909be07c42364197848e09142578bdd032e00440d181e30146192c1a441a397a22fbc02381a300962fea0cbcbdd048a12bc0478231008d04fe0ce81030526123414c829b03820d04202832d027e065c0ccc2a1039504fe1968199027d07060ce8103053631f440f8688808f07c40238bee8357105419c8c0882830504266419d82f632b2081c0690c1e123463e829305560a6414d809f02062f3403e83c707920fcc16681ab02c605bc12985390a7606740fe807f0c2a186c667833d06860d5c17181b504520ee40e042e3896213f20e0c4e5095e068418981c10cb107f62468509036a13c20d5c1030c1e01f41e4829318fa12341558299053609642988245048e046435f8bd90d2600d40e5850918b2327408e854a8207095c076825502060654046413f85420cb40e141038c1e1914066c229011901a6066806918fa143a034c29900d205ec0668293053604fa066c0cd00d2094c0bc817b05320a6c14981ab020607f430082c785da14b41a041fd8b4200ac0ba82ab060e05b467d889c82070a4c14c806902de03340d5817902f6095c0b182ab053610cc07a811d0206312c12f814508ca159429681fd0ac60fec394835b16f22eec0908b5c83fb11940ba852d0ac60d5c0fb81fc84bf0d0c65c8d710df906ae129817902de0a4c14c829b18fa10242468563068622742328615052605ec04f894104a605e40b7825702c60aac14d86af0c8a0b341ab83c70a720fcc29d819d03fa06ac1e582fd07cd07f660b8c110622307a0cec19d05fa054a066c0cd0a1e01b414d8c7d1529033614c806902f60a6c0bc816f04ae0a4c06680d101ea36420bac175161903d621983c881a30bac6678693092616b2066c17b02f205bc12b82930536183c2468d910d5e333c34984f10a1207f2034c0d1019a096403489410232143c036829b18fa0bba068c29b053201a44a080cd04b2046414985310a6e14d412f86be81030cf40218081014a)) (q (ReplayFast.packedGroup 6 0x854667825303ea00c40138bcd0ab900ae0bd8d7700a9009e00f802501620df42fa8ccf05360a64012804b003e0a4c10a817900fe13ac09a8d48804b007c62a803100960a6c14980270ad215942aa852f0a620f2412c8a23004a00ac02b804707160d8c0a68ccc808f0aac02340578066017c3834047808e18c4024c049161e0c646024049864a0c2c5884047981606f43e582d70fa1009e02380310096007c14982ab05320a6c04f8049023a015c013838b167e335417c4027813e047402482ab004e17fc02e8337055d01762ff82ab183a302c5bd8b5f088e31c41dd807b0fb5009e04f811d0556009c66a836905fe00842c3806d03dd015e149829b0532007c0258031008e012404f805707160d8c2ff839880af027c08e82ab00ca17fc02e806f18ca015a037c2d1075e13442bb405d823a0aac02e8c0a80cb027c08e82ab00ca0e2c59f8cd5063d019604f811d055601745b9806500ae2d5c59b847308e2047c18f8bad19aa0362032cd29011e0c7c0088c8e80bb050404f405796ae2dcc0918bb48093027c1558145093204740e78c091772117c59b82d508821f9a023c03105260aac14d8057038a01b4038806f0126054c32f8143167500c6023803f04ae012c00f829b00aa00c41e185690536011c00f804b04ae00fc02a8031009208a400f804b04ae011c01f80550092095414c829b05260f0c04f803f055604740408019004217d41c5847b025e1fcc02e835f0a8212c436a866d166e2aac27783d701a201945a5832917e9034621d876081030f0c073803f0d2602042ae824f05d62dfc01140818df216bc0a5852d1a9201b405a8cec80ab2a7455b4049808e0a6c0188047007e0954025801f05360a4c07383c30782012462f8093013203dc2d78c51155615ec1f7859708ce1a4c27783d709f5012602383c3013e00fc12b804b003e0a6414d81d5042a072c04480210bea1fcc1078a6c808f0a6c02384bf04ae012c00f81d507d20852023c257003e012c0768049008e15e404f855d03aa023462f82150042056418083bf06410126040806d003e095c0ea829b01da12b412a804b0526023462f81cb042a008402a8c4b06021b64291804880ab056c1558055013e054c16d841702fe06f440984c91021020614d80ed003e095c0ea80e70096023462f85cd06fa072c0d2820f19aa012436c4069902a204c2f8881880ab0fcc64c824a809731f400f829305560a6414d84f300da054c02a8115009601a406681d515ae0202066c17b02f20b9c17682bd0cfd02062798c7d0422096404f82e70a6e14c412380fb0cfd01a614d8257007e100c35c404b85260a6c14c801f18fa13cc02a811500da054c155809f00d2012c2ff84490255012e2798c7d009607bc1c581b306b9012e62a8299052613cc63e829b04b2072c12381e90102012c1c581ab06b901a614c8c7d0536095c0ea83e903962ab4224868880ab31f4149801f09e601b40a98055019a01a414c829309e631f414d80d102f601b415788150f3a1d9425487ac81a313cc10881fd04b219fc29b82470bae14f2066c05518fa0a4c00f84f300da054c1558579013e03340e2804f0036024c0038377006606f2066c29318fa315404f829909e601b414d825701da0754046808904360206224876510221f8416981f080ab007c02a8081016300d42c58d9518bd020602a806905360a4c155801f09e601b463e8153028e01f41e38417010205bc0bc825308b2106c25d81c8810331f402a806905360a4c155801f09e601b40a9814704b20464275406984aa095c01f83c10199015663e8293003e13cc036815305560a6c02a81470389015663e825504ae039c076808d032a0df402a86dd082d01760a1847a80af013c1e4816f02f210ca02ac0ed0eb9007e00f805500d20a6c2b4840f00b9015600f809e804b338c4b787190605007e00f80250a1d009e040813f0619009614982ab004a0a6400f817502f605e41298027008a0a6c0158179060e05b40bd8163090a33ec02b40458c020b1c1734027803e143c034802504ae2f3400f8293053205bc0bc802719d6094c0bd829b01a210cc2d883c70aba015422680450bfe03fc2c580db0ba60d7a022c067055603fc06d8113197211bc08e8312804f1abc07a8044804b009c012826480ab1afc2458357067a0d0c171402580d2009c01286b505360284018c403080900960138265004a01a40138ccb05260a6414d804700aa17fc66f80f9020600c2040cc05161e0c5c6044055803e01a4013829b008e12fc10a402580d2009c66586b5003e0a4c1558299053609340d084e500aa096402785370a6214d4122802b0ace122c04b8219028632741d885ff18be2cec01280d308de10b439d8735010202c45da408185aa0204453889b08a62262069c02b0556025c0a1820906c60874069408185aa0202058cb73175a02c45fd40d39676034c4148b4b16e22fac5d480b11761034e5b98bd116ae076c5f740819142229c0a485bc80ab01a40138ccb003e0a4c155829905360954023802b00aa020466f803181f200c423c80f118be034c6ed8ab48103337c66a830680ab332c01582ab047601541d8836d092a16aa02ac4ed00aa0ec2023c40f19a5009e00f8027008e143a02cc2590a6a129a023ccad008d015631b827b03260582023c047003e0a6414982e700aa) (q (ReplayFast.packedGroup 6 0x155c17b801f0cd100a600386d10aae029c29c816f0f9d0056358800780123494149829b00120a6400f8029006e01bc17780370ab20e8c00382570029001e01480370ab2001c0378145006a0e8c00f84f5008a013c12c4045848a011408c4037803e00dc32d4045931e034201bc029000e00dc022841500cd011620a8058806f00a4003838b16fe00dc22d8db11a6a12c436a86bb0da602ec2884037800e011412b80590786112402a8021006d016627a80b480ab13d419a404596fe046412c816f00f900d6003817b125a0152014c299006a00a400f809e806b00a400f845d07ba258200ac01501da02340ac898e8053007c02282ef008a001c014816f00ca18e45b186bd0bb100a600f804500b2205c061803500d2015c16181450db6105c125807b005230d2034c04500cb007c4b04045803e011420a806705f500de2ff8aad006e070c2678088808b0164003806502de02040498639008a116c1d286bd04560d641e4835700d236c2040c06502de001c049825700fb01f408c80808127024c04d80330409020620e80ff02261b5a032c01f00ca2d8c5d34065802a1b6c076808d000e01941e18ceb045202040e58a6d032614ac3314065865a01940c9821480b3001c00f817b0156016404fc0af05dd0166003817b0156016400f82ee80b3001c0bd80ab082a007c02c82fa80f7105c1258bc480df321c28182a880d312c4289406788b6198a003c29b0526001c004404f82de01a2003c04f1b22013c003801f09cd013e00f800719961174344402789e214340da40079a4a007c54a804f004e001c06380e1082a116c07b8d34809f349400f8a95004e001c0d780c704b203840bd80b10829009e0138d25003e2a5201ac2590a6e0c52013cd25003e2a1c0e3801f19d9005612c804f048a0052003c035000e007c27a8027035e019c55480cc80cf007c35a8a94804f009c01ac007048a094c12a804f002b263c00a40079a4a13d400f8007019a05ec2d98c7304b1001e003801f033a019c07380ed006a15440228a9480cf067400383a504f20964663817905d500a63fc87c505e61c42003c007004f007c0144007800e03b4073802718ba15441df840f0a7204d408485de804f001c12b84f5003e001c5d38299004e06746e380e701da04d40378215011a019c0df85cd03d901be010806f0b9a0232037c7a309e100a66928a86800f0a6412c8d25013e13d46cf817b02de007c0378113131e03fc03d80930136001c084865f0d661b3411b814300520aca04fc01f150d01ee12c817902de0a6403e80db00f501be037809e81a32dbc084865f0d862cf435940cd882a019c36d82e706720b4461640c788b61b541d983eb085610e408840b1998e116c05840c390221314409409f8a5e14b404f83c909e20bac1a28d1680df14bc1e485f500dd02c6144822a815f0afc643409f8a5a0044007850d0a16078c1a484f0803f0a64036819d003d023e119867c810303b431786bc8037006c1768da48047008c1a381a4803f01b400f84f5001101ee09a80231a2213c4037c50d03c501a629c83c90582125a032c32d033100d65b1803480bb0de42d5404786f60bc200fc29305360024036801f00ba118c022843b0f7209bc3c84045808a011a02ec01f032e00240368045103d01660d780e10186096429784bd1159007e14d801f0a01012e140803b187d007e14d88350abe01b4149800916c60e94025851f0686141416e80570536007c66481190bae0b341f98259003a019c0b185630ac211f430685dd093e1b0202bc3a501d6376a025c29b064d01261d2827916c600242ab848d0de6091435e8314808f116c1d2842d01ee1bea022c45b056a18d4147868a8087279421e89e2807707340808514806b04d437940318c4a31fa015c0a3033d009e418843b1249009602481bc803f36940e24009804a00c4025801f05320a6c0218009144602c4066802a8013010c00f8031008e009c0128299053600241c5803b0bfe00d4057403b803e00c4023802700120e2c5bf82930532012c0218025053600ec25886d5093a0d7c15e82ed001e05e40cf86d3038500ee08e82ab197629ec20a84570226152c01d808905da2aac160834080130a4c14c80430062011c08e802505560a6c0a28499039e04545bb8bb9166e048408d8b5b175e00ec00480448087007c0188047004e0094025829305320a6c20e80570ad2159405080b1191e14441be802b045a08cc0a681bb03f605bc341811d0db20aac1a983b501420514063805906fa14b42988555077a107402186d700ba31bc2c7835e80bb0aac02e835709e208ac23b81f7026e1e1202ec67d01960dcc0fb825f192501665bd8b5f01c62ef2021cca309c2010c59d81f70e6e1cd42648c1e80af009400f8031008e009c170841d00960a6414d8057179a2dfc2ae807d0d0a14e412c8155092e13b433f40578526007c0188047013e009401382cd00960a6c058837d005601f40b183c707e6047415784c70896015c2158cb9066201b40344057888a2582023c17b00b100ae12c82450429009e012804b003e02c401382e711de05ec10a4027803e012c01280b10a220a6414d8bd900620a4c155802b0ce617d4667807d042a084c0bc825300fe07d42eb8111034a009c2aa80a1028a047423b8b3b0e49009e012801f009600ac33980b10bea) (ReplayFast.packedGroup 6 0x178c50a8a1118ba171c02d83f300de0e0c069403b813e0a5c03d805700d6001c03e805700761bac133809280d701ac02b804304da040a035c05700761bac136809a8077015c01d810c80af027c06b806b01aa027c08680a503d620b414b80f5047e09d40438077059e349402b80c70fa60a8c082407781aa09d404380a502d601dc63e811280ef029406a806b0416089404f810d105a0a5c07a8617098a11fc04885dd03f21f4c2fd8077068625c4290406b80d613d40368d25010d01ae06a806b022604540688007021209d463e8086822b027c08a80d480d7027c06a806b01a2045613980d785360422035c007021220b4063810d013e0a5c07a80d70fa609d404385650a5e15540354113936210f44e4405d868601742d5842f06da04b202bc0571959044617a8533000232e2086c09f021a0a6c400410d844e099c3d040578686015a082c1d302090426498843d125d041613f84010b72149c312856e8207236c21e88d881eb25d421e897681e3258c21e895481af08fc1518545090631fc200861d0b6a0014326839d04f901f603e812681ab260c21e898681a3233c21e88d0818f26e421e89d081830a9c152804280fb099c021407b80fa01ec133882c815312042f38529080101ee03d8007018e09b441640a5813e0a74146809f053a245404f829d0536099c098403b8a920a9c2b7861d0b6a2dac01d8c90813f1744271809f04ce194204fc4e3000e09b405440958aa6156c20a4023821e008a01ac007006902263bf82670f8501fe364869080d3059c034816502d22402034c8fb02ca249a02dc6db0fb10166304800700b2135c4664059800e0164136874880b3001c26b88dc803f1d9c2748740800701d46af8003069e0d2404c83d28007000c2928d5f003e13cc6cb401f803e342c668401f81a201fc214801f020631bc6af800300ea253c02c82491b161aac0c0871b094a14e402d8c8f196e01a445582770196027c2aa830480d322ac38b405981a2066c03f8429003e040c637800300ea34141b98d0b0a32129403485eb00be34144a780d500b2029436980c1023a035c189808901f602545db40d789ae1d2206ac05f040605c40b9829f1b5a155430480cb11560c12068cd0b094d01fe068807f1a6a3342068cd5f0a66121c4c9842c811306b40dc8af480ff109c21182cb000634146858203079a01d4081801f094a0af4020807f0406001c3568257030208d46c283e5152501fe1018371003e040c03a84690da6041c01e85cf1b59007e001810300ea149468283731a1612942538d17057a010400f834b0d3a080c0448d7300fe108c2cc86d308f6034401e813307863342068c4f30d5a00042ae4089884e022423c407f840611e42168c7b02e21a8201ec29f020e0a42001c4b300060e4427c859c800712cc63b8cad06ce345c01e848700060e9469a806900fe053c2c681f3131d01fe2598c7706ce121c68b8003007a34d42798395018a02fc078810300fe035440e80d1035203d43a7407f896631dc1b38487195a345c00183a5007a34d4034855500fe05c40b988ba80ff040c259848718ee32b41b38d1700060e9401e8d3500d215542ad8395018a02fc078807f0b1a043c1f9881d0352098c3aa87530e8a1d443a184d1054e311a068c13703521d0a034c53918d6035c03f403d86ce01d40348395017e31dc656804106ce345c03a82bd090e040c0348d710002000c1aa8423007a0f6c1ea83d90d5a04140688dcd1175034626180f1103a0342082c4f3131d00f603a803d00d313e4332403d86ce31dc68b84870006332415e8075195a00f42988103000236b42138d710d3a0a4412b8068820713d46cc408586be0d7404282ec81c705440c48007030d021e4db843d139d013e14b8343010e038a024c04f009104060808d3280af164402b81b48203001c45440fb86560c4458840f980c602fc35140f58eaa11443a640f1812e3182076c30306020264100405b817a016a075cce105860c04162842a81cf15c46ad40db858625bc06d40e3890e08f41a1802681c32a74496870e81b733ac1ae40d98a8e356c3098d568197032c61d40d1874a0342069c2cd065d03464a786c6819b019433c87331b95032647b843d11e1031e06388ed086e23d2063c435087a23aa061c969087a256a05dca19087a28b205aca31087a2872058c099067a0e1433e40af92d610f44ae4083854617e44dd406f99f601bc0418c74815700e40b6406b997213dc27c8a9300d5029e65c834300b9027e4b5843f1299026e47988f880fb239403e409392da10f44af408d943610f4517408b927a10f449d408981821aea040c10d07c501f65098435142901ee4ac895112a501660858058808f15bc2cd80470c3901be19e836d06b901a6330829e80cf1224346872c802b11fc00a4065874e032201bc0370bd901665f182d880af028c23a40558d261c72027c34303ba16ac1bc84b880930d0c2d585a706da19f2022c38f094100de00385ee806b34cc014cd1514e5007e01c808a802b15340c684cb096e34da004c4d305c9001e149800718fa002400a8655006d00560038c7d00120a6c00f804505360a6401b80350bb200dc1d280070aae01240f38b63002a00d407380ed00ae00a434286390d3d012601b80350092001a022c03505dd00de14d801f12c200d614d80070012)))) (q (q (ReplayFast.packedGroup 6 0x441c3838f0d4a006c1d58468803731ac0118468802f01441ae40138022003c14a8293052e002c0c280b9191a0cec30380dd030a041c00b803d0aea11a42b9804280230a5400782970526002c0c280b9191a19fc00886070509004614a800f052e0a4c0058185017206c422d80170b3e00f2005c00f05260a540058343002602e40718011129e01aa005c0690016037400782950526006c00886070676005c016868f006e00e40208449004d005e0a88062801701a414a801b0016003c14980110cfe019c1c380530d1e005c234855500da202c036865d10d901ae0298d5506b901a600782950526006c00882850d2a019c029cd5500a302ac1b0401b80362f8c6c580e080370a54007817100c605f400d8537084a037435082910cfe15d4029401b883e003c0be8b3304920384087843105220cec11086fe801f003c05c800f003601c408786808037003c14981b1094e16a461e400f801e004c149801b003d01162b288ba8047155445d40138686004c28a83d7004613e41e9870b03c1006e14a8045052e014428180670e16002e0058b630035019e047852480a3011414a82970cfe014c0288233045a1c2c33e4051852a0a5c022867f00a614940ec870a808b003c149833b050a109c00e802d850a01d42988291041a010a00ec5650069005e28186fe801f0a2c14a80450686018c0ef815f02ba00740ab833b00e601ac06e822f001e0a4c1c58d73199a160c34d802d0da602dc1b185f70986154c15680fd00da01a409c805111ad003e14a804506860cfc03580630676019c2928c9302be057400781a708d202dc00b86b906c5019e14a8297008a0d0c1ab8063003a003c033406b85260a12033c29301de331c0134063843a0792022c28b085e1a6c1458431074a14bc1438044804b003442c8024809731fc3098078804b00940068776804b0004006800701c9000601a8025001a1e4c6928c4b0f3e1e3c228878900961e54000879b07062d9463e87968003018c3cc804b0f2a00943c48d250f3e00343c98c4b0f1e114400085650aa61e5c58681fe80c7012c3ca80250f1234943cf8c4b0f1e00343c984510aca154c3cb84c901b1012e012804b0f1632546bf404b801a10fc3c94025804e0036006802f004a1e7405086de804b0034012802f0e7a15942a9873700961cd423f87290992332c39782f30a7602843968485032203fc075825d1741012e025800d004a00bc39e85650aa614b42978d25014200c42428063014e143a031c67f06861c02025c00d004a00bc39e80a100cd009600680350142019c01a85650aa60284692800d004a0a6414a803100f603cc155811d0096099c06f87b10f7a13245bd404b814200343354025806a009400680a10cd6099c32b4025806a15942a98d25001a0094380850e804b001c2b2852d0a5e154c6658d25001a02c4149836f06060aac08e804b00b2029c2d58025189a01f2025cccd0716000462784788063159429682991b9a007a017c55f0069003614d801f005e025c006821f1989003601a8565005e00342a98d25045a315a017c0350aca0034025855305360a7415c8077017e317c031800f033e3312006c00d00d60e240518099006a15942a9802f04720a6c03b402f80d600d42b28553001a0e2404c80a30dde2072006c06b06d60d9c04c802f18be0fa42c5800d006a15a40188565026614bc14b842b022d01ae14b806f006a15942a98ccb1a4a0264051829b00b201dc0768ad700d501de09d881d036d01be01a85650aa601dc6658d250146020423c8c27000e2c34042860500dd0216304811d00f9020604c80a3013a191c3774035806a22a203bcd25107d012e692804b052e01dc2b285690142025466583031a4a047402c807d862603ec6068319162901de2b2856901420254692829700ee2b5c04b80bd0a4a145a03dc77b0f2e099c3df4077999615942b480a1012a0c0c692829b00df1824035c2ab023a0c1a02dc0890f35011e023876d09b2016a023c06b0e4211043bb84e500d619ac390843b0eea1dac28387730ece01b42a7878104c21e0c152804680d70a7414b876b0eae1da4371818b0bf626ec02dc03f0efd011e02d8777008e15bc3bf861d07160bc202dc4410e420a7414b876b0eae1da40e982a3015100fe3b3876b115215942a88783054a016c1c58ccd0446359c31285bf007e04f415b405b91521d9c2b285510f0615543b9876b0eee02cc220861d0e4216d414b829d0ed21d5c61f8581039a1df4088867680af1b3c0d4404f88861dba008c02100220622025c2970555007e455801e80870de42ba8d52807f000469283791b4500ee01f8071024a033c26a80f6806311cc24c85650a5e0f22013c09f0536027c0528027052e015c036803b008602341fe8d250aca1bac2a980c1066602ec2dc80308077027c0528027052e015c13682670076049c3be85810b7218946928d67012500ee013806d015e001c0644027807602940f5810d013e01ec14b83430096121c013804f0b220f441ef404b813e00ec27a829b00ae012c06182670169012e04f810d007602940f5807b052e0a6c28283430102015c02d8267024e03c440d804b098a02142db837b0575016e04f810d0076029403d829709ea0a6c28f85050ad6015c02180bb0a7e09042a684c508fe022c0b5825104d6185c2d183b707fa) (ReplayFast.packedGroup 5 0xc00580e102160a7a001c02d0aca14b4252802f02fa2a7400785650a5e00bc69282ab000610aa016c02d006e2a741168c7d1ab100de02f8588805f00b401882b9005a31f4119800d0ad2104c6bb8c5f1a4a2c34003860903ee032a016c02d0a4a02fc006897d19be1474013402d801231f42884009802a0022015c09d08d1003e6c5800e801300340044029907e11a200ac00104e20404014802b000209b463e87bd00b2348c3df8d43002a0a643ac402b801a0004138826d0342040413487bb18fa159469286cf053214b42aa87c7094a1edc030845100ae2a5c07f821708d204da014c005034222aa011c0970c4500861808303004200aa00dc267000100662058026802f00140038cf700270a6c20380290ea61c7c22080a10e9d002667b8027053615942968d7f001100462b48034801f2f8c02a4005800a00bc6928780800b004445d80051896003c3bf8013002e24d43bb4017801e1dfc0088741002e1de426d801306f61e0c002840f0c0611ec22583ff0ef6154c3b680f907021dbc0328019059a006c2358cd7074a00ec2188cbf066233e43be401b8f061de4007877f00221d0422583ff0ef618b404c8455008e1df200cc1d1078a336c1f0401780260dec002800f0efe31f43b6838307021ddc3b7840f0c0611ec16f867900ca0dd42d281d080271e0c3b98547000a003c3bf80170ef2004c63e876d060a15fc3bd401780221d04002800f0efe1e0c00b877b07fe0d941588305059a15b200bc00f0efe00443a084db0f061dcc2a38017060a0e6a00bc55300350046695801118fa1dea008cd2b000a312c3c185450eda003c3bf80110eee0e0c182857e802334ac3b68005001e1dfc3c1840f00221de400b877b004614bc2aa83c50ee60b3400c40239a56006e69d8004802f154c69d4011800a34ac207876d001e1dfc3c1862d002603341c0876e800b1dc40278d2b0f06005c3b9800f0efe1db4002877909b219ac14b8769053a00443ab401989b20132002c0170ee21db41fb8773073e31f43bd80050ee61e0c3ba82b101ce2eca002c76d0ee6003c0028487003100163bd8783001e1dfc2a3877d009601e424185e9000a096c3b3401980ba012200bcd2b0ee219ac0138437081a04a43ba400f807e005c007876e802f00fc3b7843f0eee00bc05087808027103c665801318b61dea009c7730a8e1db40098dcb074a0ac42bf40138ee6151c3b6851b0afe112c1588397074a1b2a008c54701061daa007c4430ee1002e14a8293001e0a5c005818501720044142842b0a5e0112008c00f052e004c0088525029a0d7a008c00f052a0a4c14b800b0026005c02081830032)) (q (ReplayFast.packedGroup 3 0x6c42c4003800600d2012c40d0069002601a8007000a00240018c7d006e004c012800f0f6e1efc21f87b301b600540174009800e001401c801300b600d4692800d004a001c00780010f8e15243e38027005a1edc0048451073500e6003800d004a003c21f802708821ecc0748726806f348c01a401f800e007a018c02d004d00be0158c32805b312c01a402b85e60162005c2670015006e1c180588033349401a401798fa00d200ac4c900b1004e3ca82670f79003e00d80048017005400b400989b20162003c007002a004a001cd2500060034691802b152635c43234003801200342b48019000e00c40178565015a) (q (ReplayFast.packedGroup 2 0x3400580010006001c01980bf0011002e00084a70a5a0072002c02f103900060068027000e0014016800b0ad6005c0068859002601ec0078001002a1edc228802b00320084181883f00fd006661b8ba100521ada005c019006a002c3cf403580321f1a00dc0070013006c004402f818a08da00dc05b000a) (ReplayFast.packedGroup 1 0x1100020094018400181fe005c00f8001001605dc001800d000e006c0118004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18376 : (runProg 6 (evenMask 217) (s18376,get4 s18376 0) p18376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h91 h94 h96 h100 h116 h119
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s18376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4882 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1110 94),(R (R Z5593 u96 96) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2253,Z7701,Z2253,Z2253⟩,Z3830⟩,⟨⟨Z286,(R Z4991 u100 100),Z286,Z286⟩,⟨(R (R Z1470 u30 30) u61 61),Z5715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2512 57),(R Z4254 u91 91)⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨(R Z1815 u100 100),Z6815,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u119 Z2859 119),Z4640⟩,⟨⟨Z910,(R (R Z5432 u91 91) u96 96),Z910,Z910⟩,⟨Z2042,(R Z7200 u116 116),Z2042,Z2042⟩,Z3353,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5616 u96 96),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2310,Z7798,Z2310,Z2310⟩,Z3884⟩,⟨⟨(R u71 Z329 71),Z5016,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,Z5772,Z1554,Z1554⟩,(R (R Z2585 u54 54) u58 58),(R Z4316 u91 91)⟩,⟨⟨Z663,Z5276,Z663,Z663⟩,⟨Z1832,(R Z6861 u116 116),Z1832,Z1832⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z970,(R Z5457 u91 91),Z970,Z970⟩,⟨(R u57 Z2095 57),(R Z7276 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3495,(R (R (R Z4813 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),(R Z5649 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2364 46) 62),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u71 Z368 71),Z5049,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u119 Z2658 119),Z4412⟩,⟨⟨(R Z779 u12 12),(R Z5350 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1903,Z6920,Z1903,Z1903⟩,(R u57 Z3021 57),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z1008,(R Z5480 u91 91),Z1008,Z1008⟩,⟨Z2171,Z7470,Z2171,Z2171⟩,Z3620,(R (R (R Z4834 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4965 u91 91),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z1347 28),(R Z5679 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2439,Z4124⟩,⟨⟨(R Z461 u12 12),(R Z5122 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1756,Z6772,Z1756,Z1756⟩,Z2684,Z4514⟩,⟨⟨Z859,Z5390,Z859,Z859⟩,⟨(R (R Z1975 u110 110) u118 118),Z7017,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z1067,(R Z5510 u96 96),Z1067,Z1067⟩,⟨Z2226,Z7601,Z2226,Z2226⟩,Z3780,(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4886 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z5601 u96 96),Z1129,Z1129⟩,⟨Z2269,Z7772,Z2269,Z2269⟩,Z3854⟩,⟨⟨Z294,Z5003,Z294,Z294⟩,⟨(R u94 Z1479 94),Z5736,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u121 Z2541 121),Z4272⟩,⟨⟨Z625,(R Z5215 u91 91),Z625,Z625⟩,⟨Z1820,Z6822,Z1820,Z1820⟩,(R u119 Z2864 119),Z4670⟩,⟨⟨Z915,(R (R Z5437 u91 91) u96 96),Z915,Z915⟩,⟨Z2064,Z7223,Z2064,Z2064⟩,Z3384,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4926,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z5628 u96 96),Z1203,Z1203⟩,⟨Z2339,Z7808,Z2339,Z2339⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z336 7),Z5023,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5790,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R (R Z2610 u116 116) u122 122),(R Z4334 u91 91)⟩,⟨⟨(R u94 Z681 94),Z5305,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1836,Z6866,Z1836,Z1836⟩,(R u57 Z2941 57),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z5464 u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2119 121),Z7334,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3521,(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5654 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u46 Z2370 46),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z5078,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z6717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2669,(R Z4434 u96 96)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5363,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1919,Z6937,Z1919,Z1919⟩,(R u57 Z3031 57),(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5489 u91 91),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7499 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3663,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4978,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1396 28),(R Z5692 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2452 u79 79),Z4136⟩,⟨⟨Z484,Z5141,Z484,Z484⟩,⟨(R Z1760 u100 100),Z6794,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4530⟩,⟨⟨Z879,Z5400,Z879,Z879⟩,⟨(R u71 Z2010 71),Z7059,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z1075,(R Z5516 u96 96),Z1075,Z1075⟩,⟨Z2237,(R Z7616 u116 116),Z2237,Z2237⟩,Z3786,(R (R Z4862 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4892 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z5608 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u100 100),Z7779,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3862⟩,⟨⟨(R u7 Z317 7),Z5008,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1499 u125 125),Z5745,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2548 121),Z4284⟩,⟨⟨(R Z646 u79 79),(R Z5236 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1824,Z6849,Z1824,Z1824⟩,(R u119 Z2873 119),Z4696⟩,⟨⟨Z940,(R (R Z5442 u91 91) u96 96),Z940,Z940⟩,⟨Z2076,Z7239,Z2076,Z2076⟩,Z3415,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4935,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1224,(R Z5635 u96 96),Z1224,Z1224⟩,⟨(R (R Z2346 u110 110) u125 125),Z7824,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨(R u7 Z342 7),Z5034,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1612 28),Z5816,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2623,(R Z4362 u91 91)⟩,⟨⟨(R u94 Z692 94),(R Z5320 u91 91),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1871,(R Z6876 u116 116),Z1871,Z1871⟩,(R u121 Z2957 121),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),(R Z5468 u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2126 121),Z7425,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3568,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4957 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5663 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2407,(R Z4076 u100 100)⟩,⟨⟨(R u65 Z421 65),(R Z5095 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,Z6722,Z1723,Z1723⟩,Z2674,(R Z4470 u100 100)⟩,⟨⟨(R u65 Z843 65),Z5374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z6980 u116 116),Z1923,Z1923⟩,(R u121 Z3045 121),(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z1028,(R Z5493 u91 91),Z1028,Z1028⟩,⟨Z2207,Z7531,Z2207,Z2207⟩,Z3746,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4982 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1403 28),(R Z5699 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2487,Z4160⟩,⟨⟨(R Z488 u76 76),Z5155,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1764 u100 100),Z6806,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4584⟩,⟨⟨Z894,Z5415,Z894,Z894⟩,⟨(R u71 Z2018 71),Z7109,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z1082,Z5541,Z1082,Z1082⟩,⟨Z2241,Z7653,Z2241,Z2241⟩,Z3803,(R (R Z4868 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4903 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5612 u96 96),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7789 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3880⟩,⟨⟨(R u71 Z322 71),Z5012,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5766,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2560,Z4304⟩,⟨⟨Z652,(R Z5246 u96 96),Z652,Z652⟩,⟨Z1828,(R Z6854 u116 116),Z1828,Z1828⟩,(R u119 Z2877 119),Z4720⟩,⟨⟨(R Z964 u91 91),(R (R Z5451 u91 91) u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2081 u100 100),Z7262,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3446,(R (R (R Z4809 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4941,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1233 u96 96),(R Z5640 u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7844 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u71 Z364 71),Z5041,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1672 1),Z5822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u119 Z2651 119),(R Z4376 u100 100)⟩,⟨⟨(R u7 Z719 7),Z5333,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1898,Z6889,Z1898,Z1898⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),(R Z5472 u91 91),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u46 Z2147 46),Z7457,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3596,(R (R (R Z4830 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z179,(R Z4961 u91 91),Z179,Z179⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5672 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2429,Z4096⟩,⟨⟨(R u65 Z431 65),Z5105,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z6757,Z1743,Z1743⟩,Z2678,(R Z4492 u100 100)⟩,⟨⟨(R u65 Z851 65),Z5378,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z7004,Z1954,Z1954⟩,(R u121 Z3056 121),(R (R (R Z4771 u12 12) u76 76) u96 96)⟩,⟨⟨Z1044,(R Z5502 u91 91),Z1044,Z1044⟩,⟨Z2220,Z7569,Z2220,Z2220⟩,Z3763,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z265,(R Z4986 u96 96),Z265,Z265⟩,⟨(R u28 Z1412 28),Z5710,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R Z2504 u110 110) u128 128),Z4192⟩,⟨⟨(R Z514 u12 12),Z5177,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1802,Z6811,Z1802,Z1802⟩,(R u119 Z2855 119),Z4602⟩,⟨⟨Z904,(R Z5425 u91 91),Z904,Z904⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7142,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3319,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5580,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2245,(R Z7658 u116 116),Z2245,Z2245⟩,Z3826,(R (R Z4874 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4883 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1113 94),(R (R Z5595 u96 96) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2254,(R Z7703 u116 116),Z2254,Z2254⟩,Z3833⟩,⟨⟨Z288,(R Z4992 u100 100),Z288,Z288⟩,⟨(R (R Z1472 u30 30) u61 61),Z5716,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2518 57),(R Z4262 u96 96)⟩,⟨⟨Z609,(R Z5208 u91 91),Z609,Z609⟩,⟨(R Z1816 u100 100),(R Z6816 u116 116),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u119 Z2860 119),Z4644⟩,⟨⟨Z911,(R (R Z5433 u91 91) u96 96),Z911,Z911⟩,⟨Z2047,Z7202,Z2047,Z2047⟩,Z3357,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4914,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z5618 u96 96),Z1182,Z1182⟩,⟨Z2332,Z7799,Z2332,Z2332⟩,Z3885⟩,⟨⟨(R u71 Z332 71),Z5018,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,Z5774,Z1557,Z1557⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4318 u91 91) u96 96)⟩,⟨⟨(R u46 Z665 46),Z5285,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1833,Z6863,Z1833,Z1833⟩,(R u119 Z2914 119),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨Z971,(R Z5458 u91 91),Z971,Z971⟩,⟨(R u121 Z2112 121),Z7294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3500,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z87,Z4948,Z87,Z87⟩,⟨(R u121 Z1268 121),(R Z5650 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 (R u46 Z2365 46) 62),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u71 Z369 71),Z5071,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116),Z4416⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5352 u100 100),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1905,Z6923,Z1905,Z1905⟩,(R u57 Z3022 57),(R (R (R Z4753 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z1017 u92 92),(R Z5481 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2177,Z7479,Z2177,Z2177⟩,Z3642,(R (R (R Z4835 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4966 u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z1349 28),(R Z5680 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2449 u79 79),Z4128⟩,⟨⟨(R Z462 u12 12),(R Z5124 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1757,Z6780,Z1757,Z1757⟩,Z2686,Z4516⟩,⟨⟨Z864,Z5397,Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),Z7037,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1070,(R Z5511 u96 96),Z1070,Z1070⟩,⟨Z2232,Z7602,Z2232,Z2232⟩,Z3782,(R (R Z4859 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4887 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R Z5602 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2271,(R Z7774 u116 116),Z2271,Z2271⟩,Z3858⟩,⟨⟨Z296,Z5005,Z296,Z296⟩,⟨(R u94 Z1481 94),Z5737,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u121 Z2542 121),Z4274⟩,⟨⟨Z632,(R Z5221 u91 91),Z632,Z632⟩,⟨Z1821,Z6830,Z1821,Z1821⟩,(R u119 Z2865 119),Z4680⟩,⟨⟨Z916,(R (R Z5438 u91 91) u96 96),Z916,Z916⟩,⟨Z2070,Z7224,Z2070,Z2070⟩,Z3386,(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1212,(R Z5632 u96 96),Z1212,Z1212⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7810 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z337 7),Z5024,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5794,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R (R Z2611 u118 118) u122 122),(R Z4346 u91 91)⟩,⟨⟨(R u94 Z684 94),Z5310,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1837,(R Z6867 u116 116),Z1837,Z1837⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),(R Z5465 u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2121 121),Z7344,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3527,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4953 u91 91) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5656 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z5086,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z6718,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2670,(R Z4462 u96 96)⟩,⟨⟨(R u1 Z817 1),Z5366,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,Z6950,Z1920,Z1920⟩,(R u57 Z3032 57),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5490 u91 91),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7510 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3666,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4979 u96 96) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1398 28),(R Z5693 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2453 u79 79),(R Z4140 u96 96)⟩,⟨⟨Z485,Z5149,Z485,Z485⟩,⟨(R Z1761 u100 100),Z6795,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2744 u54 54) u61 61),Z4548⟩,⟨⟨Z882,Z5401,Z882,Z882⟩,⟨(R u71 Z2012 71),Z7069,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3211,(R (R (R Z4786 u12 12) u76 76) u96 96)⟩,⟨⟨Z1076,(R Z5517 u96 96),Z1076,Z1076⟩,⟨Z2238,Z7634,Z2238,Z2238⟩,Z3787,(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4896 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1158 71),(R Z5609 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7780 u116 116),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3866⟩,⟨⟨(R u71 Z318 71),Z5009,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5754,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2550 121),Z4288⟩,⟨⟨(R Z649 u79 79),(R Z5237 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1825,Z6850,Z1825,Z1825⟩,(R u119 Z2874 119),Z4704⟩,⟨⟨Z944,(R (R Z5444 u91 91) u100 100),Z944,Z944⟩,⟨(R Z2077 u100 100),(R Z7246 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3422,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4937 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1227,(R Z5636 u96 96),Z1227,Z1227⟩,⟨(R Z2347 u125 125),(R Z7825 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z361 71),Z5035,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1614,Z5817,Z1614,Z1614⟩,(R Z2634 u55 55),(R Z4364 u91 91)⟩,⟨⟨(R Z700 u110 110),(R Z5324 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1879,(R Z6879 u116 116),Z1879,Z1879⟩,(R u121 Z2961 121),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u28 Z985 28),(R Z5469 u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2128 121),Z7440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3589,(R (R (R Z4827 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4958 u91 91),Z141,Z141⟩,⟨(R u94 Z1319 94),(R Z5665 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2413,Z4080⟩,⟨⟨(R u65 Z422 65),(R Z5097 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,Z6751,Z1724,Z1724⟩,Z2675,(R Z4478 u100 100)⟩,⟨⟨(R u65 Z845 65),Z5375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6983,Z1924,Z1924⟩,(R u121 Z3046 121),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5496 u91 91),Z1032,Z1032⟩,⟨Z2210,Z7532,Z2210,Z2210⟩,Z3752,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4983 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1405 28),(R Z5700 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2498,Z4176⟩,⟨⟨(R Z489 u76 76),Z5156,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1773,Z6807,Z1773,Z1773⟩,(R u119 Z2852 119),Z4590⟩,⟨⟨Z899,(R (R Z5419 u91 91) u100 100),Z899,Z899⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7137,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z3254 119),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z1088,Z5544,Z1088,Z1088⟩,⟨Z2242,Z7654,Z2242,Z2242⟩,Z3805,(R (R Z4869 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4906 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R Z5613 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7791,Z2295,Z2295⟩,Z3881⟩,⟨⟨(R u71 Z325 71),Z5013,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5768,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2581 u54 54) u58 58),Z4306⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨Z1829,Z6856,Z1829,Z1829⟩,Z2878,Z4724⟩,⟨⟨Z966,(R (R Z5453 u91 91) u100 100),Z966,Z966⟩,⟨(R Z2082 u100 100),(R Z7263 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3449,(R (R (R Z4810 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4942,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5642 u96 96),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7846 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u71 Z365 71),Z5042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1689 65),Z5837,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u119 Z2652 119),Z4400⟩,⟨⟨(R u7 Z722 7),(R Z5342 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,Z3018,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z997,(R Z5474 u91 91),Z997,Z997⟩,⟨Z2151,Z7458,Z2151,Z2151⟩,Z3613,(R (R (R Z4831 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4962 u91 91),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z1342 28),(R Z5673 u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2430,Z4104⟩,⟨⟨Z436,Z5108,Z436,Z436⟩,⟨Z1744,Z6759,Z1744,Z1744⟩,Z2679,(R Z4504 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5379,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z7005,Z1957,Z1957⟩,(R u121 Z3058 121),(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨Z1046,(R Z5506 u91 91),Z1046,Z1046⟩,⟨Z2221,(R Z7586 u116 116),Z2221,Z2221⟩,Z3775,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4987 u96 96),Z267,Z267⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,(R (R Z2506 u110 110) u128 128),Z4236⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z5181,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1805,Z6812,Z1805,Z1805⟩,(R u119 Z2856 119),Z4616⟩,⟨⟨Z905,(R Z5426 u91 91),Z905,Z905⟩,⟨Z2030,(R Z7143 u116 116),Z2030,Z2030⟩,Z3325,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z1103,Z5586,Z1103,Z1103⟩,⟨Z2247,Z7697,Z2247,Z2247⟩,Z3827,(R (R Z4875 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4884 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z5597 u96 96) u100 100),Z1114,Z1114⟩,⟨Z2256,Z7769,Z2256,Z2256⟩,Z3835⟩,⟨⟨Z291,(R Z4995 u100 100),Z291,Z291⟩,⟨(R u94 Z1476 94),Z5726,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2535 121),(R Z4266 u100 100)⟩,⟨⟨Z620,(R (R Z5209 u91 91) u96 96),Z620,Z620⟩,⟨Z1817,Z6818,Z1817,Z1817⟩,(R u119 Z2862 119),Z4646⟩,⟨⟨Z912,(R (R Z5435 u91 91) u96 96),Z912,Z912⟩,⟨Z2058,Z7206,Z2058,Z2058⟩,Z3373,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z35,Z4919,Z35,Z35⟩,⟨Z1197,(R Z5625 u96 96),Z1197,Z1197⟩,⟨Z2334,Z7800,Z2334,Z2334⟩,Z3886⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5019,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1560,Z5777,Z1560,Z1560⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨Z1834,Z6864,Z1834,Z1834⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R Z5460 u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2115 121),Z7295,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3505,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5652 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 (R u46 Z2367 46) 62),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z5073 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1700 65),Z5860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2667,Z4420⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5353 u100 100),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1909,Z6933,Z1909,Z1909⟩,(R u57 Z3029 57),(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5482 u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7484 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3645,(R (R (R Z4836 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,Z4969,Z194,Z194⟩,⟨Z1358,(R Z5686 u100 100),Z1358,Z1358⟩,(R Z2450 u79 79),(R Z4130 u91 91)⟩,⟨⟨Z473,(R Z5125 u96 96),Z473,Z473⟩,⟨Z1758,Z6789,Z1758,Z1758⟩,Z2719,Z4518⟩,⟨⟨Z875,Z5398,Z875,Z875⟩,⟨(R u7 Z1990 7),Z7055,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z1072,(R Z5514 u96 96),Z1072,Z1072⟩,⟨Z2234,(R Z7603 u116 116),Z2234,Z2234⟩,Z3783,(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4888 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z5604 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2274,Z7777,Z2274,Z2274⟩,Z3859⟩,⟨⟨Z297,Z5006,Z297,Z297⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,(R u121 Z2544 121),Z4278⟩,⟨⟨Z635,(R Z5222 u96 96),Z635,Z635⟩,⟨Z1822,(R Z6837 u116 116),Z1822,Z1822⟩,(R u119 Z2866 119),Z4684⟩,⟨⟨Z926,(R (R Z5440 u91 91) u96 96),Z926,Z926⟩,⟨Z2071,(R Z7225 u116 116),Z2071,Z2071⟩,Z3390,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4931,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1215,(R Z5633 u96 96),Z1215,Z1215⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7813 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),Z5029,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5796,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4352 u91 91)⟩,⟨⟨(R u94 Z686 94),(R (R Z5314 u91 91) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1838,Z6874,Z1838,Z1838⟩,(R u121 Z2955 121),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),(R Z5466 u91 91),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2123 121),Z7362,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3534,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4955 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1288,(R Z5658 u100 100),Z1288,Z1288⟩,Z2402,Z4052⟩,⟨⟨(R u65 Z415 65),(R (R Z5090 u91 91) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,Z2671,(R Z4464 u96 96)⟩,⟨⟨(R u1 Z823 1),Z5371,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,(R Z6957 u116 116),Z1921,Z1921⟩,(R u57 Z3033 57),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z5491 u91 91),Z1023,Z1023⟩,⟨Z2189,Z7513,Z2189,Z2189⟩,Z3670,(R (R (R Z4840 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4980 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1399 28),(R Z5695 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2454,(R Z4142 u100 100)⟩,⟨⟨Z486,Z5150,Z486,Z486⟩,⟨(R Z1762 u100 100),Z6797,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u119 Z2757 119),Z4564⟩,⟨⟨Z885,Z5402,Z885,Z885⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7070,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨Z1077,(R Z5519 u96 96),Z1077,Z1077⟩,⟨Z2239,(R Z7641 u116 116),Z2239,Z2239⟩,Z3789,(R (R Z4866 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4899 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z5610 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7787,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3868⟩,⟨⟨(R u71 Z319 71),Z5010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5761,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2551 121),Z4296⟩,⟨⟨Z650,(R Z5240 u96 96),Z650,Z650⟩,⟨Z1826,Z6851,Z1826,Z1826⟩,(R u119 Z2875 119),Z4712⟩,⟨⟨Z947,(R (R Z5447 u91 91) u100 100),Z947,Z947⟩,⟨(R Z2078 u100 100),Z7258,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3428,(R (R (R Z4807 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1229 u96 96),(R Z5637 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7828 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z362 71),Z5036,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1623 28),Z5819,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2635 u55 55),(R Z4366 u91 91)⟩,⟨⟨(R u7 Z707 7),(R Z5325 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z6881 u116 116),Z1893,Z1893⟩,(R u121 Z2962 121),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z5470 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2136,Z7453,Z2136,Z2136⟩,Z3591,(R (R (R Z4828 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4959 u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u94 Z1320 94),(R Z5667 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2427,Z4084⟩,⟨⟨(R u65 Z424 65),(R Z5099 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1726,Z6755,Z1726,Z1726⟩,Z2676,(R Z4484 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u46 Z1929 46),(R Z6990 u116 116),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u121 Z3047 121),(R (R Z4767 u12 12) u76 76)⟩,⟨⟨Z1038,(R Z5498 u91 91),Z1038,Z1038⟩,⟨Z2216,Z7536,Z2216,Z2216⟩,Z3753,(R (R (R Z4845 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4984 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1407 28),(R Z5705 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2501 u110 110) u128 128),Z4184⟩,⟨⟨(R Z490 u76 76),Z5165,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1787,Z6809,Z1787,Z1787⟩,(R u119 Z2853 119),Z4598⟩,⟨⟨Z901,(R Z5421 u91 91),Z901,Z901⟩,⟨(R u71 Z2021 71),Z7140,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u119 Z3257 119),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5550,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2243,Z7655,Z2243,Z2243⟩,Z3806,(R (R Z4870 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4908 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5614 u96 96),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u46 Z2297 46),(R Z7792 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3882⟩,⟨⟨(R u71 Z326 71),Z5014,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5769,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2582 u54 54) u58 58),Z4308⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨Z1830,Z6858,Z1830,Z1830⟩,(R (R (R Z2899 u54 54) u55 55) u64 64),Z4732⟩,⟨⟨(R Z968 u91 91),(R Z5454 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2083,Z7267,Z2083,Z2083⟩,Z3470,(R (R (R Z4811 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4944,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R Z5644 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 (R u46 Z2360 46) 62),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u71 Z366 71),Z5045,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1692 65),Z5842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2656 119),Z4404⟩,⟨⟨Z758,(R Z5345 u96 96),Z758,Z758⟩,⟨Z1900,Z6901,Z1900,Z1900⟩,(R u57 Z3019 57),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z999,(R Z5476 u91 91),Z999,Z999⟩,⟨Z2164,(R Z7459 u116 116),Z2164,Z2164⟩,Z3617,(R (R (R Z4832 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4963 u91 91),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z1344 28),(R Z5675 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2433,Z4112⟩,⟨⟨Z440,(R (R Z5115 u96 96) u100 100),Z440,Z440⟩,⟨Z1746,Z6766,Z1746,Z1746⟩,Z2680,(R Z4508 u100 100)⟩,⟨⟨(R u65 Z854 65),Z5380,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7006,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z3069 u91 91),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1058,(R Z5508 u91 91),Z1058,Z1058⟩,⟨Z2222,Z7597,Z2222,Z2222⟩,Z3776,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4989 u96 96),Z269,Z269⟩,⟨Z1461,Z5712,Z1461,Z1461⟩,Z2507,Z4244⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5198,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1813 u100 100),Z6813,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u119 Z2857 119),Z4618⟩,⟨⟨Z906,(R Z5429 u91 91),Z906,Z906⟩,⟨Z2036,Z7153,Z2036,Z2036⟩,Z3335,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R u94 Z1107 94),(R (R Z5588 u96 96) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2248,Z7698,Z2248,Z2248⟩,Z3828,(R (R Z4876 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4885 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1119 94),(R Z5598 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2259,Z7771,Z2259,Z2259⟩,Z3837⟩,⟨⟨Z293,Z5002,Z293,Z293⟩,⟨(R u94 Z1478 94),Z5730,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u121 Z2538 121),(R Z4268 u100 100)⟩,⟨⟨Z621,(R Z5212 u91 91),Z621,Z621⟩,⟨Z1819,Z6820,Z1819,Z1819⟩,(R u119 Z2863 119),Z4668⟩,⟨⟨Z913,(R (R Z5436 u91 91) u96 96),Z913,Z913⟩,⟨Z2059,Z7220,Z2059,Z2059⟩,Z3375,(R (R (R (R Z4800 u12 12) u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4922 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,(R Z5626 u96 96),Z1198,Z1198⟩,⟨Z2336,(R Z7801 u116 116),Z2336,Z2336⟩,Z3966⟩,⟨⟨(R u7 Z335 7),Z5020,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,Z5785,Z1566,Z1566⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4330 u91 91)⟩,⟨⟨Z680,Z5301,Z680,Z680⟩,⟨Z1835,Z6865,Z1835,Z1835⟩,(R u57 Z2939 57),(R (R (R Z4738 u12 12) u76 76) u96 96)⟩,⟨⟨Z973,(R Z5463 u91 91),Z973,Z973⟩,⟨(R u121 Z2117 121),Z7298,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5653 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 (R u46 Z2368 46) 62),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z387,(R Z5075 u96 96),Z387,Z387⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,(R Z4430 u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5356 u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1914,Z6934,Z1914,Z1914⟩,(R u57 Z3030 57),(R (R (R Z4755 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5488 u91 91),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7492,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3658,(R (R (R Z4837 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4972,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1395 28),(R Z5691 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2451 u79 79),(R Z4132 u91 91)⟩,⟨⟨Z476,(R Z5128 u100 100),Z476,Z476⟩,⟨(R Z1759 u100 100),Z6793,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4524⟩,⟨⟨Z877,Z5399,Z877,Z877⟩,⟨(R u71 Z2007 71),Z7056,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨Z1074,(R Z5515 u96 96),Z1074,Z1074⟩,⟨Z2236,Z7613,Z2236,Z2236⟩,Z3784,(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4891 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z5607 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z7778,Z2280,Z2280⟩,Z3861⟩,⟨⟨Z298,Z5007,Z298,Z298⟩,⟨Z1487,Z5741,Z1487,Z1487⟩,(R u121 Z2547 121),Z4282⟩,⟨⟨Z644,Z5234,Z644,Z644⟩,⟨Z1823,Z6848,Z1823,Z1823⟩,(R u119 Z2872 119),Z4688⟩,⟨⟨Z938,(R (R Z5441 u91 91) u96 96),Z938,Z938⟩,⟨Z2072,Z7229,Z2072,Z2072⟩,Z3413,(R (R (R Z4804 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4932,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1221,(R Z5634 u96 96),Z1221,Z1221⟩,⟨(R (R Z2345 u110 110) u125 125),Z7823,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z339 7),Z5030,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1611 28),Z5800,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2613,(R Z4356 u91 91)⟩,⟨⟨Z689,(R Z5317 u91 91),Z689,Z689⟩,⟨Z1839,Z6875,Z1839,Z1839⟩,(R u121 Z2956 121),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z980,(R Z5467 u91 91),Z980,Z980⟩,⟨(R u121 Z2125 121),Z7366,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3546,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4956 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z1302 28),(R Z5662 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2404,Z4060⟩,⟨⟨(R u65 Z418 65),(R Z5092 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1715,Z6720,Z1715,Z1715⟩,Z2672,(R Z4466 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5373,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,Z6973,Z1922,Z1922⟩,(R u57 Z3034 57),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z1025,(R Z5492 u91 91),Z1025,Z1025⟩,⟨Z2198,(R Z7520 u116 116),Z2198,Z2198⟩,Z3722,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4981 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z1401 28),(R Z5696 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2485,Z4156⟩,⟨⟨(R Z487 u76 76),Z5152,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1763,(R Z6804 u116 116),Z1763,Z1763⟩,(R u119 Z2761 119),Z4566⟩,⟨⟨Z892,Z5406,Z892,Z892⟩,⟨(R u71 Z2016 71),Z7073,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z5531 u100 100),Z1079,Z1079⟩,⟨Z2240,Z7652,Z2240,Z2240⟩,Z3801,(R (R Z4867 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4901 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5611 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7788,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3875⟩,⟨⟨(R u71 Z321 71),Z5011,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5764,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2556,Z4300⟩,⟨⟨(R Z651 u79 79),(R Z5241 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1827,Z6852,Z1827,Z1827⟩,(R u119 Z2876 119),Z4716⟩,⟨⟨Z950,(R (R Z5449 u91 91) u100 100),Z950,Z950⟩,⟨(R Z2079 u100 100),Z7261,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3443,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4940 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1232 u96 96),(R Z5639 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7830 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5821,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2637,(R Z4372 u96 96)⟩,⟨⟨(R u7 Z716 7),Z5330,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,(R u121 Z2963 121),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),(R Z5471 u91 91),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u46 Z2143 46),Z7456,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3594,(R (R (R Z4829 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4960 u91 91),Z164,Z164⟩,⟨(R u94 Z1331 94),(R Z5671 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2428,Z4092⟩,⟨⟨(R u65 Z430 65),(R Z5100 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,Z6756,Z1729,Z1729⟩,Z2677,(R Z4490 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5377,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z7001,Z1951,Z1951⟩,(R u121 Z3055 121),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z1041,(R Z5500 u91 91),Z1041,Z1041⟩,⟨Z2217,Z7547,Z2217,Z2217⟩,Z3756,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4985 u96 96),Z247,Z247⟩,⟨(R u28 Z1409 28),Z5708,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2503 u110 110) u128 128),Z4188⟩,⟨⟨(R Z492 u76 76),Z5176,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1788,Z6810,Z1788,Z1788⟩,(R u119 Z2854 119),Z4600⟩,⟨⟨Z903,(R Z5424 u91 91),Z903,Z903⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7141,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5576,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2244,Z7657,Z2244,Z2244⟩,Z3823,(R (R Z4872 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5615 u96 96),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u46 Z2304 46),(R Z7794 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3883⟩,⟨⟨(R u71 Z328 71),Z5015,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5770,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R Z2584 u58 58),Z4310⟩,⟨⟨Z657,Z5270,Z657,Z657⟩,⟨Z1831,Z6859,Z1831,Z1831⟩,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R Z969 u91 91),(R Z5456 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2086 57),Z7273,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3491,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4945,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R Z5646 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2362 46) 62),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u71 Z367 71),Z5046,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1694 65),Z5852,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2657 119),Z4408⟩,⟨⟨Z774,(R Z5349 u96 96),Z774,Z774⟩,⟨Z1902,Z6919,Z1902,Z1902⟩,(R u57 Z3020 57),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1002,(R Z5479 u91 91),Z1002,Z1002⟩,⟨Z2166,Z7469,Z2166,Z2166⟩,Z3619,(R (R (R Z4833 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4964 u91 91),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z1346 28),(R Z5678 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2438,Z4116⟩,⟨⟨Z459,(R Z5117 u96 96),Z459,Z459⟩,⟨Z1755,Z6770,Z1755,Z1755⟩,Z2683,(R Z4510 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5381,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7007 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3071,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1060,(R (R Z5509 u96 96) u100 100),Z1060,Z1060⟩,⟨Z2223,Z7598,Z2223,Z2223⟩,Z3778,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨Z271,(R Z4990 u96 96),Z271,Z271⟩,⟨(R (R Z1469 u30 30) u61 61),Z5714,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2509 57),Z4248⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5201,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R Z1814 u100 100),Z6814,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u119 Z2858 119),Z4624⟩,⟨⟨Z908,(R (R (R Z5431 u91 91) u96 96) u100 100),Z908,Z908⟩,⟨Z2041,Z7173,Z2041,Z2041⟩,Z3351,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z1108,(R (R Z5591 u96 96) u100 100),Z1108,Z1108⟩,⟨Z2250,Z7699,Z2250,Z2250⟩,Z3829,(R (R Z4881 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18376 ok18376)
