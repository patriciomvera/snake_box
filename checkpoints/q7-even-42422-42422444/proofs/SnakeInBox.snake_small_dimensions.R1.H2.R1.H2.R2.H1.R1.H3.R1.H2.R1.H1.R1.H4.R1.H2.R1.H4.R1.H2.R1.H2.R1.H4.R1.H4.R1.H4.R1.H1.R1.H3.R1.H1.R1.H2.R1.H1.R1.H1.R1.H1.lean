import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7010501420816051503126) (lf 90117)) (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 7896161328929044070458) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 16443015204) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 774704907143184412) (lf 7969759141945038684196) (lf 1138699)) (node (lf 1053936882281627786) (lf 1035927976698888232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478226456714) (lf 1080976069211586636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 16846274670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 15704342568) (lf 999892582744703018) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 837764095133827116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834291348) (lf 136347898544224) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121032793) (lf 7305739390291907379208) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 131955623329876) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548469) (lf 981883683269722164) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 1130500273425743892) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 792710507210866700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3359067) (lf 855766399552307222) (lf 1335431)) (node (lf 30239321546787) (lf 9150539909450900865052) (lf 30239321546787) (lf 30239321546787)) (node (lf 113812943986883) (lf 8855491099955487916090) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454243913) (lf 1130534359494672422) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479126669) (lf 837769590141796359) (lf 7969885242734605287460) (lf 112710479126669)) (node (lf 130303739125925) (lf 109959619084328) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 1035944470984310868) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107185) (lf 6051198663690790535176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283269) (lf 102266661453876) (lf 8781541992974418231352) (lf 117110136283269)) (node (lf 34638441930791) (lf 9150548925446248644652) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1080992561886003306) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941725) (lf 118756383326216) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615890572) (lf 14630764634) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 9150666023434607001652) (lf 12819292319) (lf 12819292319)) (node (lf 1004422578034032798) (lf 1130496975025029142) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178789) (lf 6051225691885624573972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 108861986488346) (lf 4630683653)) (node (lf 22542605918217) (lf 1026906485403975708) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 1080973869248675912) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1130525564072607792) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 1035947770123173978) (lf 7010591501604692099110) (lf 1187979)) (node (lf 4228259887) (lf 125351037239336) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1026938371241181270) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 720650714149552136) (lf 2007219) (lf 2007219))) (node (node (lf 118209782210711) (lf 12214599734) (lf 7969885260326791331908) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 8855491092258906521644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 1130512367248523272) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 15704506474) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 918834387998048310) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130504671874973722) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 8191093040436098662420) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3449251) (lf 909815092638990368) (lf 1237127)) (node (lf 57727649128457) (lf 1053936877918584872) (lf 57727649128457) (lf 57727649128457)) (node (lf 50032947060803) (lf 954875279644983372) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177963) (lf 16845930564) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288604689) (lf 116558702215196) (lf 118758396592166) (lf 3288604689)) (node (lf 132503030833297) (lf 1117024657037197352) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1080983765792981082) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 117661166649416) (lf 1071965570348154950) (lf 87421711769747)) (node (lf 1414164371814629418) (lf 918833286473154612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 1130504670935449612) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7969714092754625363980) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 8043555121041219354652) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8486529194683838267446) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130512368859136032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3440973) (lf 8191102048734865047574) (lf 286727)) (node (lf 125906229436579) (lf 837755299040804892) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 963872583295090746) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 1130534359360454692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 1053928081825431559) (lf 7010591500505180471332) (lf 614411)) (node (lf 1417261) (lf 981886979388424232) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 963886876946251860) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 5460866824533992112136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 8191327243009885143088) (lf 7748434236364146507923)) (node (lf 1387139475112869908) (lf 8486403088396713525292) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106488855) (lf 9150639028225121796196) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437720) (lf 8781478916191355863048) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279039888305586188) (lf 14362083414) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 1080962874132398132) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1103490770289606676) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 828739304229896204) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3277151) (lf 6051252716781923729434) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8486484144393913319452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 8486421118188385828936) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273269289) (lf 1130511270018580522) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552966797) (lf 1053942377691824182) (lf 11006705700) (lf 112711552966797)) (node (lf 130304007577765) (lf 112158642372648) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 1117009264277127252) (lf 5302214727) (lf 5302214727)) (node (lf 16175186096) (lf 8191020976244990836744) (lf 16175186096) (lf 16175186096))) (node (node (lf 954862087049461892) (lf 125356405981236) (lf 122058139484216) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 9150566939844758159404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523735135) (lf 972852293282758664) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228128799) (lf 16107044960) (lf 4228128799) (lf 4228128799)) (node (lf 12819308721) (lf 7527109351664846848054) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 1130511268676403222) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 7969687075554907602964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 6493992592248802672672) (lf 13221568645)) (node (lf 57727649128487) (lf 8855491083462813499420) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166948361) (lf 8855464086054305038408) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545428901930) (lf 1130512370469748792) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 136348502524000) (lf 828753597881057318) (lf 1302667)) (node (lf 7449468971) (lf 8456503336) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1026940568519573594) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 6789140484234552836104) (lf 2023603) (lf 2023603))) (node (node (lf 963870386419851398) (lf 131953610063926) (lf 122058944790596) (lf 963870386419851398)) (node (lf 31339772813353) (lf 1116987274044571692) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117012018962530504) (lf 1130525561388253192) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 6789077436038792790028) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 774704900767809564) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 963870382258569270) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130514567479771162) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 7969741118750436147220) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 8191327234213792120864) (lf 40134925950981)) (node (lf 1400875) (lf 819754091852234792) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1026932871938179148) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1130525565549002822) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 125354795368476) (lf 972868785957175334) (lf 10805715081)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1080989262411497568) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 8191102041038283653128) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 131954818023496) (lf 122060286967896) (lf 120409073885339)) (node (lf 105015911276699) (lf 9150503893848021368884) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 774704906270769180) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 1035927978309894198) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 1130525562998865952) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211583) (lf 8191327227616722354196) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 8191147084731138834454) (lf 548883)) (node (lf 125906229436549) (lf 8633977032190565351452) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 8634058113476532584506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 1130507971215212582) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 94567328481320) (lf 7305793448880598712356) (lf 1663115)) (node (lf 26941055082509) (lf 102263037575208) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1035944469373648980) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090831) (lf 6124949611188743929864) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182836931262867980292) (lf 119858310889516) (lf 8191210153817619808312) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 918828890439909420) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1117018060370149476) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905573990584) (lf 7969876220142187741192) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 86322065875085) (lf 131955757547606) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 8634103146174271488052) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 16845537300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 882782499758440460) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 87971265249306) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1035913683048071196) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 954873080621727816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1130525563669954602) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 1026922976333217799) (lf 1071946878650482724) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 116556688949288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 8634058128869695373398) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091))) (node (node (lf 47832446984211) (lf 136351522422836) (lf 999900279326097464) (lf 47832446984211)) (node (lf 101717107859607) (lf 1053936877919010860) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1130491476527284232) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884494345342271550) (lf 6051198665889813790732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375596059) (lf 128658162139236) (lf 6375596059) (lf 6375596059)) (node (lf 12685090977) (lf 8633913996089433210934) (lf 12685090977) (lf 12685090977)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 6789122476433113088020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 747685506053357600) (lf 11074183301)) (node (lf 31339370061861) (lf 1080949680932519964) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 8855473093253559795784) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 138001058168888) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 131950456062064) (lf 855775195645329446) (lf 1695903)) (node (lf 1450033) (lf 125352782102568) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1117012562409160794) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8191093033839028895752) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 116560715481146) (lf 999906876395864132) (lf 50029725442067)) (node (lf 1405154423445291048) (lf 8486322028001467220020) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 136354006221000) (lf 1130484879725854732) (lf 136354006221000) (lf 136354006221000)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 1297054836638056464) (lf 981870486713860124) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161600707) (lf 8634058111277509328950) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 1130534358689366042) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506485) (lf 7010591491709087449108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1035926877187244072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1117004865827766348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130525565817438282) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 136349911810076) (lf 7305703380186586021930) (lf 1543675923)) (node (lf 12550840499) (lf 810742499382820908) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 1080990361923141728) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 13690994764) (lf 999917871512141912) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 8486457135990288580660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130534357749841932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 6789149493632830849036) (lf 3260687) (lf 3260687))) (node (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1116992771602710582) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 1130496975964553252) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 6789095455934860443670) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 8781478923887937257494) (lf 1204357)) (node (lf 1026919682161262724) (lf 8633995046589074866204) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 102263037886522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 16845684774) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 837764092583575559) (lf 8191237164420267802660) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1026930672914726952) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 116556689047636) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 76974940848136) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136283283) (lf 128654404042796) (lf 8191237175415384080440) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 954857687458938924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056429) (lf 8191246156226359771144) (lf 2056429) (lf 2056429))) (node (node (lf 6936696433977169445004) (lf 125358956118106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732696719070564040734) (lf 8634112153373526245428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658223678075989245982) (lf 1130488178931875862) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 8191327223218675843084) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 101165404979226) (lf 2483101701)) (node (lf 126456052375686) (lf 85770363469852) (lf 126456052375686) (lf 126456052375686)) (node (lf 1646665) (lf 963880279876485192) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1130507971886301232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 253959) (lf 1053952273296474184) (lf 7969786164642314584102) (lf 253959)) (node (lf 8707709974640019669132) (lf 1035947767908483112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1035945568885276758) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 84671522357256) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238822162438) (lf 112162400469046) (lf 111063425695806) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 1026915281496997932) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1130500272620437512) (lf 53332287332425) (lf 53332287332425)) (node (lf 991345) (lf 7010429357724455305228) (lf 991345) (lf 991345))) (node (node (lf 10805829787) (lf 131956831289446) (lf 10805829787) (lf 10805829787)) (node (lf 104466222612640) (lf 900819989488533558) (lf 104466222612640) (lf 104466222612640)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 6789140490831622602772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3473779) (lf 828750299346173984) (lf 188423)) (node (lf 57728185999397) (lf 900814488306286632) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514207752328) (lf 9150666034429723279432) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234498218) (lf 16845881406) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731789) (lf 94568469331996) (lf 108862791794726) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 126452293746728) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 8855473103149164445786) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 6494001586253917896712) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 128655343566906) (lf 8191327255104513048646) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 900818887963639860) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 1130493675819008012) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 85770363011100) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 1035927976699232310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 1130500274231050272) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 8781478922788425629716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 1138784) (lf 8191102056431446442020) (lf 900799099506311300)) (node (lf 102815948431523) (lf 837769590141796392) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 9150621000632472748108) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 16846094424) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 13422362664) (lf 8781478934883053535274) (lf 10403094675)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1117021358502264928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 7969786148149640167432) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539877081226) (lf 14227865684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548475) (lf 963869284760207412) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 1130493676355878932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 918836585008037946) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798918) (lf 1130507971080994852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 87970996813846) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7969732112650693017622) (lf 155653)) (node (lf 88253503491431971867082756) (lf 819740902544556060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 954865382027067450) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 16845668388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 837755301926486044) (lf 7305703376888051138596) (lf 106507)) (node (lf 1053944578930204810) (lf 1053942375476805672) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058123378647646346) (lf 1117004866230616140) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897103) (lf 138003608305758) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161207443) (lf 16107044904) (lf 828759095439196208) (lf 14161207443)) (node (lf 1482805) (lf 8412553061706957799468) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 101164197019656) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 136353669906516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548461) (lf 1026919677798645812) (lf 1548461) (lf 1548461)) (node (lf 14832803997) (lf 1103486372243030036) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7010591487311040937996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3440987) (lf 108861718052886) (lf 1597575)) (node (lf 30239724216359) (lf 954848891365916700) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520195) (lf 1053944575842664506) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243881) (lf 1130500274902138922) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552868493) (lf 837769595577647158) (lf 8191264186018032074788) (lf 112711552868493)) (node (lf 103915460059277) (lf 954875276826345512) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 8855491114249139077204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175186156) (lf 6124985639985762959368) (lf 16175186156) (lf 16175186156))) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 111063023042616) (lf 810733704834072708)) (node (lf 34638441930775) (lf 963864886713696300) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1117021358905032810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941693) (lf 122054918258696) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 15301640288) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 1080962875072053300) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610177982622) (lf 1130500273559961622) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162407) (lf 6125012668180596998164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 10335617050) (lf 9463472261)) (node (lf 57727112241189) (lf 8634112140179386712092) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 1117002666804510792) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 138000521297968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 119855828156506) (lf 101166210285606) (lf 1187975)) (node (lf 7449485359) (lf 126450683084840) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1035945570495938646) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 6125057697579801018376) (lf 2056439) (lf 2056439))) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 891820485338775620) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 9150638997438796218412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 1130514566271811592) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 666609717644263436) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 954863183003811894) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1130507970409906202) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 738671709728833556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3539321) (lf 118757993938976) (lf 1368199)) (node (lf 57728185999369) (lf 1080958476085461032) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829040083011) (lf 963882476886474828) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726117) (lf 1130525565414785092) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 117658213859356) (lf 122056931524646) (lf 9731940489)) (node (lf 16174686353) (lf 6715425585324827770924) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522516036) (lf 1117012562812010586) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 13422559304) (lf 122059347443786) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 8412634130898297126964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 1130507969470382092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 774704904257503260) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1026920779055136822) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1130514567882424352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 118757188632596) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 747680008495218710) (lf 548871)) (node (lf 99517413499013) (lf 8633913981795782049820) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 981886979791339578) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 1130496976098770982) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155211) (lf 1053928084040663068) (lf 8191183121224739258404) (lf 1155211)) (node (lf 26941055131685) (lf 1035930175722176552) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098199620) (lf 981901273442500692) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324271) (lf 5682227753418909384712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 100067101294636) (lf 972874283515314224) (lf 1220629)) (node (lf 11363446580124630417428) (lf 8633977040986658373676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232641372183) (lf 1053967665586847844) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 104462731952136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397525) (lf 125358687682646) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 1116991671688233012) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 1130512368053829652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 8781478918390379118604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3318163) (lf 6125039693076896153626) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8634058096983858167836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 8633995070778330677320) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1130512369530224682) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 900822189384204346) (lf 8191327236412815376420) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 963886874261880872) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 981902372954128470) (lf 6375989323) (lf 6375989323)) (node (lf 16175169712) (lf 666607518621007880) (lf 16175169712) (lf 16175169712))) (node (node (lf 7822230220957683957892) (lf 126455917625396) (lf 12348883000) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 981879285223211052) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1103464381204840456) (lf 1777753) (lf 1777753)) (node (lf 8523735103) (lf 999873891047030792) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375612447) (lf 16643981408) (lf 6375612447) (lf 6375612447)) (node (lf 12819308705) (lf 8043618185729653817398) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 1130512368188047382) (lf 6510338137) (lf 6510338137)) (node (lf 3408169) (lf 693635713455046676) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 7969732118148251156512) (lf 10000375941)) (node (lf 31338833174537) (lf 9150638988642703196188) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9150611991234194735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630361895557480490) (lf 1130514569493037112) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 136348770959456) (lf 8781478932684030279718) (lf 1695883)) (node (lf 4228243495) (lf 1035953265466703912) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1035947767908532314) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551422750854) (lf 136351656640566) (lf 13154189380) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 7527091336166825705524) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374647496) (lf 137997836943368) (lf 119311374647496) (lf 119311374647496)) (node (lf 3252619) (lf 82472767504396) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 810733698323644444) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 963870384271835190) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 16845586458) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 8191102047635353419796) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 6494001601647080685604) (lf 40134926016521)) (node (lf 58827026571307) (lf 900818886352863272) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 1035940071327137868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 138001997692998) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 126454307012636) (lf 999890383721447462) (lf 11879456905)) (node (lf 3959857203) (lf 810742497369554988) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1117018059967332448) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 747672311913824264) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 136352864600136) (lf 14496366680) (lf 120407194820755)) (node (lf 105015911211163) (lf 918833288486420532) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 16442818572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8191093036038052151308) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 6715425576528734748700) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 8855491097756464660534) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 137999447556128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 972858890352525332) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 7969822184643240591382) (lf 548899)) (node (lf 810742502000967812) (lf 900805695837372444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1130511269750145062) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 102258474024967) (lf 7453367401470543560740) (lf 1155085)) (node (lf 1351106279510458404) (lf 918844280247222312) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 1053958868151566420) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 6272523563778688778248) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046450943836164) (lf 11543511084) (lf 855785091249979448) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 7896161321232462676012) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 8855491124144743727206) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 8191237149027105013768) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230805) (lf 136353804124246) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823216705583) (lf 8855464075059188760628) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1103503964429336596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473693) (lf 8781532961585907662860) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3424613) (lf 7969714100451206758426) (lf 1089541)) (node (lf 100066766635142) (lf 1053928081825988636) (lf 100066766635142) (lf 100066766635142)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 138000118644778) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046286980775231620) (lf 1053944576715079738) (lf 765703203097755686) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 117654187327528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 8855419057754612645974) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 82472499068936) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 12080627764) (lf 8781650079365475319864) (lf 47832447049751)) (node (lf 135802102669479) (lf 1116987273641721900) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 1130493675550572552) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040505) (lf 6124985642184786214924) (lf 1040505) (lf 1040505))) (node (node (lf 4228112407) (lf 131956697071716) (lf 4228112407) (lf 4228112407)) (node (lf 12685025441) (lf 8855274924974350483510) (lf 12685025441) (lf 12685025441)) (node (lf 6913040483) (lf 137998776467478) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 87970862596116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 93469226123296) (lf 13221666949)) (node (lf 26940786647049) (lf 1116978477951549468) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 9150620998433449492552) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 1130511271360757822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927828394321723526) (lf 131950724497520) (lf 7305793449980110340134) (lf 927828394321723526)) (node (lf 62125695672361) (lf 1053968763756265512) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 119855223930970) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 738665112659066888) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 119859250413626) (lf 118760544075846) (lf 50031738724379)) (node (lf 12416639157) (lf 819754096684089396) (lf 12416639157) (lf 12416639157)) (node (lf 136354006204616) (lf 1130485979237498892) (lf 136354006204616) (lf 136354006204616)) (node (lf 3416479) (lf 6789095450437302304780) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884652048) (lf 85768349745180) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 8855419040162426601526) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1130493677161185312) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7231952420594004721684) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205152083120300038) (lf 13422911560) (lf 7305658340891777351716) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 1080962874132037672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 112158642536524) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 138002266128458) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 10470015004) (lf 7969786166841337839658) (lf 1812111379)) (node (lf 12148170915) (lf 7896026213243641315372) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 1117019159478976608) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 765686710423339016) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043492070650799079562) (lf 136353133035596) (lf 1071975465952804952) (lf 8043492070650799079562)) (node (lf 9224227824150619963546) (lf 954862085505450036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1130485979774369812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 747674510937079820) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 7896107285733515526202) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 104463671476246) (lf 1335429)) (node (lf 8412526040113556504708) (lf 918820094346887196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8634112156672061128762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1130522264866586662) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 900814492802809900) (lf 882795693897973796) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1035937872303685672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 1026937271729553492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877774) (lf 630578721601978376) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516339626117) (lf 136350985551916) (lf 108863999754296) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 963864884700430380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1080990362862747750) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056413) (lf 891787499989942280) (lf 2056413) (lf 2056413))) (node (node (lf 8117414157133615939732) (lf 126458467762266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96114251522628260181950494) (lf 9150620987438333214772) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099727) (lf 1130491477466808342) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 972854492306014220) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 8191183115727181119514) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 981894676372734024) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 1130512369932877872) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 385055) (lf 116557293273172) (lf 8191147093527231856678) (lf 385055)) (node (lf 8707709976289488437388) (lf 1053962166686400552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 1080981565830070358) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 6051252706886319079432) (lf 2056437) (lf 2056437))) (node (node (lf 10256777044239291965446) (lf 116560447045686) (lf 118760007204926) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 8634112148975479734316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1130504670667014152) (lf 66526963769429) (lf 66526963769429)) (node (lf 991329) (lf 7305577262904345001996) (lf 991329) (lf 991329))) (node (node (lf 10805829783) (lf 15436071014) (lf 10805829783) (lf 10805829783)) (node (lf 104466222547104) (lf 918834385984782390) (lf 104466222547104) (lf 104466222547104)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7305649324896429572116) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3506547) (lf 104464342564896) (lf 319495)) (node (lf 57727112224777) (lf 981879282806915112) (lf 57727112224777) (lf 57727112224777)) (node (lf 118760746303624) (lf 1080973870188331080) (lf 118760746303624) (lf 118760746303624)) (node (lf 9224444023324234301610) (lf 1130525565012131902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 100066027552796) (lf 7969885243834116915238) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 1080992560946429992) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 1035947769519194202) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 6789149491433807593480) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 136351925076026) (lf 972886378143219782) (lf 85232590831888008332066826)) (node (lf 136351858475188) (lf 8633977045384704884788) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224275482) (lf 1130494775330652172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 88521290514576) (lf 6641602571436743295004) (lf 88521290514576) (lf 88521290514576)) (node (lf 1613893) (lf 1053942375477149750) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1130504672277626912) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178809) (lf 8191210134026410508308) (lf 3178809) (lf 3178809)))) (node (node (node (lf 109960357789828) (lf 1032199) (lf 747687705076613156) (lf 109960357789828)) (node (lf 129205167038635) (lf 981884780365135912) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 1035940072937799756) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 16846143582) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 14362001448) (lf 8781532978078582079530) (lf 12013707411)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 128651317035104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 8191147077034557440008) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 981883681256456244) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1103473178103300116) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7305703363693911605260) (lf 3162391) (lf 3162391))) (node (node (lf 29140078370853) (lf 819740900531290140) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 8486421110491804434490) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798886) (lf 1130511269615927332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 6125057705276382412822) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 6494001593950499291158) (lf 286725)) (node (lf 99517413499043) (lf 7527109337371195686940) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 8043744288718243676218) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1130525563267301412) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 900805696709787676) (lf 7969786163542802956324) (lf 221195)) (node (lf 8633913990596238000266) (lf 100064014286888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 963886874932985940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 1130534363252768862) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 16643981352) (lf 8191246178216592326704) (lf 12013756563)) (node (lf 31339638464533) (lf 8633913990591875072044) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 8191183105831576469512) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1279039888305635348) (lf 14228111444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548445) (lf 1035926877187604532) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 1130507970007253012) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 101164465455116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3473755) (lf 10067181590) (lf 1204363)) (node (lf 56628540153895) (lf 963856088607408156) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 1080966173606936634) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 1130504672948715562) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093893) (lf 918834388870463542) (lf 118758262374436) (lf 112710479093893)) (node (lf 103915728511141) (lf 1026932871938015272) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 1053958869493825620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 81372987424776) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954848892909928580) (lf 117659824472116) (lf 8191264197013148352568) (lf 954848892909928580)) (node (lf 31339772698647) (lf 981879283209945132) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1117024657439916144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1810621) (lf 9127657480) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 15435874400) (lf 2214846491) (lf 2214846491)) (node (lf 12819341489) (lf 1116991672091082804) (lf 12819341489) (lf 12819341489)) (node (lf 122610177917086) (lf 1130504671606538262) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227943) (lf 6789095454835348815892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 8191327230915257237530) (lf 10000343173)) (node (lf 31339370061863) (lf 8855473069064303984668) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 109959619280968) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 1130534360165761072) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 119856096591962) (lf 7969822193439333613606) (lf 1302673)) (node (lf 3154468903) (lf 128649974775848) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1080981566769725526) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 6272631650169745866760) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 126456051843126) (lf 111063828348996) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 1053936879261270060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 16845438984) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 16107159664) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 954863185017077814) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130511268944838682) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7305658332095684329492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3187075) (lf 10738270240) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 1116987273641295912) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829979623499) (lf 963882478899740748) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 1130514570432561222) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715085) (lf 119857237147676) (lf 11140923430) (lf 10805715085)) (node (lf 131953275011216) (lf 6862999537914772619308) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522515988) (lf 1035953265466703968) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 91268592222216) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194837147) (lf 126457259802696) (lf 13556842570) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 8486421107193269551156) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 1130511268005314572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 8634112154473037873206) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 16442982432) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 9932963860) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 7305703369191469744150) (lf 286731)) (node (lf 125906229502117) (lf 900805693824106524) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1130500274633703462) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 94560953106439) (lf 828752498369429540) (lf 1269899)) (node (lf 26941055131661) (lf 1053944574500093992) (lf 26941055131661) (lf 26941055131661)) (node (lf 182524098199564) (lf 981901275455766612) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826438291535) (lf 5903588682303826657288) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122323) (lf 102266124582956) (lf 104465953177656) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 900814491930394668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 9150666049822886068324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 855758702970912776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397517) (lf 126458199326806) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 98964503003188) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 855760901994168332) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3514795) (lf 6789122479731647971354) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 981870489130188828) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 918844283602698312) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 1130514568553513002) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7526974222789667537028) (lf 918836587893719098) (lf 972867686445547556) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 116554675683368) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6051207670890045292552) (lf 974931) (lf 974931))) (node (node (lf 954862087519248516) (lf 128654940913716) (lf 130854232637496) (lf 954862087519248516)) (node (lf 105015777091751) (lf 1026915279752134700) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1130485978969063432) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523604031) (lf 8781650052977196253192) (lf 8523604031) (lf 8523604031))) (node (node (lf 2080595991) (lf 1032288) (lf 2080595991) (lf 2080595991)) (node (lf 12819243169) (lf 837769592691966006) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 6051252713483388846100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 738678306798600224) (lf 11074117765)) (node (lf 57728185999399) (lf 1053928083168247836) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 1026930674659786824) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164155175485482) (lf 16845832248) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 9060728928) (lf 7969849215037097885734) (lf 1302663)) (node (lf 7449468967) (lf 1080989262411497512) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1053962166686449754) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 12214845494) (lf 8191327254005001420868) (lf 1269787)) (node (lf 66524279136297) (lf 819754094670823476) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221012) (lf 1130534357481406472) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260675) (lf 6051225687487578062860) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 918820090991149084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 981884780768084022) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 1130525562596212762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 747678908983590932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 6789149506826970382372) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 98962489376808) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1053954470105055308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130534361642156102) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 128653330300956) (lf 8781650069469870669862) (lf 11879587985)) (node (lf 3959873587) (lf 8412526040109193527340) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 125352782102624) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 8781397851398063046664) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 13422805064) (lf 130856380121176) (lf 120409073901723)) (node (lf 102816351084699) (lf 954862083492184116) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 16845471756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 738667311682322444) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 8043591149838238384156) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1053942376819408950) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 1130534359092019232) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277119) (lf 999880488116797460) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 8191183113528157863958) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 918820092333621276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 981886981804605498) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 24740152582149) (lf 119856096297000) (lf 107763145932836) (lf 24740152582149)) (node (lf 1351104630041640972) (lf 954873077803057192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849485) (lf 1080980466318442580) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436268774) (lf 6493884492663606050824) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 99516339626131) (lf 125355869110316) (lf 8781505964177399201848) (lf 99516339626131)) (node (lf 101716973625493) (lf 954857685445673004) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 9150639029324633423974) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056411) (lf 108860778528776) (lf 2056411) (lf 2056411))) (node (node (lf 88521223348365) (lf 14362329174) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 9150611980239078457396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451407) (lf 1130525562193559572) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 108861046964236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3457381) (lf 7969732114849716273178) (lf 872488965)) (node (lf 126455045701766) (lf 1080949679992864796) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486466157489772093574) (lf 963880277863219272) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139051561) (lf 1130534359763107882) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 253969) (lf 918844284475113544) (lf 6789194543922755797030) (lf 253969)) (node (lf 8707655931444491223180) (lf 1117010363385823272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 981902374967394390) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 675614717875765256) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 102266795671606) (lf 1071957873766760504) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 94566456492076) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1130494775062216712) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040497) (lf 6493920523659648335884) (lf 1040497) (lf 1040497))) (node (node (lf 6375596055) (lf 15301853284) (lf 6375596055) (lf 6375596055)) (node (lf 12416589985) (lf 837769594705231926) (lf 12416589985) (lf 12416589985)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7969714097152671875092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 96767761055776) (lf 13221798021)) (node (lf 57727649128485) (lf 810742494416699432) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 1035937873914544200) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207851638955) (lf 1130512370872401982) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 136348502573176) (lf 107763280150566) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1080990361923141672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1026940570264436826) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8781388844198808289288) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 12483035194) (lf 122059079008326) (lf 50031738740763)) (node (lf 136901614297269) (lf 837768493180338228) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 84671790792716) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471455674384) (lf 1026906483658653724) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161633475) (lf 981884782781349942) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 1130494776672829472) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 7305739396888977145876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 14227767303) (lf 91270471270436) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 1116991671687872552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855504637150434525356) (lf 1130534361910591562) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812127763) (lf 11543085096) (lf 8191183124523274141738) (lf 1812127763)) (node (lf 12148170899) (lf 8043600165833586163756) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 126452293746784) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 6789194527430081380360) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539944263818) (lf 13691240524) (lf 1071978764487688286) (lf 8043618172539944263818)) (node (lf 9224218816401005428890) (lf 8043744285419708792884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1130488178797658132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 7305676342096147333132) (lf 3326223) (lf 3326223))) (node (node (lf 15235113123) (lf 9150395794262824747036) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 8412616119798322495546) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1103483074781839396) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 84672461881366) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 7969849206241004863510) (lf 1597573)) (node (lf 1026919682631049348) (lf 954848889352650780) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768226848774) (lf 8855473085556978401338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1130525563401519142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 8781532974780047196196) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1080973869248479272) (lf 130304007577771) (lf 130304007577771)) (node (lf 990904631520952460) (lf 8634112170965712289876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 5682263782215928414216) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 11543756844) (lf 8191246182614638837816) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 8412679162496524402732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1117019159881777254) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056381) (lf 111059801817096) (lf 2056381) (lf 2056381))) (node (node (lf 8117414157133615939724) (lf 128657491050586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 1035926878798266420) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099679) (lf 1130493676490096662) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 6051207677487115059220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 828747000811290650) (lf 1409392645)) (node (lf 26940786663461) (lf 8634103132980131954716) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 981894678385999944) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130514568956166192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647215) (lf 981902375571374166) (lf 792724800862027814) (lf 647215)) (node (lf 3288719403) (lf 1117012562409111592) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1117010363385905238) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 6125039683181291503624) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 117659958689846) (lf 12751536190) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 925793) (lf 81373255860236) (lf 925793) (lf 925793))) (node (node (lf 12819112095) (lf 131957099724906) (lf 12819112095) (lf 12819112095)) (node (lf 104465954111648) (lf 8486421108292781178934) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772459235) (lf 1130496975293464602) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3539315) (lf 108862389141536) (lf 581639)) (node (lf 31339370061833) (lf 94564442800168) (lf 31339370061833) (lf 31339370061833)) (node (lf 118760746287240) (lf 1117002667207360584) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224435015574619766954) (lf 138001460822078) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731785) (lf 102265050841116) (lf 8191246172719034187814) (lf 2214731785)) (node (lf 11879686289) (lf 1117021358502264872) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 8855491117547673960538) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7010510420318724866056) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 12483280954) (lf 999907975907491910) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 900818889976905780) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 1130496974353940492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 6789122472035066576908) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 1116992771199860790) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727093284) (lf 1130507970812559392) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277113) (lf 108861583835156) (lf 3277113) (lf 3277113)))) (node (node (node (lf 109960827576454) (lf 1106046) (lf 8781397866791225835556) (lf 109960827576454)) (node (lf 129205167022243) (lf 100062001020968) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 9150639015030982262860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 2007144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 786472) (lf 108863060230186) (lf 14161191059)) (node (lf 12550824099) (lf 819749698637578284) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 1117024657037197408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117028512710705334) (lf 792708308187611144) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 8486484157588052852788) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1130494775867523092) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 96766418878476) (lf 3211543) (lf 3211543))) (node (node (lf 55528357437477) (lf 8486322014807327686684) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 8633995063081749282874) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1130512369127571492) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 6493992586751244533782) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 7969741119849947774998) (lf 548869)) (node (lf 125905692565667) (lf 8043618171436002656284) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 8634040099078023069754) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 137999715991588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 981870490002604060) (lf 792723701350400036) (lf 352267)) (node (lf 1053944578863022218) (lf 900822184887795752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 8855401042256591503444) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 138004682096744) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 1032232) (lf 118759067680816) (lf 14161240211)) (node (lf 1387139475112869924) (lf 900814489917128748) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 1035953267077333092) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 828737105206640648) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279038238836817932) (lf 119861129461846) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 1053941275965521972) (lf 12685058221) (lf 12685058221)) (node (lf 995415378645057692) (lf 1130511268542185492) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3162395) (lf 8191183108030599725068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3490139) (lf 972859989864153110) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 963856090620674076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 918844281589432392) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 1130507971483648042) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552835717) (lf 981884783653765174) (lf 122056797306916) (lf 112711552835717)) (node (lf 97318390243469) (lf 1117004865827602472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1080980467258097748) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 7969660047360073564168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954862087519248530) (lf 12080382004) (lf 909828286778523704) (lf 954862087519248530)) (node (lf 34638307581975) (lf 8634058105779951190060) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1130480481410842632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1126034063100707004) (lf 8191327221019652587528) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214846487) (lf 15704342624) (lf 2214846487) (lf 2214846487)) (node (lf 12819341473) (lf 7379535399074901999670) (lf 12819341473) (lf 12819341473)) (node (lf 122609909481630) (lf 1130507970141470742) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260711) (lf 84672327663636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 6125057710773940551712) (lf 11074084997)) (node (lf 26940786663433) (lf 1035913684658733084) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745221) (lf 8486529204579442917448) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545429098538) (lf 1130507972423172152) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 125353386082400) (lf 8191183122324250886182) (lf 1695889)) (node (lf 4228243499) (lf 136347495694376) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1117010363788755030) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 128655075131446) (lf 118760409858116) (lf 963870385950048390)) (node (lf 1515577) (lf 1080958477025542188) (lf 1515577) (lf 1515577)) (node (lf 136903762026697) (lf 1130522262853320712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3219847) (lf 6124994649384040972300) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 16644030584) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8043744286519220420662) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130512368456482842) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 91269397528596) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3219847) (lf 130852622024736) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 94566456066088) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 58829979639883) (lf 981896875395989580) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 16845946950) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 10469769244) (lf 8191327237512327004198) (lf 11879456909)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1053967664244621408) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 7969741112153366380552) (lf 8523800663) (lf 8523800663))) (node (node (lf 102814874558611) (lf 128656283091016) (lf 999910174930747466) (lf 102814874558611)) (node (lf 105015911276715) (lf 8633995059783214399540) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1130512367516958732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 90169349013516) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8855473083357955145782) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 16845635616) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 130851816718356) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 96767089967126) (lf 286739)) (node (lf 125905692565637) (lf 8486403079600620503068) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8486484160886587736122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1130504672680280102) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1400971) (lf 94560953106443) (lf 7969849213937586257956) (lf 1400971)) (node (lf 24741897609229) (lf 1116994970222805032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1026937269984690260) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 6051162634893771505672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801187861) (lf 116559775957036) (lf 7969849224932702535736) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 918828888426643500) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110882003) (lf 1080989263351119972) (lf 122610110882003) (lf 122610110882003)) (node (lf 1121531563521802424) (lf 107761266884616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682651) (lf 128657222615126) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 8486529193584326639668) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 16442884116) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 8191237151226128269324) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3375461) (lf 7010483408616565243930) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1026906483659112476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 954873078608461896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 16845717546) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7527046280383705464964) (lf 981886982677020730) (lf 999889284209819684) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1026937269984591912) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 8486484176279750525014) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 131953475846196) (lf 972878681561825336) (lf 1237015)) (node (lf 105015777091735) (lf 1035922479141093420) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1130488177992351752) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826438225983) (lf 1071931485487693832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (node (lf 12685090993) (lf 8486340043499488362550) (lf 12685090993) (lf 12685090993)) (node (lf 6510338081) (lf 16845553686) (lf 6510338081) (lf 6510338081)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 6494001599448057430048) (lf 13221601413)) (node (lf 57727112241161) (lf 9150666010240467468316) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 8634112164368642523208) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411962059) (lf 1130525564609478712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 9329164384) (lf 8191210143922015158310) (lf 1695879)) (node (lf 7449600047) (lf 1117018059967332392) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1080983764853325914) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 7969732104954111623176) (lf 2056371) (lf 2056371))) (node (node (lf 32437539397651) (lf 112162668904506) (lf 972885278631592004) (lf 32437539397651)) (node (lf 66524279119913) (lf 8412535051706494795828) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018962530504) (lf 1103463281961631756) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 954848888546983964) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8486484158687564480566) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 137999044902938) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7969786154746709934100) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 3178881) (lf 7010510435711887654948) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 1026919677798285352) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1080976068271931468) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 16845979722) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 131951865233436) (lf 1071947978162110502) (lf 1204243)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 121510330785989) (lf 1053968763756265568) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 6494019600652427411464) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 117661435084876) (lf 14899019870) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 8412670159695316156468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1130525561656688652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 6494001588452941152268) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 810733701276532764) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1080963974583681078) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 5903651740395191353366) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 828744801788035094) (lf 1138821)) (node (lf 1026915284114751620) (lf 8486421093999130017820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1080966172667281466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1130514568285077542) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 126450682626059) (lf 7969876235535350530084) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 109957605818408) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793800333) (lf 1117009263874277460) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268750) (lf 7010393326728413020168) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 117108525670547) (lf 126455380754476) (lf 107764488110136) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 8412670155297269645356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1053968765098475622) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056379) (lf 7969885227341442498568) (lf 2056379) (lf 2056379))) (node (node (lf 121506840682645) (lf 14630518874) (lf 121506840682645) (lf 121506840682645)) (node (lf 11732696719070832476190) (lf 1026919679543509044) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424664121374) (lf 1130534358286712852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 9396092940) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 747682207518474266) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1116978477548699676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 9150548940839411433544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1130504673351368752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385035) (lf 981894679258415176) (lf 7305703377987562766374) (lf 385035)) (node (lf 8707709976289488486540) (lf 117656200593448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1026938369496318038) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 5903651732698609958920) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777031044682629126) (lf 109963377180726) (lf 108864402407486) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1130496974085505032) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040481) (lf 6789068428839538032652) (lf 1040481) (lf 1040481))) (node (node (lf 6375858207) (lf 128658296356966) (lf 6375858207) (lf 6375858207)) (node (lf 104466222612656) (lf 900819987475267638) (lf 104466222612656) (lf 104466222612656)) (node (lf 6778806339) (lf 1130491477735243802) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3424627) (lf 792721502327144480) (lf 73735)) (node (lf 31338833158153) (lf 837764092583575592) (lf 31338833158153) (lf 31338833158153)) (node (lf 118760746303684) (lf 1053952272424058952) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224444023324234498250) (lf 1130514569895690302) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 136348771008632) (lf 7969876236634862157862) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 1117019159478976552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 6272640657369000624136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707987) (lf 126456320278586) (lf 13288407110) (lf 50031738707987)) (node (lf 16711622839) (lf 7822320306140008218676) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1130491476795719692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7969687071156861091852) (lf 3178761) (lf 3178761))) (node (node (lf 10805829789) (lf 1116978477548240924) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 1026920777310273590) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 1130496975696117792) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 8191183112428646236180) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 1106016) (lf 7969741127546529169444) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 98964502642728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 1026932873683042380) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 16443441240) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 12080021544) (lf 828755796904312874) (lf 10134659219)) (node (lf 12550856883) (lf 819749696624312364) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1080992560946430048) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 7305703361494888349704) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 117661971955796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 963869282746941492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1130491477332590612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 810733703289798684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 8486403096093294919738) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1130504672546062372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 7010483406417541988374) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 8191210135125922136086) (lf 1204359)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1035930177333149754) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 137999850209318) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098442) (lf 1053936880133685292) (lf 108862657576996) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 1117002666804314152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 8855473099850629562452) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 5903624711100845686792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136348821) (lf 100067638165556) (lf 891813888269008952) (lf 117110136348821)) (node (lf 1499191) (lf 8634040091381441675308) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9150666053121420951658) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 909801898499457032) (lf 2007277) (lf 2007277))) (node (node (lf 8117414155484147122316) (lf 131956025983066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 1053941277307781172) (lf 12819325087) (lf 12819325087)) (node (lf 122610177982670) (lf 1130494776001740822) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 82473304375316) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 107762474844186) (lf 2483134469)) (node (lf 31338833174565) (lf 8855464061865049227292) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1026930672914923592) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 16845766704) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81605370723245044590002182) (lf 1035945568885194763) (lf 8781442903887011250214) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 119855223881768) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 117656200675414) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 87970057289736) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 119858981978166) (lf 108864805060676) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1035922480751755308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1130511267736879112) (lf 66526963769417) (lf 66526963769417)) (node (lf 1729451534196801632) (lf 7969660049559096819724) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 14966595743) (lf 136355146301546) (lf 14966595743) (lf 14966595743)) (node (lf 103366442483872) (lf 9150503894947532996662) (lf 103366442483872) (lf 103366442483872)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7969732111551181389844) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3252619) (lf 111061412429856) (lf 1122439)) (node (lf 57728186064937) (lf 1035922479140667432) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 954875277631717452) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1130534361105285182) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288473609) (lf 109961632350236) (lf 909818391173873702) (lf 3288473609)) (node (lf 16174686381) (lf 128651317035048) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1053962168028708954) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 7231871349203642138632) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 116561655005256) (lf 8781650087062056714310) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 7822338320538517733428) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 87970325725196) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 7527046286976412385308) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 100064014630966) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307497681093) (lf 1130511269347491872) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359035) (lf 111060607123476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576452) (lf 1138814) (lf 7305676355290286866468) (lf 109960827576452)) (node (lf 837764100167843978) (lf 1026920777309929512) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 1053954471447314508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929839) (lf 2056296) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 15301640232) (lf 972870984980430890) (lf 10403111059)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 131949851967584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 7010591485112017682440) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 128657088397396) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 8634058110177997701172) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1130496974890811412) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927))) (node (node (lf 55528894308389) (lf 8633895967397272535068) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 918836587021303866) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1130514568150859812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 6789140491931134230550) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6546bf8305125a24bc33d893288e7129c38e87190566022c36786cd1be636746dc8df100b203d494d80af0156121c0ca8109235a0f0423981351bfe1df43218747100611b294dc0590066010c9278d32a51321943bd52878e2e0e8c196928900864a1a94ccdc104a236fa94bc04325254a5632185571575496602c9258a527018c03a529180b200e406e922580da02fc9128756a4cb002c93252838a1604f2932c1bd0e3a0efc545c0630ea70cb4119400b8e3a1c64045927f05663a0438a8713003600ac01792550ea64a2406280d10346072c0de80af01561214243817b0016071c545400b805649540ee801b0e3a1c6493f82b300c6021c164928300b2002c9478dbf1c8238f407a84b30aae190c237926502b51e36427878ca51f094c145928b251b01d46a1528b8592021c38a8713095a190c59382730f621d1c3b680bf01c236dc2ab8de8801737cc6dc8dd31c0a37fc07a80e100154a26031871707460cb45468075250f4a146f98df704ba34ca942d2851a72095c71b528584a6094469d52838e3a1c6493f82b30e2e4a041d1832d067236946d182511b394a060159255005e1c5438980d10396071c2428da31b3a36646d68db10516190c2ab8b2695174a046d0475380361c7438c808b24fe0acc74086cf0d761d4c1968231062e1f84545889d1be2389454680ab077e06546bf830511ed2a3638e80e5077d2a2e38c871315a62b7c34086a715b52a0e6fd8d33087e37f244ec71704da2a443428a8a8fc31c4c5308a670d0a297a3a9c02b24aa00bc00d871d0e32022c93f82b3043e1c5c38a8713071a484c1d180af015603440d181cb038e06f4243817b090a0efc1a387531b4636846cd8db11b3a36646d682c3010e038425985570516227491447538e3a1c64159871300b24a043eb86430ea62a0a3ebc2c9010e38f46ff8de31ce20a2c07084b324511d4e38b87150e26190c5308a8d15762b7c17686e906521f5c3a987e106c6155c702828b1c814a066eb8e231b7a38c471680e10586021407a800b8966155c005527f8e2e1c4c0f68286a4fb17bc20f527b82f6074293cc2bf00b648a293bc233063e04d2924d2490f4506360c69260a4eb00dc03652738f461d0c3e082d4a4e30b548dd8226a4df219c3c4526d8e3a1c64935c7170e260adc15d9267811e499a934c2bb24cf079c143480590ca1fd23a7c8670ed911ae25b85a48017056c3c4878d0e8e1d3c3b68805017e002c23552658f1a213c402523ba4761dca903c71d240d220e38e871b0e2e1c4c045808d033a222c1368882a4c7034c25381d1017e48943cc52618e2e1c5492fc08d02e9488e911817f011635c292ec7170745496e36786c300c2018c1a0921aa4b303d405f876b0eda1dbc3a187470e961e643c4877f03a6056c2c58136a4af038c03a5255838647fa929c0f7028549463c0884f0f4d493e06f924d826a01b4925c77b249321943ab524783a204443cd88670ef149160238074a48721ac42952418e2e1c4c91fc08f050548f63c181e32477089c91cc7510f5148de0218074a46b0cbc0a152338f5202fc3a88772a4571c5c38a922aa4631c5c3898282843b1c542d24215842a006c10e522f88aa482a05dc08d245502e605d80b9245b078c113522b81fe05e2914c2d5244f02fc3e0922590ca1daa911c17b02fa05fc6cb8d712443012c055521f8e2a1c4c25784ab243b39b48e18e74a4371c5c06683a2a433299490bc73314cd48569068e08a4271c5c908c0c50745483e031920d83ca08ca905c05f00f5482627a8128a40f03ac1df52058e321b2c35d8047009217aa901c01d005e084a900c0e900e947fe38b871523fb02340bc51fb897616928fcc6cb0d8618321f9c6dd07e6160427c51eda3da1f7a0f8c1ef03e21b5a8ebc3850b0a475a8fbc6d90a8e1c228f9c6df23e547d637584150a1947ce1778318a3e31bd436c83570e1947be8d580308fab21ac3ea51ed90d61f2a42bc8570d6d204e430881290431b6438547558eaa20842ac51eb80a2085a8f4c6d90de21c2c1d486a8a3cf20448f2c86b1041478e36c8708a3c31adc411886110ad206e435881aa3bf1c5c1b8837305fa0a028eecb2d0e6e2ce23e6c8610f99476e17180d2a3b3131c2ad51d783b202840ce51d58d961af48c351d3870a1c9a8e8c6db0bca1c8427c51cf8986138a8e6c019005a10228e5c1e903ce46e28e4d1b9238f023c0f38280a38b017c07580748a4f0f3c29351c3812212d41e78484a3833c8479284411e2946fe091802b043146f616b91bb8f4621943e043758e2e0df41ba51b98e2e0dd228fc51f0b4146de1c18726a36b031c06881da80ef017c0748076a3671fec8d8c84f0f0146be1bd82f1062d46b606580cf006146ae0f481eb0dad46a603284b5085d469e379859ea34b0c5409151a380ca1c2437886f3086d4686351919f897e034a387c6f10e1d46760dd81daa33703a48ccc05f00e9465e074805f08aa01da8cac0f702491c4636c8710a327017c07580788a4f024425a847c8a47149c3638522a323350c2ab8d488b4706fc0ed459f8b4603442cf518f84220824018518d8ce61b3435f918b8b0a0e2c39351898d9a1afc8c3c385230b1614393483190d220c28c1c4650abd46060838172a2ff1b4436382330c2145f626684cf006145ee0f6823aa2f3162c8bbc4c70ab1) (ReplayFast.packedGroup 6 0x8a244ec05b058602fc3b7874b0f4a1dac3a187c10e264aa493c85ef113a4c32987c08f0e2e1c4c141828924f14c3656f868105b54c2e02d922d045a17dc7155309826a3682973d2e71bfd4c1e36586c30c1a1f82982c23d048e34ca981c291051a37c2980c3ab1bcd4bfe3ce92fd90be1d6a97dc7150e26350c8e18d40a5f3016c123927481031c5c04092e5838e4a8e19783a28103002c04092f11b3e4b940d392fc81031c5c3898081010a021c6dd8e0b03864a8a978c0d501be34d402f92f0a5cb4be40058d9f00b23a0497b82c3017e1dac3b787430e961e643bf92fb1c164b9497ec3ab1ba94b9697280590e2a1c4c09b850303aa167c70e850b0b16164470a8cdf2386190c70b52fb8e2e1c4c0478283050e49b400d802103ce37bc12992571a694be60058d9f00b23a0497b82c30e2e1c4c97d8e0b011e0a0c14392d7051200ac6ea925501c2069c6dd808525f20b5a97dc00b1b3e016474092f70586021c1d58dd501c2069c05f876b0e861f0416d92f98d3e387a97bc7150e2612b425892f59c2e470c70a52f380b202fc71b813ca5e3037c06d8d35246e356a972c0ef01ea4b92977c7150a06142c2d48e1ca5db21ac3ef52eb8d3e39fa974c5f30bee39aa689cd1316754b9e144828b248238b2972d2551b754b8e06883a2a5c31c5438992dfa386399a96ec0e101be34c296dc1a7035a36da96cc28b1ab12fae3898bed17d61a045f252d78e2e1b3c36181bd07560d041d152d59c2e17dc732522790ce1d8a16bd22705ad4b4e18f922ca5a31c543898dbb1b9217dc8e18dc6a59f399c28f8e7aa4871adc921882ea59b1ca466f52a7809a02aa546ca8d0f49147e25d851e9a271c5c38992a71a254b2e70b8d432552037c8de4b3b8e262cec59f867b16794b260d2817f258f02fc04d876b10ca1d82962c08b008602aa961c67b148d4b0638b8713183e19ec60d52bf8e2e1c5466c8c1d02a6291295ec71d0e364aee0218045033d4a6e25684b11cc91d463d187a90e861d443ab87fd25354ae63a592b78ede02fa95ac0bf0ed61dbc3a1874b0eae1fe494dd29b00e14ace05f84190ede217c3fc52ad838e2d0438b83a3063e0b6c3e087430ed61e8c05f822d25594ac63d4882b0ff94abe02d805d1c294ab60aa8dbaa557077414352a983c608a2953c26d18394a961e2850b083d147e38a851ea54747fc950c02b050d4a760c68dd8a4571c5438984ad096238f48e18e3a968f190c1e2855708e12d06046922a967b1c4c59e8b4716814a664dc89c50d0a26f25a3c685168d0c168e18e688017002c9369241060a38ba44fc0ef01ea49546de43059d02002c182871d113e0efa946cdc7238637223e4c0f50f91227e71f8e8100160c149368717037a0e8c18f8339113e35b2922c0e92489298e036800302690b6616c80be913f1c64389828d113e298c942cda500c64a5412880e9248a367244fc28d0592021c03192852542393412e889f01d2351244fc0db051a0b2404387132532034c00b8091113e190c946529981ea06b402c84a70f914a3e3a5877f02694a16031871d0d9e1aec9478dc123fe49840c58019005605ec0ec831900ea084c9428df6a51f018c94792a104ba4a646978db901d2011c94e52a18e321c4c531ca6114ce19ec3528a62a51f1c7436786bb23fe49840c58019005605ec0ec831900ea084c9428d3304ba23d2942c0db007e4a143e1c09905aa1d8c43387c2a517140c2cf5281808a01d23ebc059026901de0228076860b49b492080630e3a1c6c38b87150e260cb41d59213074608cc06480d10346072c0e1801b005e07740f2819d090a0c143eb8dd91b7e357c6f98e231c8238f40bf8557051e27823ebc0590ea61f5c945828b051a35623ebc0591bfe4a3c3eb47538e3a1c6c0ce87151aba37c46de8dd71c5a38c4148817f0aae2782182c1c7019249049408da08017018c00581e50ea61c74182929f837a0efa927ce37017d1f263e480bea363217c3bf4e378efe2a3642f876e8f931dc48d88134860b2a3400581e5009a022c93f80631d021c7438b83a301a60efc19c818d060a0a2492782350f9238dc36586c30c16390c212826300f234e23e4c0630d961b0c305842500f2351412e82611ca10b663b982d90ea21f2294ecdc11b7e097403a8d2ea52b369412e8d2ca49f493c6e581ad1b5d4a1e9438dcd036a3662943c1ad036236c2927c7150e26493c6df8e23250e470c25d8e3d252a390294dc00708314a1e0f280630d961b0c932524f8e8e129c9278008a4cb182c11a524f80c601d4239400985861c5438982d524521f04004805900ba1d0c6d08dab0f5e470c139877d8c8636b23a3c085010e36f2239c0df1a890c160f2804d0e3a1b3c35d87db0632084a005c08b24fe018c740871d0e321c5c36786bb0566002c93283a3063e0cb419c8317151a0efc069818d250e1f6c3a3847314aa493c1828da50efa3702927cd731aea1df60d680f51b221df472644739b72493c23947478e324a6c3538746a537493c94d828b1b7e06b46d1529b9b7a06b46d0524f9b3a06b46dc47478e3a1c6415983bf0fb61b3c35d8317249e1d1c6dc8473810a11ca927cdbf1be6368c71b8d8101ea1df23edc08b032a48823bec059060a0d4409a92890fb51d1e045828b1b7a3684712805901ea1d1c05580330086493c69b47478e26)) (q (ReplayFast.packedGroup 6 0xbb495186bb0d961c6438987330e620d8c3ef87e310d621843e587d9060e0ca40ff8243047a21b42f38d0890db1aec361870b1cba0ea47214731a5ca1ba417692a30d961b0c38983630fc61f9c43087f30fb221b4194821f044a2dfc5cc87310cee18325bfc7150e262dfc2c68b86a5cb1c4c4e0499d8e2a1c4c4e0899d0b1a269a951c71325462b7a96dc3ad24d94b666cc888f1ae54ab66d28b211b814a8e39b8ac4a53f0bac184528581d64a0293cc4851cad49ce1438e26a4631a7434a521985d60c1a903ce57095a397a8c8c08d2461394639989be9683070c1d14b298e7633ea590c1c11681064604687150e2e06423edc08d0e2a1c5c01a80371ac636140c8c0f9032205da3bcc0e50fb509463bc88670eb1009616882511d02002c012930694b736f43218dc8804b0b44128800b004a091412f8e1e804b0b44128800b004a383c1248e508b2b03a49034251804a0b44590859504a2383c11e82471bee296c69d425185a20914128825d1bde34d452dc0470ea522468c88d2e911b11947374595a48249e436186cf0e2e0e8c0128b2106822d043a391bd0e3a0b441df925b0e2a1c4c5338a5714b622444468b290d361a5c06985ef0d3a03540ec92ad139216942ca81531b992ca625c84bf1cf639bc2ab8dca96431c5c93c83a3004a0b4438c871306722c84355869496431c7416883bf0d761b0c36686070e164a0c2949219250a49cc5908b230a1639ac12f8e4896430b4494192730d9a1b0c29486bb0e161c543998b290b262c82941c7190e2612fc3a55279804a0b4438e929ea4e7393c12f8e82a37b0af415f8e0a94c312fc2d247e180b238c4715889f036a4a0a012c2d1004a020447a8a61237a1f8419692731a6a098470f5273808a1d4a3f0c02505a2020447a8a61237a0eac689887124821d1c38a87130e2e486c1d180d103961a5c34e87e11b3e382c9788e1d00b20af416c9221895e12ac97a47e185a208cc00d81e50ea61f846a582531c0d46f61d5871d0e361c5c0cd91bd00c60cb490983a30466032400d80ab00f623628dec71d0e36066c6ea8dbb1afa05f446c4d138e2e4b92530c2d101021c5c0e19255074600ac00c832d06a61d4c69a82131223094c6f7488f81f249523f0c25504c234d469981e5167502e606280c9244101ee03d80b91aa205f46aa40b9830605fc6ba407b9aee36dc0c08d56804b009403d82d10ea6006492a88f5047a02e23a9c05f0e321c4c03a80c70e971aac34b40b98e2e243438a8911008e4af46dc815311b1009605c807b0756490438e871b25ba009400c92550e8e1d4c3a58247260a34c40268051033a349c694818311b10096920802524aa1d1c03d83ab25ba02e43a987e10e951d4e69b824711e91d2e15f805b0e2649e4253869b0d2e17bc34e91bd2551009603d83ab25ba02e415f821f00b6490438a86cf0e261b340158025005a223c06280d1038e072c34d8697090a17bc34e874b038602ac3a3810916764c14530875296770c541094a618e2a1c4c52d8a6105ae119c965474b804a00b438a871301a2121401582bf043e016c36786cd02c21d1c084811504264c1452d8a6105ae119c3a5488f805a0094015807b07564b7405c82bf043e016c92087150e261c5c1d1835304264c1452d8a61111e48a425384670d361a5c24285ef0d3a1d2e9658e2c81730eac15f92410e3a1c6c38a8717034602d43d783a3063e0cbc1a98871011a47fc0ba802b003e006407c81a10426495c9829273017101ee03d81a30e96017c68991ff0032480403d874b1a26068c8ff80f90032023438a871702ea017c38e871b167548d66f181a71b59344e02f81a31a2600641d5923510e1344e02f919b10e20cbc90980749677495c0d0474b8e261d2c53087e1848e4c323a5c07b03463a0415f821f00b6490438a86cb0d861c4c38b83ab0f5e190c3f0887123fe00ac00c83a306a6084c982874a90e34b6c6cc81a51b351f8603d81a30e2e4a8a3d7c1a31bae06940d38dbd168236823a5c7e114ce17bc30a867b23864b2a03dc2d100f51a3602d87710f4e02fc346822e8e8709cc05f874f0f61038643287ae80f73a04040805b0586002c36586c32602038443893171676022405f876b0e861d843e0807b0c2a1d2c0198043008e01249369241167a1f8411e8d591bf6122404e4b3da6064b646ae474b80161b0c365930110e23a0404093171676016c07082c3011202fc3b587430f8201ec30a876f0e961e9402f871900ea484c071831f24da1a9c920930b04924ba49758d131c6501ee02f80e101023a04161800b0e321b2c36186bb25ce01d403d921301c6114493686a70c1a1794975835324822cf416d8215260608f46ac52e7839e02040058e810e3a1c6c00c8043008a49540d087190d961b0c352860d25d6372c73f85f3257d2cee438931300be02040058e810e361c6438a87130d961b0c30a86a7167639bc0488485090200741e4925709492cee02f871b0e321c5438980c7019601d400e8043008e012493684a509064ba49738b3aa62f1c5425384ad096612c49898e69262b072c2d253138e2a1c4c8e18e6e90e34c04740808110e23512986c2491a9521c6123871310e24c34483868912014c4638a87131c5a470c715530d848e038402d82c30e2602fc3b5876f0e861d2c3ab87a500da241c48080050d0a) (q (ReplayFast.packedGroup 6 0x4a4412d8e72a4a34c9c18f81d3029a1f8c0dc81c30346022492886431c4e375c167927b266b37c494892ab84b638ca93dc0cd2419494618f81d3019a015c928927b255617bc95292150c0e48346fe5215863e033490a52ab81a20334389823b0d360794704527b81124c9c0e981b90386068c068871325561a6c044932700ae17bc95286071caa378493d8e2aa557397c6f68e3524f70b1c9485251819a015c119823903ca17bc9528e6b1c12096c7434e6b8c0e37f412d8e6a8eb310fc20c44638bde08d20e9cb211b5d02de0a687e3037207140e18b210346034406480570e2a1b3c36187130e2e087c1a280b703a6366c6d38db101ba0b2c3ac9251267e4ce405f8d530ed61db43b7803510ca219c42f87610e8a1e9493d82411b3a4c8c6d081e308c608bc0bb85ef02f61a6c04c8db504da1cbc5da527b81921c4c38b922d044e4aac6d05251838606e43aec71d0775074e0dc80670eba074c06e92dd1bb1074e3ae80b7029a1f8c0dc81c50346034402b81d3048e09046ec8df3266a213c3c0879f1cb9074e05b81a303a60b2c531524d81921c4c38b922d044e381e9558dd694c7015c3af882b0f52089c007800524991d7605b81c50346032402b87130e2e381c0e982cb24a21d743af882b0f5248b411392ab1c611d7e02b875f0f06298a928ce0703a60b2c05b81b90346015c06e80d71aae06449968d771bae03c4916925102691d7670381d3059602dc0d180d100ae1c4c3ae884f0ee21e9c113822d001a17bc05f869b14f712cc90f475d816e1d7493d8a7a951b2a341164a7b8372379a3aece07016e2c840e186cf0d86087c1a2871514f5074e05b8b2103861b3c361821f068a06e40e281a30192015c38a87170fb6377472d80dd00da1d5c3ad875d10ca217c427877b0f3a49ec09a813b17aa03bc2c881d2a68f378c8e18de0a4f71e7c3c081a30192015c38a8717026a04ec077858b03a705dc0bd81d29c0f06e4120824f268249ec70393231c654d1605f83990ee2213c3f653439bae4c8c6e9534181ba37aa93dc0b7029a1f8c0dc81c50346034402b9335109e1e043cf8deb1cbb068c06480570e2a1c5c09a81d101de4d0205bc1c324f60c9c05b824f1cb949ee0dc81c30e3a0eec59093391aa600d40e28db10eb2070c6d382cb0372366c06e81a300ae4cfc05f876d10ce1d143b588650f321d5c3b0814d0fc6032438a871700da0884231927b02ed118e59081b91b36034406487150e2600b407780f9090a00546b98dad08c6060c04d5339964207146d887590386369c16581b91b3603740d18057267e02fc3b588650f321d5c0c88d73006e01b41208d9d26724a8a99fc087010636849968d528eb31c5438984ab095e36b48e18daa816f06e40e180c900ae1c543898717064e1f6c6ee80dd00da1d5c3ac886510ce1dac3bd8763267e02dc15f82c51c72389c8c8932d050e0a246b1802b01324d060bd8176a67f070c0dc8ddd01ba071472d81a300ae1c54389933f1b0a03c409b850b1caa470c72b8089095602fa99fc1c30372377406e81c51cb6068c02b81911ac6020c05f933d895612bc9708e56a67738e41938da2a67305ec0dc8b21034607446cd5337834607446e95335858a078c04387130ee21e9c05f822f0bde1a1c34d921f1d094cce38b8b40a66346c43c5474f802a02fc3a78744a4cf1dcc13887b790561eda6f9c7130e2e37cc9338e22a65f4cbc6e8532383ce4c8a997c35f1c691ffe2428e3c8fe31fc43ff532d81161c4c38b829b05054cae0f3821284a31db405f411184a20442994ce2306be38e2993c08f24fd4c961f5918ea6471c4c38b808f05320a1297fd2ff03a12a2e0f28a8aa6430794109531f86be056298ec05701ae4c726a8c035006e35e46a892a31b014c7604c806f26374bf43b2531981ea04d298bc35f04e14c4e39d8c44a61b131c2c5855aa60f162c6765303810e09c2980c6930e321a8a97ac08d0e3a1c6c38a871700320144026817702f206e40d052f18e3a1c643898717050e0ae24dfc73313811f8e0ba87e3137d4bae02b80dd034e074409a92e7a3621e724dfc6c30d761c4c4e08733137d4b9602f804524014a1602f92848ed31edc4158768a547022c07382a7254d49761d68dbe9c8f1ccc5cf47e386ae1f8a684ce51138126fe38589be96ff36c43978db496531f3c3d6c8510f5925665948d2286c706840bb417586c605d4389894707222702436c0c5019a4a023ecc2531b710d8e38b871312b105d6389871712b21c4c4a383630e3a1aec38a86cf0e2e05d44368dc31c8e0ee404681b90fb205e407c8318933b06f41d1492d837a0eb438e86bb0d9e223c92a818d063200ac00c926d042521b690d925d0386071c6e08d99064a48346dd41758e2e05d41d181750386072c4ce8dcc82eb21b41b18dc316fe38e41da8d09011a1c5438b8179125a05d2684c1c5133a396a496c71d0e3600ac00c80f9125a084a5bfc08d0e3a1c5438c87130e2e0b441dd81b902f20634015801904260a1c15b492d854e0682436c3590fc74b943898e50810302047064363a5461c7435d86cf06c60c5c18d87e3111e0ea46dc8dbf04aa373a3f1c6cf0e3a1aec18d92a30e2a1c5c6e18df9011a03e40bb91ff0236033406280751a7a1f7e12d8e5c86c70d8c3ecd2a30e260d2449647318e6e2e1a1b1d2e50dd2) (ReplayFast.packedGroup 6 0x39740ea879d0f3e217c42787490eb61dfc3d287710f8e1a0c0368247044608846df8e41010a03d405f801509560f043ff468381ba068c02b8001000604dc34182470446390405f850b09561d8e9708e3c8d07140c06e80d1019a015c03984390d0637cc72082c52552142c2f784351c751a0e002800101ba068c06880570e260afc16d80bf04521a7434186971d01075611d80dd0346015c0e8817b03aa1dec3c08865109e1d5c3e087710f4e1d8c03680330002001401a8e3f0346034406280c90e260afc16a82db017e08a4144869d0d0602ac34b8d708ec7091c1278e4283ab068c06e81d50476072c05b80570e2a1d8c1238dbf1c8203d409b858b0b2226823b1c1a301ba07440bd81d51cba1c740e7823b077e072c05b80571aea03d409b87631cf535d66dc8dcd0ec604dc07780f11aea469602891a49cbb1c5c11d80dd016e068c06480570e2609045e987570eb6219442f877b0f3a1f140ea81d11cba36fc15f82d505120a2c1418dbc9cbb05ec0e581a301ea05f40bf81370ec639046b78d95057e0b546b0c28901711d8e38a858b0b222afa11dc22b064a0ea4726422b81ba02dc0d18e5d047608ac6df8db9264636f41628a6304960ea46e0423b8346397406e8057010a03d498c92eb0ef61e040bd817f10ca213c3ab87710f4e2f4c3b183a904752f4e02b8241007201b211dc0dd034608ec6ac8d612646092c6ae82c514c508ee951823b049637da128ce590346094499f80dd039e032402b871d0e261c5c1658a630482093c5e9828326a603d498c92eb0efe05ec0bf885f0fd60eec1ca835f1aba4a8c6f85353816e373a5e9d33f0346094406e82cb14c6090472e812f0d9e1b0c1a280b701a21c54365871317a61f8c6df8db9264636f416f86971ba2296c32191c325a218545f4867b17cd2f4e0d180dd0596298c12081cf01a2015c38e87150e26021407a931925d61e043bf884f10be1dc43f583bb05be02fc1ca869706be054c3ed8bd10cfa2f4a99fc251039e04bc05b81cd01ba068c02b8dbb1c2203d498c933f25d61dfc6ad817b02fa217c6be87eb01724d6470582c7263b0d7c1ca4251839e04bc05b81cd01ba015c98e8dbb1c224cfc6ad935302f609443ae53598512015c996829f1c1a37bc160825300720b5403692fd0f894d4e99f8d5b016e36ec06e81a30192015c389871703a24cdc3cf838f06be213c70587c7050e0a0c99681e7051238346f7825305a94cfe05b8dbb010a03740d180c900ae1c4c38b817f03a24cdc3cf835f109e382c3b38283051200d404c4251810a068c0688713265a4a8c7058def058e0d7c0f0933702fa35f405c828905be09c434b87b11c42219c97b8250a66f03d40428e7302b14c761938e58a5eb02dc6e180f5039e04bc0e680dd0346015c38a806f0eae21943bd87dea4e70324389871703ba078c9394e738e2a1e2c42f877f0fbf4a2c09b475f806a1f7a115c0dd016e068c06880570e2609040ef8a630ebe0b344158dd10f5208aa72ec0dd048e0afc531422b845635de2f7869a8fbf05fc04c47db9c6a4c8c7044763834603443898df303c60b1405f822f245617bc3a0c69b1c8908ee06e81a301a2015c3898a6300da0afc16282cd000a00e46f9822b265a17bc34d8e34816f4cfc0688713264e08ec0e98e73016d074e0438e2e816f02dc0c8d3271c5d02de3a080b703a6070c0d180570322000c3ed8135058e493a0c8c741047602dc0e981c30346034406680c900ae1c543898717032205dc015802d01de121409a8781109e1dc43fd80bf058e0b2411a8e571cbe17bc30392a51ca9106e16382bd1c7106460e181a300ae106c3a08191017e0b1c72c4191816e074c0dc81a300ae1dac3b7886510be1e643bf813501e239746ab81911aed1d060dc9348883705ec0a687e30372070c0d180570e3a1c6c04980d70342106c144826b051e02fc3b588650f324cdc1dc81e525ea2cea20dc0d7047602dc0e981c303460344066805701324c743b287630872217c433877f0eda04ec05f85030a160b1c1648e551cbe181c21a423b838a39ea05bc1d3016e06e40e281c30346034406680c900ae1c54389831f0fbe387472d8de9264e03747188087058e49ec702803903c24d4c948806d0eae21943fa874126ae39c48e184851cd200bc1e083c90476005473185ef026210fc20d535781a21c4c25484ad1cd23a149aac6070d354d4e3ef81c5063e02dc70e927b1c0a096c74153518c8639c23efc7df267d4d3e1299228a6971e6c0e8533f816e3862955c035006e356c0c88d7ca4431c5438992208fbf034438987df1ce712cc257921f0d36181c73347df8372070c02b8e730fea21943ab933f00724aac6ee80dd0fbe01b2955d33f007239cc3fa88650eae4c9c0dc80572696375c06e92ab00d94d361678e34a69739cc3fc885f0ede06e40d18057010e0b1c05f934981ba379a99fce730ff2217c3b7831f0372070c0d1805724f64ce46fc8dd3010e0b1c06e80bea4a3389c1918e249ce70c7c0e980cd24a239cc9068a8381a2032402b80670e2a1c4c6ff91c3090a37f41e083c90a162a0c20b5339a64e49ec6f84e73a4a239ca93ec0d1019a032438a87131cae470c2428e55005e0f04285927d047539ce993831f03a606e40e181a301a2033406487150e2608cc01784851bc6395c7168087058e)))) (q (q (ReplayFast.packedGroup 6 0x68c1af87e304da49ec3ec8008a42b02dc0ea93270e8e068c02b8ded1c6a4cbc0df8e85243e02fc3b5877110ca213c3e087ed072a485444ec25305160b523acc0d10192015c38a87131ce2470c2428e6907820f243ac43058e2a1c4c44e84b3096206fc18251bba38639c2741c1a3267a02fc3b7885f0ff21c543898e5724fa470c18f8e551cc7142c9794e5d83aa4c9c71380b70e8e034406480570e2a1c4c01c81e1002a09cc1e0864324f1381e38e81cf03aa0344389875f0d2e002c1dd4deba53639b42548e7494f3396c0e48da6926b1dac05f475f8e321aaa110c41b0582389a0eace19044239ec49a80d10e261d7c34d85ef03aa06ec05b81a30192015c38a871714f237ac6db80dd1be637dc143802f03ba121434180891b9137de3a38dbd03c61a0a6f9c7150e2612ac257928c9bd707540dd8de7010a29e449a80d10e261d7c34d85ef0346032402b87150d961b0c38b80dd0c22104c8e18deb03ba00140f18287262212ac9124deb8d0637662558e6e94f3093c73f493583aa071c70c82cb1cb11d7e0ea81c70ebe1e7e3cf82cd059e38423cfce210596397a3afce810f3e07540e38221016e1c54389875f1c3a396c6e689351c620d7c53c84ad09620c161828e7094f324d471881e3016e373404281a301a2032402b87150e2602fc3b6876f10ce217c3d887f904ee190c73891c3090a39a41e083c90bee1d663ac8e62926b02dc6e680850346034406680c900ae1c543898717050e00bc0ee81e7090a38147388241007212b434180bf0bde17dc3b58e6910ca21a23afc1d50376071c38e83bb09661e7c05b81a301a2032402b87150e261d7c3f18dbb126a1d1c6de8a5b017e190c8e184850ede4b446e383c10792217c6e287f90eb124d605b81a301a2033406480570e261c5c143932d264600bc0ee8d551b72020c01a8241017e1a0c3b585ef0bee21946e388698eae21a23afc4b30f3e07540dd81c70346033406480570e261c5c04280bf0ede1dc442f884f0ff21e94414893514f21d7c6ea8ddd1bc6375c9a1872f0aae0a1c120859900564934281831f028d1d7e259879f0346015c04280bf0ede217c3fc893514f21dac43287570ec207540dd81c7016e032438987171bb237cc3978deb0aae38b4141932d05121d7c6b44df3810a032438987171c4e0a0c99682890ebe358a6f5c79f03aa06ec71780b70e3a1c6c38a932d26460674516817f17a635626ecc71d0e361c547088e171c161cbc2ab932d033a356c0bf8a2c9aef1c547138e2d0e5e155c66d4a7981a2032402b87150e261c5c22f8485005e0f041e482871c52382c53c9310926b1e7c49a4a798bee1d6249ac1d5038e12cc0d18057010a02fc3b8884f0fda3964397835f072d1a3638a87130e2e1a346ee47c58c8630423cfc1d503764d22346cde306be190c2ab8c108d0748cc11442518aae08ae32192cc844307240eacdaf0d9e1b0c09781d5044209441c683450d1a1e7c3e2893501ae1a0c19382cb071a04bc05b81a300ae07341158e411ade4cb498c923d1c6108ae07a83270596032402b87130e2e08ac1af8a79044e07740ef82871be637c46ae81d7254529e60d187150f521e94415885f0f061fac09e83990b22164c5e64935864e1a3416581a314c5227638a8713095a12c49a347c583aa08841288327025e1b3c361838d068a1a343cf82cb00ae037c3e2889d0d0624d474246838d061e7a49ac08505961c5c49a8e3106be29e249ac1a301a2032438a87130e2e0a1c141802f0512121491484ad1ce1227602b82cb064e1a3406f87c50f3e02140d18e810e5e12cc9a247c581a21c4c34d86970bde1a743e2822c8f3f02dc6e5468d816e093c6e7824f0482091c19382cb0346034402b87130e2e02143cf8dd926824d0c0f1835f176a0e543f587ed10be213c3d2868d045e35dc6f6479f8482091c1258327037e1e7c115835f1be60ed471293231bed08ae38a871704562eaa128c2511cb11f168dd82da84a304bc0ea8d750f8e0884068871325ae09443e282bf058a0b346ec8dd71bda490416f86968f8b02dc6db80850346034406480570e261c5c49a83251bb60ea46ec80df113a37b434d86970bde1a7416d87c510be1e9411492a91c0d22766ec84b3261e22746eb4d75837e072c6ee4869886210e4038485590d2215435b493580ae068c92687a910561e0c98c47c79cb64b5c6f4479f849e3a0a341c32705961a0a3bdc28904e11a0e0df80f50346015c38a859f0a0604f43c0884f0f4e4934128c24f1bd508ee6e681bf1b6d08ae38b8bb50b1a2eb2110c1d51baa06fc70e9221025e4b5c70880b71b7602140d180d10192015c38987170442388434b869d0456382c141828905be383406f82c105b108ae05b8dbb025e07546ea92d71c220d7c16380d10e26088471086970d3a06fc70e92210d9e1b0c1a2871703ae08ac70683b51c1e0c8c49a422b816e36ec04281a3018a032402b80df05b20a24146828b1ab64a9c6f7422183aa37540df8e1d025e4b5c70880b71b761c5c39782211c160d7c4ae422183aa37540df8e1d025e4b5c708872f059e488436786c3068a02dc6dd80850346034406480570e2a1c4c38b8287050600bc0f38289090a37bc70b855717aa0c8c70783b51c1a037c9a741d584a238640e580dd016e068c06880c900ae1c54389822b0476) (ReplayFast.packedGroup 6 0x1b0c20985290e2e024c0c092331b2e1f646b94741816e0754993874704e209d40f08e091c0a190c5414395819a07542098073016e4c9c3a382510346015c5fa80bf1ba61a340dd81bf24961b343618529072a10e42218e791cc213d42a54395816e0754993874704a2068c02b807317ea02fc3b8884f0fda1dbc42f87f9019a0e542f78397083a164c3a052218d9a1b0c20985290e2e38d46d087d91c61374e128807303aa02dc06880cd01921c54389922b090a118c1e48dc48d1b02dc0ea93270e8e09440d1805700e62fd405f876b10ca1e643468d610d1a02dc0ea93270e8e09440d1805700e62fd405f876d10ce1e241af8159002248f46c3c4451cfd35869108dd68d1b02dc0ea93270e8e09440d1805700e62fd405f876d10ce1ec43c480c5019a03240bd868d1ac201ec6b2835f2496057c00780f304e2361c144804f015535966eb817d1afd3586346817b016e0754993874704a2068c02b807317ea02fc3b688670f621e2406280c91aa20d7c932815f1ba6003c6b28271051202ac6b64d5183220752346c17b016e0754993874704a2068c02b807317ea02fc3b688670f620024168815324ca374c3468005007235446f88d591ac209c2346c1d5264e02dc3a3807317ea09440d18057017e1db443387b102a61dbc42f92651ba605440bd877f0e2a1a340e4859f0a0649e493d81371b3549ee0be8ddf1ae549e605b81d5264e1d1c0d18ddf1c0f36846a98d9d01721dee0f0877a9bbf015c09b4dd382fe375c6e981e1051e09c2346c07304a202dc0ea93270e8e068c02b8bf5017e054c932815102f61db443387b10e8a0e3406880cd01921c6c35d87150e321c4c36681cd0d1a05f40bf8d9101ee35947038ddf232a13e41f68485006212840ee80b9002a0a241e282711c59381e0ea80d1019a032438e871b0d761c5436787190e2603dc6b28123024a0c5c27a8ddf0662381c24d4ddf81a2031406487150e2612040568d690aae35ba6b2c1d5264e01cc5fa8251016e1d1c0d180cd00a6012c9258d648d1b0754993807317ea0e3412880b70e8e068c06880cd01921c543898ded1bae37a4925868d1bbe0f24242526583aa104c066924d8d961b0c0f29264a47b02dc0ea93270e8e09440d1805700e62fd405f8771109e1fb43b7885f0ff2033491e524b80ae02fc3b8884f0fda1dbc42f87f9087e0f0c91ec4190bde0e5611c831f072948ce6d88d951ade03d40c08158a457075499380b714b71f8c52d8dd0a44b190c238522183460742721c1d5264e375c05b8dbd034635740bf81d09bb71c54397855714592fd6163934c88c71dbc42f87f9078200bc02b843f08c610623bac31f0465094603984b11d0101ce209800903aa4c9c05b81a301a2032402b80670e361aec38a86cb0e321c4c38b8073095e12a473d8e2f1b9639fc73781cb0392111424084851cb236bc1e4835f08b2179473084a5266e2fd40bd85d32546380a039ce7f00e60344389869b0bde02dc0ea93270192015c38a844504a21dd46ed841d0832142c1e083c5090a36b40dd8de29bb71d1c0d187f910be1dbc05f87f5858e38ba3bac05701a2068c0ea9327016e1d1c389869b0bde01cc22287f5037e1dd471847f584a2015c06881a303aa4c9c05b87470e261a6c2f78073088a375c3bac2c7017e1dd43f8874084a3015c06881a303aa4c9c05b87470e261a6c2f78073088a1c5412887410ff21fec42f884f0ede1e0405f82c71b7a38c40e4859f1b421d6628180f5026d1d0602b8715083a106428183c50b3e1d62128c1cf01a2068c0ea9327016e1d1c389869b0bde01cc222838d019a16240e68e2f058e094412d82631c063934198920c80e702dc6e58e7f01a21c4c34d85ef0346015c22287410fbe01cc6ee81bb1b4e03d49104073888a00240d18057075206f40e38ddb1b36098c07a850b00e6492c09b47df9aea396c0de8de88e83111406887130d3617bc0d180570e2a1d042c481cb14f203d43fa84190ff6213c3c087de8feb001c97a4741888a0344389869b0bde002402b87411cb60ea4727826300e61d5c43287f508320f143ac4741888a0344389869b0bde068c72c81c71b5e03d402b92208013075405b81a301a2015c38980091b7e1d0471c81c70396002c6d18e410d36485407a85ef1c8638ec22284af2443142c09b91b308391d0600480d10e321c4c3a0922b0e9639123a0c1d5264e002471180b71b7e0d7c06887150e261c5c3a08e3b238638f490a8e45243f190c3958c22a42b1c4c9aa47ff858e0d7c008801302be11a413b4741816e075499387470012388c16381a300ae02fc3b7885f0ff2034406487150e26390c222874108320f041e287fe8e83034438985ef0be21d02703c485113b00bc11947d98a161cbc604400981a21c64389874b00110c16130844504a3015c95a40099c0e02dc0ea93270e8e015c38a8713001608840048d751bba370c72f8e271cb606ec6d380f504a23a0a004c1d5264e002c1108e070e3a485411d8009077508ee2568304801306fc70381d500164c9c1109215016e1d1c0d18057017e1dac3b88865109e1f043f680090e5e08ec718835f072a0c7c93d889d1c09002605b81d5264e1d1c00582210346015c05f8771109e1fb41cc831f072e1dac43287570376381c90a8009267200e4129806c801302dc0ea93270e8e)) (q (ReplayFast.packedGroup 6 0x1ec411d91c3242a09d40ab8159001e03d413b877d1b69055e3a080bd04ea1dbc42f877f039616240d1871502ae0d7c73042758ed621943cc81d5264e358211dcdab1c56395407a931e817b1d040e482750b3202f411d8dec817b075499380730ff602f40a8815302f6002405b874703460344066805702fa05fc74084ad25c236b46c68d691cca4a8c05c8dff051200e40f082710f66217c3a4875b0efe00540378ddf078210e4281842e96ff217c3a447fba62212b471a42758e8207240e581d5264e1fec13a846d97ea39e213ac741039607243fd815302f601cc00480b703aa4c9c3a381a3018a032402b87150e2602fc3b6876f10ce217c3c487b110061dfc5a3877b23862dfc6f68d751bc61ffc321846d04ea121c04b82890162355a5bfc15102a605ec0e48009016e0754993874703461c540be817f1b5235cc6a992a31c0d1dee0bd8de102fa05fc6c58d67254602e43bd8dfc968f02dc0ea93270e8e068c02b80bf0ed621943cc80091bae368472192a326691fee0bd8073001202dc0ea93270e8e068c06887130d3648546f08dab1c5639540bf82c71ace4a8c73592911bf91d0603980b703aa4c9c3a381a300ae053c6ca85991d020b2405f876b10ca1e643a087fb03a237a23fdc74103aa4c9c039814f016e1fec2cc8e81059236543a381a30e2a1c4c2ab8b472386378c92c8dac968f01cc05b81d5264e1d1c0d18de124b236aa3a0c0b703aa4c9c3a380731b2a068c02b814f0b323a0416480bf0eda219c3d887150e2605ec0a9874116fe39a23a0c15302f602dc0ea93270e8e00240398d950346015c0a787fb0b323a0416480bf0ede217c3bf87f90eda219c3d887150e26155c5a391c31bc636b40be817f1b1a35a495180b905121d025a3c15102a6068c38b8dab1bbe162c2c98c188ff707540398d95264e053c05b87470346015c38a8713038e09441af82c7017e2d1c3b688670f121ec42cc8159001e09dc3fd8e691d0a470c9a847fb816e075499387470346015c05f8771109e1fb403987fa9b2b034438a871308c629ec734935723752d1e0bd81d5264e01cc0a781c704a20b1c1af80b70e8e068c02b87150e2602fc3b6877110ce213c3d887ed0b322d1c7348e8516ff37a48e1817d02fe39c46ca8d6f0c8602e41448274968f0944163835f0ff7155c3bc83978e5e0e5a3bcc7150e2648722ccc07303aa0344231d2151ccd094638a87131caa396c8e185571cad053e98885571c6101ce05b81d5264e1d1c0d1805700e609440a78dd11b7a374c16480be872b190c72b414f8e2a36940a787130e2e0e546088c1500e6104c36586c31d021a143058c0e872b36940a78b47072a068c02b859908c6072c99b8da688c72d1c1288073016e075499387470346015c7408463017e0b243fd80f51b41118e2cc8da50ef203d423145999b4a2d1c128807302a216640e587fb16fd36965a3839500e6104c0ea93270e2a1b0c38986cd039e06f40df87df1c4e397c72e8da70a52142c72b86430aae32c20a7c14f168e0e541288073016e075499387470346015c9069221017e3a0c20987150d861c4c36685291b4a3a02910cb47016e075499387470346015c3b5876d10ca219c3ab878902b6000c07a806f088a36ca906c14f168e0e541288073016e075499387470346015c0ab8779017e1fec741c1cb1cf3389c1648e5e8ff7075499381a301a2032402b87150e263a041648da11c62142c2ab8ddf1c5a1e04242884f07820f243fd8417087e38a2730ca791b534a2c6ef47798ede217c3bf876b10ca1e645a38395034607443bc4463968e09440ea80d1019a032438a87131b62155c6d6848508c60f246d44b47872a094403980b703aa4c9c3a381a300ae04bc0e38a791c4e397c16480bf0eda219c4018e5d168e395a72ec0b703aa4c9c3a382510346015c1ca80731cbe389c16480bf01a2033406487150e26121423183c91ca5053e1ca8073082602dc0ea93270e8e015c38a86c30e261b340a9814f1cba073c0dd81bd037e1f7c6d385291c4e397c28582c91962190c7414e5d8b32072c03985991d02071c20981d5264e1c5436187130d9a14a45bf8da585923684718850b19621a2c65a4b7f8b32071c00481d5075205ec1ca8251016e4c9c3a381a300ae02fc3b5876f10ca217c3ab877f0ef205fc3ec8ddf0a16393c6b792a31c0a2a0e12b92908fb3015c6d28d532546367401c825700d91de60d180570fbe366c346c50b026d16660bd839504a201cc00480b703aa4c9c3a381a300ae389c72f8ddd059205f40bf80bf1b0a358c3b692a30172219c6fc82890e8a1ec472e439584a201cc20980b703aa4c9c3a381a3019a015c5fa80bf0eda1dc4433884f0f121ec44148dd30d1a06ec0df8599072a1f640ac9221001e03cc07a82711ae60a2492687791b3a0a3c6a947d983aa4c9c1af8e2e8b331d1c38a87170b3230540af80f516fd1666997835f1b4238c4397850b0b310e560bd80b703aa4c9c3a382510346015c0398bf5017e374c34681bf03761dc442787ed0ede217c3fc876d10ce1ec43c48009019a054c9108395150639843ec8e79051209c43a081e11b3939e606880c501921c6c38a87190e2602ac058801d009e121424d47d98d9a1b0c20985290e2e48cc6b887d91aa539869938bf5254648349198d71063e1cbc1cd4a838d9a) (q (ReplayFast.packedGroup 6 0x27c38987150476470c0ea8a7b0362021402b8e351c16389c16687fb25721e943bf82cd000e1c5c1d1831f26161f841258da11a2638923d9c71b0e321c4c38b84a50d4e02a43d981531846307c33c8c248f671c4c3d9409f8ff6064404f47fb81be035c7178e3f265a35b204fc1d5071a1e7c36187130e2a08ec8e186cb0c2a024453d81b1010a015c38c8717017e1dac43287611d021cbc7178283050e0a240178483090e027c0a98c23183e19e461286a7265a35b43ecc0350139027e243828900ae02fc3b588650ec21b0c36586150e321c4c04f8d6d265a02a435387b394a2293433c8a468efb1c5c4ae477b9cea1b2c36187170c2a4b5460f474980ae1c4c38b808f24fe0a1c70b8021005e07740f382cd1bfe02fc12080390ed61a0c43285ef10d24b52182c0df09520c1233fc24f0d05166606f80d71abd0e5e1238682872b476c1d4925a83ab075473d42758046034a0eac7190e2608ec04887150972120438d84850792129401181d484a30a2c012423b8aae39ba0eac0070d2e034c07386aa82af078c125923b017d02f638b808f0e260a1c01787150972121205bc0e501a50046308869a80130a1c7174007816e372c0ea80d10e2a1c4c38b8009037a06fc00392e1017a118c6a880111cb639c4742835f0f8900466a880bd000e4b8400481bd0e2a1c4c38b815718223054008872f0729004605e87170e2a055c60a8011045730142c88c0a8023068c05b81d5264e1d1c05e8009037606f46a880d1000e118c008878b10be1dfc6da80f500ae140c09b4157801206f42378d50817b001c9708e6f000e00240df80d103aa118c1cd9327029e06f43ad825080e73a142858db4800f1b3400481bf0d8606ec2098529037a07549938daf1c5e001c38a87171cb239ec1af850b1809001e0ea93271c5e00240de8e5906be00240dd800701a21c4c6d786cd037e1b0c209852901ae032403387150e2e39ec6b68e7f0aae142c2228e6f17e61204249845880134d24003c1d5016e034438a871300e6001c6e391c3242a48aa003c073001202dc0ea93270e8e068c0688057017a001c0dd81bd037e1d246ca80bf0eda1dc4433884f0f121ec440187ed0172485438987150172470c11d801102ae03d40af835f1cb608ac72b40119b6a004472f423b9c4e36847188e350e5e0e641da9250817336ac7158e55002303d41af815e800f02f403980b703aa4c9c3a381a301a2015c38a8713000e072c0e487490b32004411d91c3017209d43c488670eda1df405f427582b6057407a835f1b4d02e606881d500e6072c3a480b7264e1d1c0d180570ff609d405f40118b32001c0e580bd00e61c54389871702f6004405c83972386481c1af8c1518221a247404397a5c237aa05cc17b0022166406881d500e6001c0e58749039202f400480b7264e1d1c0d180c500ae1c5438980bf0eda219c3c487b110060e5c05c91c302ae03d40af846f86be39620abcda71b5a1ffc91240b99caa0d7c3bd40118b3203440ea8073000e072c3a481c9264e1fec5a34007817a01cc05b81d5264e1d1c0d180d10b32001c3a481c71d020b246eb8da1113e00440ad878910ce4d2a008c1d5264e001c2cc80d100e61d2474082c91bae00241d48e252622365405e80b70e8e031406480570e2a05ec6b2817f1aba4a8c02580b91be202b401c8257090e01b43ab8865100211bc33f868b05be3382003c59903aa00240398d95017a02dc99387470346015c38a8713017e1db443387891006055c1d481c71d02001c0ad801101ea36ac6d091c30fb1001e05b81d5264e1d1c0d18057017e1db44338803017a002438a87130f6622748e18007002203d43ecd2251b59001e3898715113a470c00487b3016e075499387470346015c05f876f10be1dfc3b6886710061dac4328757017a1f646cd8de3244a04dc28180068fb31c4c38a91c302f602dc0ea93270e8e068c02b80bf0ede217c3bf876d10ce200c3b588650eae02f4004817f0fb2377c2818007244a392c6b492a3150637fa003c0d1019a015c1e08007085e10e4037489d82f601cc00480b703aa4c9c3a381a31bc236ac724817f1ace4a8c5418dfc8f6705ec05b81d5264e1d1c0d18dd71b4238940bf8d5d25462a0c6f841578eda219c40187b10f121d1c0d187150e26055c0ae815b002238bc1af8e551cbe470c9128e5682af068c06280c90e2a1c4c0bd8157072e1ecc72a8ddd238605f40bf8e571b0a358c321804b08de121c05647b38e2a1c4c38b835f0ef6305460891c30ef31cbc9a843979bda397c911835f0512057c007827082af1c547138e311c6a1cbc4d040bd80e602dc0ea93270e8e068c06880cd0192015c38a8713017a06f40df82510e92053c6ca80bf0ee2213c3f6859902ae470c1cd835f0eb60e5c738475b86be1c4c38b921e8e8336c42ab8dac87373a142ab877882af4c9c0a7835f0e2a1c4c7368e690aae1cbc732839b090a0c7c44e40bd80e607540d180d10e2a1c4c3a081cb039202f43a481570eb608ec8e192150efb481c1af877d1b6a12b46d6477d80ae4cda11dc1c9039601cc05b81d5264e1d1c0d180571b5608ec07a8e728eb74c9c71592150ff51d263a482c70592395490a8e5e8e934c9c7138e2b242a2fd20abc0bd0e8207240e58073016e075499387470346034402b87150e2602fc3b688670f12) (ReplayFast.packedGroup 6 0x2140a680570e3a1c6c38a84bf097a230c7268e191bce399c1258ddf118a0b14603809302fe06744e848c5951a02fa461c1b1034a37a2460c2c5245919fe72c8039000e1c5433f84a70b4a129c38a87130ef229ec74284b1095a46ec4614779894e1c5438980112386376473d467f8cfe075401c87150d961b0c3898717019612ec25f84b705aa302c70c8e6f0c2a17dc66b8cdb0c8619ec7178cd90e930b7c141467f9c3206bc04280571b0e19fc3cf80bf00721c5438987171182470c740874906be30443bc8c148e931c4c38a91c3082606bc0428e7b118a1d2498848c580ca00e400387150e5e2314069814d0e3a1c6c07380ed180e379c0ce8ddb82fe376a460c039000e1c5436586c30e261c5c30a88c31bc617dc4608cd7181e336c1af872f0cf638c46be8cd88cff001c38980110d2e01946be8e191c5e0b2c0f1867e9b0f06bc01c808500ae1c5438b8d870f3e02fc3b588650eae39ec70c8e810e5e30541af8e2f26462f4c7014de380721c5438b8e850fb637861af872d1829361e0d7808500ae12e425e8e6f1c32399c1e282cb017e1dbc42f87f91bbe361c20c4ddf8bea39fa6e9c7f71b53219c4014da5811e034a240c0910901230e38a86cb0d861c4c38b8e691cda18543978cdb182a337c461867906be33846be8e2a9b2b015c05f876b10ca1d5c03880050d0535f63898717011e0a0c6bac2e101a5359e07681da84eb024413a4d659c164cb46ad4d619c4221a62fa8e86813f358c9968e26807300e4434809e82a302fc71b8136813f027c38a800702a216921e0c3c1078a30747374d57829a1c5c0d288711bba0ce41d14d51875a396260ec7150e262ff6048848495a71a74389871718461a045fe4151813e302c01c809f097e3a0425d86cb0d861c643898e5902a238fc353800b1c3218542fb82470f932b4c56a867b15b1054600387170072027c72c83a3063e12fc74084a7010a015c1d68de7034a054499383391c5e36bc16487c882a3027c01c8e59075a379c0d283a91c9a12fc74084b7094e021402b8e19059a17dc12581510d06078c7174bff97fa308c3408c2097fb1c5c9608c1c85870b0c1668e0c97f71c4c38b8bfd17fe1a145fd4d13864e307e3218bb0981712ec7334039813e001c38a85a5013e12dc01c4c079ada4cb471740118d961b0c3898010807300e406b80df013e0b547378e3f1ada4cb43ad8e2e8073027c003871508d600e2541c715000e129c2d247d9835e02143ec467f80ae1c4c34d85ef0cfe39fa3d0c4bb097e39b201cc039180e1d663ad8e6e85ab12fc7404039813e00e438a800708d500e604f800717e600e46048dea8073064401c41d5800e087201ccc07059e06bc71781510072027c0d782cf010a015c05f876f10be1dfc0ea800700ae1c5470a851f0976367c3ac85a883ab0b3c02b81d5017d080e142828905a9075604780070e2a1c4c38b8283051247ec3b588650f820b3c71d824705a900e604782cf010a06bc02b80bf0ede217c3d287130e2e104c01c8e1725aa2a0c71e4039810a015c05f83c503aa3834047876d10ce1d143b588650f421d5c04280570e261c5c14182870512006c01581dd03ce37bc01c8253002a080c03880f30606110c21f8d7d1c36482470941d5811e015c38987170bee0a1c71f81dd072d0546047808500ae02fc04f80070e261c5c991932d05060a1c14481dd02a230240ea8e6498131c548fd41d58eda219c3a2876b10ca1d8404280571bfa359c01c81d482a3021402b80bf0eda219c3a2876b10ca1d8460480391816385c6ad83c502a1302e02b85f704821a0a604c76d10ce1d143b588650ec2021402b8dff1ab20f1401a815182a20262603c09f17e63a023edc76f10be1e9471a808f24fe38841c6879f000e015c38987170fb609040ef8287044e0084015831f064e050c6da4bf3800e227a531c32714c52d1e16082cb1c191d2e38c87130e952a0e143824703ba08a244fc71514c11f6607a832725e5055e74282c90962021400380570e2e02fc3b7885f0efe055c70e83a3063e0ce498c8db082af0b24258808500ae078c0ab85f70d06091c720409f813e39ea3d9c5f118351df670e8e850d961b0c38987171cd21854230c5f71835055e042800700ae1c5c1d683a31bd20c7c1d481a502ae393a0eac7d9013211840a8c1510029027e0ea809f0f661df444f80dd1cb21fec005489f83aa29ec04281b1013e1ecc3be8e810592015c05f876f10be1dfc00387171cb20e8c18f8339113b4c646d7477d86be3a04397877c8fc338542f88e1e8f671ecc3f0886981ba037c72c8e3f0ff70eb46f347e183aa29ec04281b1013e1ecc74082c900ae02fc3b7885f0f4a1c4c38a823b2386399c164800700ae1c5c70c8e5903c617dc1d1831f045d1ece0ea86c30e261c5411d91c30d96185404f871706be3a043978869183d09d613a8484813f1c4c38a823b2386075453d81b1010a001c36187170d9a027c74087b3264e053c71383a300161fec18f8339075a36842948dd701ea142c97592f302a6301c3458c088f671f840ea8e8104761fec3d982cd1c311ece38a871301221c5c143802f0906121c14182890d86470c365861514f606c404280570e3202fc3b588650ec21f646b68493265a02a435387b310024afc434d2e91c312006389867b0d024b040a98a428fc3))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc3b7831f251d305625380390fc6015c6038087017e1dbc42f877f1826190c70b88c51b59304e02b8db5118a3882603c4a70196015c16d8e0b1b42022419380bf1c6e4c22602c1b31b6a36b455fc6431b4123161938134912b37b40c68d708ee738d42fb8e0a872738d47058da10e5e0c9c5f441b79cb200e4003871d0e361c5438b88950ee61e2401c80070e2a1b0c38b86cd0196129c25c84bf097a02040db8dcb0fb639bc5908179011236bc29480ef0a1632d46028393157d06de01c84bf010212f425380cf01961e2400380570e2a1c5c0db8dc7010e0b1c5908179017e36ac077876f10be1dfc09a88c5064e385255fc39125e52ae61658e0a950717d46e747739cb21e2401c80070e3a1c6c38a87170ee622566e58805811a49840bc801f01f2201406947898072001c06e80d71bce35b40c68dca8ee700e425f8081097a129c06780cb0ee60b1c043800700ae1c5438b80bf0ede217c3bf8789118a372c3ed8b2102f222546d748c58072001c02b87150e2e371c59081791b5600ac0779276912b03bc34647898ee6021c1638039097e02042538057017e1db44338745097a12e406588951c321e247374895810e00e43f1800700ae1c5438b8dc71c2a39940bc81e308d203bc07c8015006e362a3b9c1910ee5201607380ed03411fee40287568ee7001c389877300221a5c0328d7d1c5d1dce3fd8039019612e425f84bd0ee606dc16d808105961e223fdc0d7180d1e2604484a70072015c05f876f10be1fe46e587db1bbe2c849528dae836f00e400387150e261c5c6e381b71c551dce01c80070e2a1c4c38b8dbb036e382a16dc039000e1c5438987171b9238b40dbd2a102f102060d981b71b622c846e640398102037c71f8039010203743fd421d9c223a0438a86cb0d861c4c30a8e550bee335a01cc08101ae037c71f8e59180e0d7c01c87150e2e254a0abc28d15fd02060ab808114f62a0c73d41578102055c0afc4a70e9502060ab80391826057c10e8e8100160b0c3c4808100ae019c38a86cb0d861c4c38b8a89157e2aec342826d0c8619ec55c92cb2386185210ec15f1826055c003871707461e2415e82db063e021470c83390e9636bc10e87db01ea06b473142db98261e2415e800702be1c5c1d1831f010a015c3898247245a1ea43d1882b10ca1dcc3e080bf05b606c434e87db0d2d1e260af8c130b2f001c38b83a3063e015c3898e2f011e49fc92082871c320a240ee8247057e49c20afce590b2e057c0ab803906be1c5c38a8c150e26304438c86a7112a3a022cbc1910b2d057e462808500ae304c0ab8597264e088405f876d10ce1ec43c481911cb2055c01c80850e2a1c5c1af88af02be057400780f302f609c4144828d051636446b68e030e96014406380aa9963023c05f876b10ca1f0438987170d06077410148c5835e39622cbc8c5182600e438a87171c32165c72c48c598261c4c38b8e191c5e3964165808f050606bc14488c49827055c71f4c0b86be0c9c5d54597848e165a040c25d048e020470748c5810a215602b8247245120f62fc88551079227639785f719b5225633d8c12905339042858da290071c543898ce119ba1a1466c42c385863a02385d1bd058a383233fc5ef2461165e1af8a8882af001c33f8157094e165c2318a7b1b0d165e25384af1b0d055e33f800702ae06bc6a88d5682af19fc9938085000e015c38b81570b2e0e8c18f83391006118c740870b1c5d200e04280571c5e0f04385c2c9017e1dbc42f877f00ae22722cbc1570cfe4c9c01c859708c639646f18e2f0d171c5438b88028b2f302c10e8e2f078239643e2846d8e2a1c5c1af872f18290f06740821d897a399a0abc67f264e00e4003871707820e8c1d4831f067211b41ca8e810e16165c10e8156872b001c38a87130d2e0e5472688951cfd11b61e0867f000e1c5c1d18339063e4c9c01c808500ae11b4740870b0b2e055c25b8e2f1cde0b24345459788261b0c36685890a52165a385c3c10cfe001c38b83a3067236ba345c0bf118a36a43b64597810a1c5438980f50a1632c465a868b25e511b620980850e2a1b0c38986cd097e1f6c2948e2f1b5e08ac07a850b196209bc97943c18e1639646ec808500ae19fc993870b078211b405f80390e2a1c5c2cb880386be30543978e808783015c389869b1c5e17bc72c83c11cfe0b1c22292b28e1719fc993808500ae1c2c3ed846d017e1db443388030cfe00e404281911cf612dc16a88c51cdd1f6e25f8e7a8e1719fc99380391c0d165e3b8884f105219fc99380390d761c5436187db0e5e165c2d7873b1bae338c1da870a9c0f1c5438b8e591bc238ba44ac2631129378e9938039000e1c542d287c58e2a1c4c38b8e691c623a148e1835f0f8a39c26ecc0071b0f1c542d28e7a918b0f14912415782ae38c2115c7150e2e08ac60a4779835e06c472d467f800e1b3c36187170cfe0e8c1d48341118a129c54680110a3e1de2546ce8114f612c496748c59c3219fc1d68d870cfe00e44628dd91d020ea40428a8c9bb3001c1d487150e261a5c1ca8e4d04962252546ca8d1c99231633f83ad118a361e0d28de6918b19fc4628e81075202147268e19151b001c38b83a3063e015c16680bf044f1dac3b7886510be1d5c3d28057049601b40028226918b001c33f871707460c7c1d483ad0072) (ReplayFast.packedGroup 6 0xd0206fc0df01ba002401c925d1b6d02f600480070e2a1b3c36187130e2e02f41d1831f19ba0234590926102f24b5c1a0817b005603bc1d482870e16354205ec0070e2a1c4c38b81b7011a05e4015828703aa02f401c87e300ae019c38b82271d020e5c25884ad25ee1a1c33e86892622091c548826d2595089e0ea84a7017a1d2a0eac1b703a71c5438b808d000e05e4077802b24c205ec590800900ae1c4c1d192d7050e0c7c6a88087017e1dac3b7886510be1e643bf81d1026a366a0dbc0bd007236fc6e48dbb036e129c25581d51b9906de12380391b920224004800700ae1c5c05f930f0ede36f442f87a525a60e8a05ec00900721f8c00380570d9e1b0c38b83a307520c7c1a0812f16424ab46e48dbb0112089c05f84a708ce0e5454640099cb206dc01c80070e2a002405e93270442074c235808083a71c4c38a91c31cce1c4c38a8091000e015c38b829f19ba05e42cc802d01de121425384b7060a074c05f430580ae1dbc42f877f1b5e1a3473d429f96423372101c4b90e9502f60048039017a020425b8d72817b06dc5a387130e2a00248e1845f007202f43b18dc71c2a037c59082471b0102f60db8009168e01cc38987152386024400386cf0d861c5c3668cdd164205e41a2802d090a12dc6d78e191d0239ec29483270e5e142c5e540738e261c548e18039000e015c25c80bd183a00b41e491ff1b8a36fc6e38dbb1b7a00ec21f80df048e01c43ab88650f462a0c954400980721f8c1828009264e0f045908c0500e639ba0a8c057196901ce1828009264e0f0438a8717011a001c0bc80f901de00ac0db8599164200e43f1839717ea015c0448073053e02fa039c0390fc64c9c03180570ede217c3bf80730c861dd498440738ed621943ab80571b2e00dc03682611d0d00260048305036e1e7c0398b2102a206cc6d74151836e0c14004879f00e6166459081511afa1d8a0a8c3050f3e06dc004807302a2080c14fc4ad1d01080e8c8828901121c5438b808d000e05e4077926102f616645908057017e1dac3b7886510be1d843ab877f04060e4c95580991ab601b414f89108727022442a420380ae368c4628e0c82a31c5438b808d000e05e40778b2119b2304a039c039000e37441e08dbf1b92371c6dd8089095a01cc0d980810a3e3662039c0df00ae02fc3b588650eae1f0412380df011e1c4c38b80730056080a039c065011e00e402b8bd300da36e4019803b03ce00c41e38dc480130c140db80390fc60e4c99383c1164216646028715000e2fd403980090b4901ce1e087150e2e0234003817901de2c842098deb00721f8c02b8151011202fc3b7885f0efe20a444a864300e604da44ac0570d1a38c2414cabf1b69054602b8e2d1b5a39c4043850b02a10e5e71e8e230c8639121c9c039072602040048d72872706dc182879f19ba1c5438b808d000e05e4077802b1642166460a85a5060a1e7c0db8cdd011a2c842cc87150e2e001c0bc802b01de30542098deb00ae20a405f876f10be1dfc6ab8305036e1e7c66e8b2110521c5438b808d000e05e407786cf0d860d142cc84131bd60e4c1cb919110ab0a2442a48298d9a1b0c20985290d9618540448e751b5a39c496a850b117d0e5e71e933b1b4620a404492f2872733740468b210b321c5438b800702f200ac0778c15082637ac02b8c070726225471e808703c64b541cb4c158e261c5c1438c149b03298c6d54d7d9c2e36b41238a629ae700e400387150b4a02022ccc00701ba037c94e8598980f0f142548089168e1c5438b808d000e05e40778b2100ae02fc3b5876d0ede2194433885f0eae1d143bf87a50836301c6abcd9f25de04da603c7150e2e0234003817901f203bc590805703c6005401b8d811ae6091c193922c88371c5438b808d000e05e407c8e231afe4be47054305860a06dc3a54305836e00e400380570e2a1c4c38b80cb019e129c25f84bd0f12020466e8b2102f200ac07780f9050e08841828e3b1cca36ac6c58089017e1dac3b7886510be1d5c3bf92f9026a1dd470a4305836e1c5c38980cb0e2a001c66e817900560a1c1108039097e02040678c07046a17bc18242218836088471143059cfe38bc7378e3f010e0c12603c7170e26032c38a8007036e33740bc802b050e03e40778b21007212fc0408789094e015c5a38c07010e02fc3b588650eae1e2470c8d9125f238fa0dbc1b71cb1304e02b8db51c6a38840d9832718261e0442787a7245a093c7434cd98e2a1c5c046800702f203bc59080390fc6015c04484ad0c86382c6d08327026a1e044278771017e037406b8dd7031a357244ac03901021c5438b808d000e05e40778b2100ae38d47428c13010e29ec3c0884f0ee2225405f41b7836e001c4028cdc912b037406b8894900b1c7438d87150e2e20121e0c03914b506de01c87e30e2a1c4c66c9327036e0f04717864325be39ba0dbc0cf036e337438a87170196001c0bc802b046a1b2c36184130c1535466d092eb1bad337601c8dca99b300e40048081019606dc00387150e261c5c3cf8cd91b962c840bc802b01de0a1c96f87891829002606580390fc6001c38a87130e2e0b5425b8dcb1cde05e4321802b0011336636181b70d96104c30a80390d9a3a046e58e191cf617dc590872f1b5e14a42858cc287271b0c36584130c2a38c43b98392996b)) (q (ReplayFast.packedGroup 6 0x38547058e1f06be190c3d941518d861b2c30a871d0e361c5438b8e211b6a39b41938e870bea2ebc5e7932f02a64cb40ce89fc80ff00240688011018a033406487130e2e05440aa807f012a0a1a16dc3451b5a0c9c5d78be517d20d7c33d8e2d0e922f9a16ac32705b60d7c6d0426b8e261c5c135835f183d0b0e00480d1002203243898717039205540a880df00ff01fc7184009801202d214fcdaf1d020754113c3271c3107560ea8beb0d0a19e45f740098012023c38b871301bf037c14341d58e2a1c4c5e78be508ca2ef206fc0eb01bd055636186cb0c2a001c38a8d351a9a3504448889d1a91053e5bf876481bf008404ac01b00e9002636586c30e261c5c004809514b606bc0d687791cae38447138e811b4e147c32186151caa08742fb81551835025606f8dc30366020404a8d9881bf06bc0d687791b4e025628f80bc80131d1c06f822714b6053c0ea8e590d9e1b0c1a280090e2a1c4c38b835f012a385c6d68e7500b6078c07a8327176a2ec439786851ce208bc25d85a90f52140c41587830279025636786c3068a0024209835f053e03ac16a835f0e2a1c4c38b88a111462eac5d884670aae20a4321846901ea388474287a103c616a428187d9027a1e043bf884f10be1d343da878b002a09c40ac8033012a0a240bd80ab1ae107560a7822714b61b0c00386cb0e261c5c30a82c31a7a395c7088e551d02017c07585f70c86075410e42c38d86089c3658615029e296c36780df068a1c5c1af82c31c2e36b473a92d5064e2eba161c14f044e296c36786c301be0d1416142db8e261c5c1938dab1b6a20a423042c386be0b0c16ac2d50eb6388216ac3271b5d0b0e36186cb0c2a1c4c38b8bb1175e190c71088691cd90a7e00387130e2e34d46968d131a99053e1138a5b0d9e1b0c06f83451c4e382c6d08e35064e09ac2098c090e2a38c40a7826f8e5e2f52135ce350d961b0c71586150ee61cac5f442279b96037c113826b00ca12f460486cf0d860d1438d8719047603ac069808b0942396438a87130e2e0d7c45188af116622b43a08465064e385a135c6cf0d860d1472c80bd00220d7c36686c30a5209bc1358e6e84df1c5438b8bab045638741938db084d7155c3ed423b8d9e1b0c1a280070e2a1c5c69a8d2d1a7a224460542278d9e1b0c1a280070e361c5438c87131a6e389c7168e0b1b42017c0758327044e12f4069808b1152229c25084651149089e6d087150d861b3405e8e2b0a5238c42858557178d037e71780df1cb2296c3ac8e80840705fc6b841d59836054c52192bd00e905461af87130e2e05443218c230e5e1df20a8c6c30d9618547368e850aae05420e9c75b1d09054638a871706be11b46b08c0e8223001c38a86cb0d861c4c38b8d351a7a350c6a6835f0c863044448851f0c2a11846a040df9b9638bc030800701be004428f81111a9203ac0698017000e35240308074822308ec2378061000e1c5438b88af01a603ac6a240df9c5e396473787db0aae1c5438b8de0816b001c6a2407f9c6a1b2c3618e2b0c2a1dcc6bb4073809201fa01cc04324ad002600482c7058a3842004cab91c4d001e38b8007001201cc01c83a3063e0ce405a8111075a21c406f84b71009044605a803903a6002205ac0090072001c38b83a3065a4c9c38e80b502220efc0c6926d02a200944968b3c82a300e400481110016001c05a808d00c6498438b871d07460cb41df81d901a612fc19c80731b4606d47204111816a002401c80070e2e0e8c19c831f264e0eb4402820305aa037a05ac0090072001c38b83a306724c9c0398871250e0f041d692828073002400387150e261c5c01c809119ba2c840bc802d090a12dc1d192d7063e037a01cc0070e2a1c4c38b8cdd011a05e401582870e2a1c5c66e808d000e05e400c802b1642054400480390fc607547408397040606349368025167a084c18180b50c860a346b440b58e2a1c5c046800702f203bc930817b0012223c0a88073016a35fc20d80370221080e03980390fc61ebc321923483ab00240038b210e2e0e8c96b831f17e6037e38a8717011a001c0bc80ef24c205ec590807301be4bac0da8de881bf366c0d58db0817b12fc0084073801202f43c4807301be074e101800a81bf002405e878900e6001c38b83a306720c7c99380910e2a0eb466e926102f2037c402817b01de12e46a882c91d0101ce05e8091000e1c54389871702a201cc0bc802d090a129c25c82c303a501ce05e81510e261c548e1803900ae1b2c3618dbb1b8e36fc12382bf00e63a0430a84b10bee37dc44b930e82a3002401c80070d9e1b0c38b83a307520d045908dca817b1e2400480bd000e1c5c1d18339264e05440ea8e3f057a165a0eac7150e2e3374046800702f203bc930817b0012223c1d1831f00721f8c38e871b075a35440d0826f04d6254c48680a9111a253a0a8c009017a001c38b83a3065a018c02b871d0e2a3374046926102f203bc06f83bf03b2034c2538151017e021c04482da82a30024003871707460c7c02b876b0ede219442f87570efe04d400480070e2e0e8c19c832d0072015c03392d91b464a5493a40df8e2a1c5c046800702f203bc015926102f600241d18339063e4c9c0318057075a20146a880c7094e021c93180bf02a2366a05ec0090d9e1b0c05e80df164216640dbd3330752) (q (ReplayFast.packedGroup 6 0x3b499380630e3a1b3c3618719029e0ae417280df0323006c00b8233046a0cfc980815f8376034a0a7c0632489037e076929281031c7404083ba817f079410b408181be002405f8007010234f206fc0df000e350c00480bf0101037e00480bf01be020638c86a30101037e99380071a9a1d6c69b40bf9cb239bc0048151029e4c9c3a3871301be12fc34b80b500c61aec365871905be00542f3819106be044405f815f1bce03646b6415f81d648da0a7c4a91ccd044638b805d112622c444c81fd1bf902fe16380eb035e018c05f8771109e1fb498e831f012a08ca06fce591cde002408880df01d64c9c031871d0e361b2c361815f033a053c209860b012a08d20afc0eb252d044600480b5264e1fd4138815102be09ac0884271894e12a4231426b81d6018c6f380d9246e35b20afc05d1ccd054625e9214822300543bc93270e8e1aec38a86cb0e321c5c05f876d10ce1ec42f38e7b1c5e380c2ab835f03c2303454481fd04e1020638e801501d64c9c031871905ca01fe91b82b88013044403f80090102296c00381511a5d020638a815e801301fc0888dc9011200246e18dbb168e370c0408dbf00b637346f980071a5e017c04f8db9047a09ac01c8d54845717bc6fb4111822239620afc1bf14c10446737800902be01fc088822b016a017c01c809f01d2017c047871d0e321c4c38b828284572d1c740822b1c3202d404f805f095a06bc042803900b635b4701823d04d508ae38c86a7037e001c36586c30e261c5c69c83972652017c07488b31842034c5698157897618520a8c0e900be023c3898717013e055c03a411180fe057c0048b47035e021400381111a86385c71e8e7100be027c02d8a7b1bfe08f413580391ad10446004807f02be04440a8821d0456001c4488d490e5e1c544d0428385760254142426b8522036c91441d38cf2336a0a8c151168e06bc04280071a9a3a1402f809f14f6074c01c8d7083a7382406d82910505054604780070e261c5c69c80e9013e05440abc01b00864bc41424151800e466469c41118222002438e807f02be1b3c3618719018a06ec0eb834503a6054404f82b3258904460af807f0d9e1b0c0ab8111068a08ac0a8411180fe057c004829f04d6044214fc0070585055e004807f053e001c0ab82c384d634da14fc00704d634e2141ce211c12016c11e922884df190c742423ba50201ea10ec08f0e3a1c64389871724d20a0a101c35f010a1ec43ad8271051a35c20afc15f00121c4c068875f0d2d057e38c871d00121c4c101808f0e2e0a0c14381e7057601fc072802100362d1c0d7808502be034c25e92af043a495c38b8713011e0a1c0f382830512001c69a8473260a32c433f82d6843b001c92b8d3884071c4c10180d10d2e00243af41d38012074c10e823a83a71c7438c82b70d9e1b0c1a280070e2a34dc7118e0b1c6236842ab832703a62bd2101c26f1cdd055e1af8009168e06bc042871d0e2a1c643898717056e055c101828d01b62bfc44c8b050aae119c70e80bf03c6499a0abc0070e2a1c5c44881571a4d09be00480b500fe227c135c21d0457010c8cd42278086017c92b421d8e3a1c5438c8717056e38bc1af82031c7e39ec146855715fd080e38e8719056e1c5438b8d5f1ade155c57f81d3967a027e023919a80ff1d74004cdcb0012396200ac0472389002673780090e364cb436786c3013e0d1403f86cb0e321284351860d053d002600486cf0d86027c1a2801482ab21b403d4151800e1c5469a8d2d1a9a22446a4832704dd053e38a8717029e0d7c0a887c508da281c1018dec82a31c4c38b8557073637a46b7864302fe282a0a7ce351aba375c6ed8e3081bf001c38e871b1a9a22446a48d3108da34dc996819d1bb6349a04fc009039201fc06487130e2e02d406f8e2f03a6155c345407f9cde002406887130d2e032438b87490d9e1b0c04f83450012005600a814f02a20d7c70c80c5019a001c03f8327246e34b203fc71b0e3201fc24d804f016a11448c94151818a033400392371a6d053e38d8719094238bc1af807f044e36ba04fc0090e26031406680c90e2e027c143801b00ea02d204fc009002a072406887130d3603140668e2f06be02d473d85570456109c03e407f8e2a1c4c38b8bb1175611945d44015810a00240d180d1255e00446f5879f00fe395c7088e811caa49cc1e285f7029e369c07a81510c86389c04f93231bf200fc00a874510ce1db43fb80bf254a03643ef41518d86384406880111d0239542fb80071a7a1b2c30a871d0e361c4c38b821d1836155c0a98e5b148606fc436819a829f384406880111d0239542fb86c30d96185438e871b0e2a04bc0dd8a791bba155c10e86431c4e027c996817f033a28a203fc6c30012034400886cb0c2a032436787130e2e01fc70b8e7525aa0b6c06880111cea4b5436186cb0c2a1c7438d871503760724738872f0ef6336c1af81531c5a291c996819c80ff002406880110f3e1b0c36586151bd64abc04281a301921c7438d86cf0e261c5c161834500fe06fc0a8815504d24c8c9968283050e067414481dd04d60b5470a8d9f1baa35946f783c501ea05fc01f80d9002a053c04c42d5864e36ac6cd8d9d1aa617dc06c8db304861a0a135c26b0fc24ba4135c7150e2e2ebc5e7815313f9055636186cb0c2a1c4c38b826b05aa) (ReplayFast.packedGroup 6 0xdda1b9c71706e50dbe38b836e88cf02348c04173811a05ca0b8c08d02e105de046817688c71c542bc443380ca10ca21ac065086910be032842e8023117c0084111811e0442230c00725f510de37891e288371b7c8d743c1879e46a21cdc04723250e5e0249196872b018c8bd4393800e35321b1c0071a910cb60038d46860b001c6a142db800e350216bc0071a7d0b560038d3a8587001c69c42ad800e34da14fc0071a690a0e0038d3284e3001c698426f800e34b2135c0071a5108ee0038d268457001c6974221800e34f2101c0071a950786156872681030a2404041d580c2494a0e9c5c9006106de332872683331f3c0c8c8510f79063633086aa82ab0e0c15941518cde1c9a09ac385033102e62a280b8817b138449d40b98de61c2204ad2e703a10206181821280ff019421b40758b4a169c268857680731e9442f87ea8023002436786c300222c840db401180120eb438e871b0e261c5c01c83a301a200449969241033a0b7c34b8e8123f201d40a88dca80eb002401c871707460344389801124820b7c34b91f91d021c540e980090e2e00e41d180d10e26004492082df0d2e3a0438e871b075a4cb40ce93230396071c1d48465010247e45fd81d500ea36ec6cc83251b8101d60a98074802300e403f8095017200241d487170746071c38a871317a202f4021921b242601e455d801123f2335c1128e18817b001c6968d3b064a34d205cc07f1b96002438b80390746071c0e583a90e261d042ab8e1d1c9e0c944a3409580fe372c004871700720e8c0e583a9075a1c7438d87150e26067404a80b902aa28aa05cc0090e2e0e8c0e581c7071a1c4c3a085571c3a393c05e832513fd02560038891031901fe0048039016a01fc021921b24ad004602180090e2e0e8c06880c924261c6c38c871300221a5c22882df017101fe004871700720e8c0e3807f0396068c06883a9075a1c4c04a8dbb1b6e37346de8a5b1aaa37041628df31b9e1a6c06c824d0455025601c871d0e3600241d6819d012a0ea438b83a3016a034438a8713026a190c740869705be0554503826d13c104d61018dd6817b1f1c0bf8d6e812b002438b83a30396071c1d4838d0e361c6423287410aae1f1c70e8e4f1ade0c940bf84a113f100e6004819124b602d40758039011e025408840758aae119470e8e4f1c0a08fc4e64039816a03ac00486c30d9e06441a081c724b60eb438e871b0d961c4c01c819d00ea04d428f80bd0c2a3a04940807b111607820a8c7150e260544110871302a629344008a4884431c4c38b8bfe83c3372c38e871b033a03ac38a87190e264a0403d8a2b149a20048d08a48826b1c7438d83ad033a03ac92d8713250204d403d888a82a3337c401868119ad04d61d68dcb11861c7438d819d01d6071c92d80890e2a1c4c940807b145622242ab8e1d1bd238c46b782c501b2498a01cc00924b600e203ac0090d861b3c0c88341038e0eb438e871b0e2a1b2c38c819d00ea147c05e86151d02296c3218e0b1bae3574715817f0bee28a423284a1142d01d66e5871d0e3600241d6819d016a03ac0c8925b0e2a01d409a81511bd104d638e871b033a03ac38a813502a3155c11d8886826b032c3898e3102a207846b7407580120eb46f38009016a1b0c36781910682071c92d80750269074e401867b03a504d6004819124b602d4075871d0e360eb40ce87150e321c5c101928100f6281c136813513c1080e38a8e0b1c4a35740bf89d1049a38ca03ac0eb01a6129c044855708ca38747188d6f00b60b1406c92c9006601d20f0c69702fe0b7c441888083230ea4004418d800e34c46e5871d0e361c54389819d1a4e05fc515417990ca1e1a09ac0150571020638d871909410026004808d0e2a1c5c04081b902f2007c00c92010169020638e80810775037e07881348103037c03180091642023438a86cf0d861c5c04081b902f200ac11983b5067d05461378e30829f00b420741118e261c5c14340df8e2a1c5c004808d010206e40bc8019003e03b459086cf0d860d1400380df00ea34f206fc7150e2e02340dc81790032007c076818d029a05d45908075000e1c6c38a87191a6a350c6968327127e119425089388173126c0574081801202d4075805f011a1c7438d87150e2e01d491b8019008a0d8a03fc05900b6367a004cdcb01720024040807f1c72001c69e80e9264e389c72b80630e3a1c6c38c809f00ea37e4159804500864af4024828b1b0a358c06f8e5280ff001c69e80e9264e018c38e871900fd02e604080b501d2053c1af8009264e09ac11081af00c61c7435d86cf0e321c5c1db809f00fa01d4159801b008a010c95e831b0172044418f931d0fd2219c0a88e3d1b1a35a459e818113b905463ad8e451c120784101411180c61aec36586c306b608dc38484530c1502e605a800900c60204074826b0e3a0edc03a92050086011400d807d08721c64993809f0566053c1af8221035e1d1c0a88235046604442f7831f06624a0c98e87eb0fde1fb442f882b109e1fe43c787b5246639bc0d787ff0956155c20c80b8829f09ac0048063264e02040038d3701d238b4711871d0e361c6404f80750566011402192bd009235fc6ae8b3d1c52037e25181810912277a03fc14f00fe03b403186cf0d860b9406f83b5032109ae004808101da018c05a9237076a)))) (q (q (ReplayFast.packedGroup 6 0x96c2e98a98876703b44fe81e504661be410b82e5042619a42dd8501075a0ecc17787c30dae0c6419f84ef032e4652505c04f015d281e5578aa307c62a520f9c1f303ea1b5a4ffc6d703ea46e24fec1e5046911c625483c5083e374c23849f98afa22224f0c04b01ce0a6c05749df83860dac0b849dd81da27460de80d2939b03b44a9c1bf01a5253e25e8434926b0a64496c1e704fd2446016839922fa049212ec25d1dfa092c85e425d84be091412e8eea921b18c43158c508c3f187c31286191891231639c873318b521062688840918716d42ed4769851a1da2460c05102511da604c8769260522fe0d680f502b122c698d8098826f03c40c081ad02b24cc409b48af80aa00c21ccc5c5058f1be436b4039858e078c193822f00720e62456c0c70d2d22a616e83830ce6028c15b414b838203fc0a548a78a26229625d843490e312d443848a3834e493c09d48a186d609fa44fc2ab113b039c05748998772065c3934897873a0bdc1b748958b0a02a40d048939126225453a862f1729225631c862b14dd224e5d08a730c662e4a448d0c50646401a446c5b30bad222e261852d09c9196e32d882e911313442b9412d81f205c2093c12d0032049a443c6d10a01220e2658484910319843934871879e10c2437c6c323c521ae39f8846908719a435542078b82081c2cb44119086123a203c407003a1042434c3c90811219e8f188658d8a165a430c70b060d217e36984f890bb19f4247485b8af6132c27d485985e246e242bc4cb08e50f2e36885970a0201541e5840890ab132427d485387021c9a428c38106311ee632e87b8909f0ffc27c48498b7a11aa422c57f1081210e32e8806908305a42b9483f87f2474241dc5c1006120d6262882310261392419c5c10b7e00c2416c4cb0a3d20ae1be87269053043c0c3482785be0eea40fc5bd0b2d207616f86a686cb0bac1b2481790420ea4352480d8d6e157a405c5b50c95157e262855e900b0dac5a04793891a19f43c940b7811602da401c019042520062be85708fff0f1c227842e8f4707443d180988ff7013c05647f988321fec02b475b80b2142c3ad91b302791d8601e805901b21fe406f92890ec11fe60c180988fef170c23547f58b36134428f47f3838203fc0b8456b8ad6119a3f7c055042e0854017811f081d1fb62e186968faf0c8c3eb47eb820a0bc40b847e98382050a3f3c0f90372062c0b847e3842a085c17983188f33198c3cc41d38b96074a3f0c5550b3d1f7e01680fb01fa01fc2fec5fd0c061b5a3eec7230d451f6e2c187268fb30f4c1e886d68fa70e2418b47c7a49208a23e2c2af08111f0e1d987268f830bbc18b47bf897601fa3dec061038e034a3dac02b02451ece1d787268f634c6c04d42778cca15da0bcc5bd0a01057e030815e81c30d7c163817901c21ec400782768f630d7c0d781588f5f0e7c06947a98396467a3d3c69101a51e9602a84088f47489c3cd47a1855e10323cfc67d09151e662de85768f2f19842bb45c9897610ba15ac2b50b9109ce01a80d704e51e5617583608f13178c3934787878e10223c0c02f08151dfe36c87268efb472c109415b826e4cc40ad477b878e01fa3bcc31f25e51dd62c087268caf49242e44351897a0f1c21842b58f4e195c1a842b1856a1c8c158477387ea19bc8ea85008d1b1a342f4406fa5fe01ba139c0990ed209ca157c3cd07961b5a0f0c2af03c11dc63ea87ca8edf01148cc476d8b061d8e1c2819c807f0afc11e80db007e0a443b14343808e466219dc33b0d920d0a116c22d0ed74ac420c476381061f0a3a8c05d0ea11d7604393168eb712ac95247598db2468a3abc051237d037e0d380de8e9b001c448407180a22cea02bc05700e101b602b806c80df015c0374159810a056204ec083013909ce043827282b702140ad441980ba106204cc0830131105e02e8416883f017420f441d80ba10720aec08502b908be02d822e8453016c114422d80b608b209ec059027904de02c81368273016409c413b80b204ea04dc083013509de043827688e3022423840b98db202e23a4c86110ad1d16430883e8e83218440e473f90c220ca387c86512691c363f987e68e171fcc3e947098fe61efa35dc7f30f2d1ade41688268d1b20b440f468b905a205a344c82d10191a1e41687948d072144424467f90a2210233ec8511015197e42888348bcb21ac2f2465d90d6211232dc86b1075196641588428caf213c3ee45ed90de1cfa2f5c85d0d6d17a642d86b68bcf216435b45e590a61ada2e4c05b1181166636c870e88fb024423e40b3811602ca057c08b015d165e36d85e686371b7c18d423380c608ca23fc09108fd120e04884828af31c4c32c423780c608da11ac063046908e60318238850f023c143427f811e09fa140c08f05010a16047828486e31c5c1b844fb8dba13ea2b9c7150ae515de389865c8aeb1c542ba45718e2a15da28fc7150ae110c60328430828701840a1414980c205220a5c061029501f602f807c815b022c05640ab811602aa058c08b0161051e0308146828b01840a245018db6179227fc6db0bd913f636d85e889f31b6c2f544e18dba140224dc6dd09f9121636e84f888e71b7427f446f8e26196a236c7130cbd11ae389865680f3017c03c43198dbe0c6218ec6df06390c5e36f831688d31b6438643778e2e) (ReplayFast.packedGroup 6 0x35846a8490d8c3224326a3c1bf0b4d272e33586aa908315fc6e5481f8af636f20f7c1ef1b691fa60e289ca813700f404d47798b0a351a3a6c61711191d1e2bf88408b5303fc3f442bf8cd2207a06fc05901bd033638a871702ee00b4389925f01a22ff40e1800880c31c5c0108713050e007c06691ff0e8e018402f826f045603d403282db00461c540678bfd060a12a46ad8063053e0afc3a683630b52140c0d6800925ae4b743bc83a290630bc441848498cc621225d7c387175d15ae0e2856a9ba319b4330866b1b9e374406380b1015e372400e84829ba319b4330866b1b9e120423f8dc9003a02ca6e7cdc5015e373600d8280800b17dc0024dcb82d215d26e4c7230e42371e0b485730daa46e2042c085010e0d926e2c0c7050200bc23f4dc38976144c3ff4dc1852a123c384880e9b7f080414a4dbd82d227926ddc48514f71b1c8f1483186f60dba3d5c61d14f5099e133888d10621eaa6dbc02b003208626dac32b046d36ce36986109b6316f433185969b5f011c990422985e20dec1b84005800a08a26d6c4bf2629307e0f18c1e9b5701440954da9a24e44d432190f69b030f9c46148e191c2237c29e88f0942f360450b90329b4318b46d046378c5a188431b8d04989f313c62a867918ad313e340867b189d369e37c85bb0c1535768e08d4b9aba352a6d1cda1189618e454c4da18c7618dc5674a9387ce0f945494d9f98aa0f8c63d4d738c2e18b43158c528c3f312c30f8c46916300d4458409581ea05fc06c80949a67079c10b49e5899615ca4edc5c7006127560f682809163035c458806c8faf34cc1238d72812b069c04a87d6939712dc2b685a490bf0e1c42f49c99392272c4ed81ff13c9272e0fd81fd13e127264e489d50402272a6cec1e5046d366e03e920b018e0074217478f8bee1e3a6ccc58108e5365e26284e29b2315542d04d8d842613e26c5c03d1b0f060c3d1c0d90f45361621f914a9b03060c0be8f569aff44cc892864321e935f689f844b22ad35de2be84a09ae70904841409b8306036404d4d71a3c61b1c27d4d6f8a021b442394d6d80ca018c37b8610917b0afc6b6474d8b12033c066806500c2017c011801f0d9a1b0c38a826f183a47fc294850b0e9a22f26b6c2c51ddd35a63348bf29acb0dfc0b94d6390321c2c1874bd3a6362f4a6a8cd51228211348a14d51889235426b0c43f088a110c8a74d5f95fe17726aec443088a45aa6a9cd531e2d356e02f8d5b0585094612882ac9ab7033c031805f004630746abc0110609355678e84891d31354e788843d1e513546225915a9a9b232439988cc9a97454c22691568f5b0c3c11287cf0f5a099a6a4c43d1e1d34b62dd859694c734b477546138596298a307c6130d8a183a6a3c673015212926a2c0cf00461fe26a1cd431d3e3a240bf8e9c9a87350c74681811d6d350e0c1817d1d151fe6335866108fd001600980050ff135063e683069a7f19a42804d3d8b66175269dc38305be0efa69cc6f506ae208269bc6710e4d34d62848ffa9a6741cc12990b69a6308f41208ef89a5f0ba40ff85b3111a1bb492147ed8c221fb430945f190fa43ac86e85f121d921f643e915d0be6457a43ec5f50bee45d243bc8770e6e21f2696c23d1df922561c588949a5309247634d2786f20eea689c57f0e4d337683a824f1d99217e338820d10be0c5a66cc2411e49335e2dd86108d1b1bac34691f4996b46643a8c01b0465195632986550c1508a63a882288f6f15fc0d0478f859a08a23c6c5830909038e02180e28ed301249174767803a008c014802f22fa126a218d1ad08611d7625e843082b3031c34d4099879211f2007c1f10465000e1af828d01320564001800f0ed102663c7878d0f6e1d9c3ae8005013132c605580af18a30dfc8c24769857a1da2611c1ad01ea04f21d8c3ab07620dba610c3d70dad307e162822e9837014c205840f09ea116a3fac57d08ea1fd20adc1ad01ea05f40ad40e381c601e2327c4b90c9e0f5c23f4c158d061912609c6831049304632e87ca912f05141a2486386f2225a382c7cb0e16179443185d10e09303e49488e9021e25ea606cfbb1f7e14247ce4c0b9216025c46d4c098e2e0de43934c078df61b5a602c04524152ffe2a383f28d5f16d42ea46ad8d5a1abc54a487189a2147c438852897f706f46d244df8d62137c2ed4bf58e461c840ce819b009602ba5f9c5bb0a012fae30d85b30baa122c5f3c689106d21a62cb850100aa21a25f2c2f502320c6a5eac58d0ab12f4633c85b90c892f3e1c5867301520ada5e3c3eb07fa00c20a7c019029d2ef602780b2976b0d3411290c8976316d4430c5d710c220e25d7c08b011e19c410682b88f8f1f1c02b4bab864641ba5d4c381062d28ae2a28a2a97271bc4410470fa222407c19290ce8bdb1c3c2f64b7f85ca0efa5a3c6f310412d0634585e8967b19a43934b3b8b0a1282582cfb11f4a05fc79b4aff8cbe1f3a57ac2e906112b4e7d6817f1e612afe1d183ba957716d42eb4ab98b6a09b4323487f90f21cdc43f4aaf8a862a8e37991e295130244046857b15112a562728a9186122a3638588189513132c2b847e58d061f92541c65f0ba929ee0fe888c94f3030417248538dbe214a539c68b09c9156e2c6855a94b7024404684d10ae128ae37984689453060c0be8f54942f06047b045d38896)) (q (ReplayFast.packedGroup 6 0x25c42e87ce98db31b439b8c7e96870de438b877f18122d0c7108c7c99d72d146758bec80bb043c134869d08be01742b38e1f0bda202c423884b0f9a1a246bd83e7091535ee6a78737177633ac5874d4f96222f04675c20118d30ba418648c798e21cdc64145ed8122117c0c285ed0e6e231c59680971e821cb43948f391e8a0e7c3c9c4b901a517b66768b39012e3d042d78793031106ae688873719d50616634873718ed01761348c091c461afc6c48d7b1b26353c405857300ba12bc041884d029a0dac35d81851b0616bc06c81ab0e5a0b2c2f64e2386f21c5c3bf8c09166e31d4710c0971a9d387670e87318e622e7a70ec45f1706202c425868916c20f9c247809715d72bc439b8aea96c32dac39b8b6097072e5c39b8b8294ab09a422f8a551c3a26fa70fc37905ee0e741b84e1d84d21cec3998ced1016211c39f8b3518e62bb61008d8094ab391c52a873316d62e5c574c09707ce10444054a5595da2ba41f3880b108e1cfc357863314a9386e1bf81691c3304a40cf4e1780560a0270ac689091d38166e68e05005e381e1eb83c91b19381623f81f523591dc6194877115e937ce41b88390e161a2c6f5c30d0d6a139a6f1c6770d45372e6c08be7091d32b66e58c958e6e1cec6544ba59a461cdc67c4a538baa1c042744a3794a61cdc51b4b8b974a1cdc5c5416f89b205bc2b944df89be138a612c3e7239d306638b82f7073122a61e784b508fd1936405864d172d125622b804908b5029e00f8495003e15f441586db014d12561be871705be0acc15b8165092a07845fe86c1005a0dd41b781c302e5029e2be847506fa1c5c04891b705be22a435f82b3056e15cc053816d01a6008410c48278706209a415c7171055305e0638de2959718f43128aca94a302448be848509f60f2408b8030946b1a146e9480d8b261562386c59119590d9600e83c906c911de423873f0d5d0d96239827981f2048a00fc01f04f216141c580a906ca381470391fd08ee067a1b2c38b0b0a1c5c39386d91be6384a13ccc9517a209e464a826908be2e244518de9101a2384405884d0e1a28d439a8c1919a60d9451c4a35982e28d4667836582a60d92406c7370e7a29446708c251a1e054c406880a992b37ac13cc279186e2f465e887350e6e32525e8cca70e7a326213cc27906fa1c5c1348c3717122f44709ce0b1c231ce439a8e0f8e6633f239cce0b19fe1ce46804e0b8e6e1cf439d8d2497a3228c8e1845f0efe12447068bd10e6a333c51a84c5021e382c272852b0a4632ec297845718812f4622f91c31bba228c7068cd3147213140878bd1108e1f3440984e50a5647c45ef8af506922b225e8ccff17a2328c67a45238de6470c8f885210a46134c26a8bfd01a2050a706c7371a431cf44e248a391462e8e39b873d1a412e265d18b890e6a2e325d1c7370e7a2e8a705c81510221a0c8f286491c131ca42ac447788ee04a2703c02b050d38160688de29c071a0c4054dfd803a0862067c4c30e91008e01180ce9bf3134c0184df39be620726fbc14d0abd37ce25c8bfd07921de2067c0cf17f937be37985209bd737ac3514ded8d1620da6f5c4b91bc537a60fa82869bcb0f5c1e48500901b203442541f583ea079c2cb4de3850e00bc5fe4de187ea2fca6efd17923ce222a6eec4b90d2d20d629c883517a9376e6098bd49ba7164c6e94ca39a72376264ecc9d19453766119860e9baf1bcc2a285209bab1bc43054dd3882a457a64ec6811939369633d868519e1327e33d8685193d363e08788f297ab13145ea4d6b898a157c8f384e299d333a42ea4d638b2632e26b0d19908b134ae35c8726986f0b7c355489383720eea0b2c4b90d4d007e00f8c371a5602a41c58475012205940eb889282cb34ac054838b0afa05940ce4d2b80420a1a0b2c38b02ca224e14380d303ce224a67bc36523da4862674c86b0c9530de2be8169231a15ca5d0c679194119362dc86850c99293e0f384f8803f007c2be85730d7e15f438a91b6949701542524a3d86962bd2510c3f508b1287e7e88fd90e5e3f5a508c2e913bf1d2442349cf8372034a28cc5190e6a1ce45d248e199da1cd467448b18db246da451ccfb0e6a33da449c2dd05751d9602c88a28c73043c47340339ac613a200fc033003d0a6e379854a803f024423a829b003e15f438a829b0fe60e0c39386d90d821ae4143802103da36941a281b906b60ee228ccba30e662e8223bc01b050d0a6e0628287005605c2086c5390a7614b461b40a38a7214b44b0409d8a6a25da019c0a30afa11d423b87150122117c1be816f04f21c9c43b89df006200cc06a86db0db209a42438289094a0f6c029805500920fdc15d80ed05c21a5c73e88931ad602743b291b11b1e043414d89cf144218e450f429b83063792086c6d91cfa1af435c810f021a0a6c51e85b51422192c306860b108e08cc217873f063e140c28c85db027207fc4588d2a8a331b6428c88e11ced28f636d86d91b4628fa508c90d1ae6293a14dc6db0db228f450886311495028e23a829b0546028c0488d609b97325c3998c989ac3007c6b04dbd8e6628e26dac7331719277e0b680d2803f277c0e1801f01a535861dd81b903b5000e160800299631c5c6584d5b81d201f25dac62717692fae1f18bea807306cc01c475b836a1d6a3efc4bd0fbd35262228d489aa3) (q (ReplayFast.packedGroup 6 0x33a24f5c66b0cda2c3a3a8c6690cda4772208c05d0cda19ac3268c7d08be01743368dd10cd219ac454864d13ea10444f989f113d60f9c2da831f012e123c40488070e7e19746c0864503fa19dc3078a770e523e3c1e48751081d27c618f8b6313e2025c10a8a6f024e303c7988f4304b609541218e891e6a3ccc1718cb493e719a43368a3713d629544fb89f3148329d4423873f148129561f38097091e2024403873f0cba36040fe8a7714ea29c24f5c66b16c110464fa805d0cda19ac326866908be104452a8b4b169e27ac1f38097091e202439f8d8103fa29a252ac05d0cda1c840b78d450e3e192637c87170122387c431856f1b9a07cc60c8030882327d402e866d0cd61934334845f0c922d2c5a78b5116a627ac1f3841114e927d602e866d15d5193639082951b91192602e866d08be0bdc3268e1f10c60e740b4826913aa1924423884b0e7e1a2451b8a5513ea2e743998b9a94ab1bd41ab833c93eb16e452a83e70baa123c30c809713e929563358b6b0e662da251bc6691705193633586691c3e218c0b482690c9a2d945c78ae913e5104604b84108c9b1a143268b6b172e27dc42583e7012e3852435c66b115219b430789d510c520ee2da82010c8a21ac35f416d89fe165c201883a80bb05b402e857d0e2e373c656449385d20c1a050caff061d00861bf857d02de11d40b4885d0ae61b4436a91c906e213e4249840305020674050802117f526fe36991c882db01742be816d0db630220b6c05d0afa05b452a88290f7317b451b46bf8b6a230c1ed84a50d461aac049867705a219143dc82968143028470c416d80ba15f40b689bf10522e920b6cc3700ba36d46f1857d08ea0244414857d18121afc2b9816d1c3a1cdc4648e169c3b235470bd1db139538166e3830e9bc7043c22f87330e7633b42da8b3504021a8c33b8645108e1f3439f830f0e06175a6ebc26910c536d65a1857d10522e2a6c9cb8d0d0a2e125f3c48f17ce176a60ac3e7012e203a50ec30d0cee30543e747bb908e1f3418646b983f62b0202ec05d10ba1ae450e86b90f761c226c1c52b08ad1eee61b8db50d72017461b871708be360c6c9873710c60de464785b51b82080462f8097195a1dfc2b38bc323720ba43648dcb0f76211c14b864505a219dc3534dcb8f9a0c1c6e3c3471041364e4c286b980ba217435c8d931b1136f629584369b2730dc6da8c3700ba217435c8c7d08be31a450a8a2f0b6a08046c0882f0cba31e66f1864498eb1ca43224c6993d21cdc4f1485d8afe0dfc6e346b9986e36d461b805d0d721cc4087845f18da2d1404b885d0e6e218c673820107ce123c4048bdb0f9a31a242ec10f1a160f9c431885c968b2d1439b8b3098430f5461046b9986e36d435c4b3396921cdc5994a659a5a183c6d3920e902f07e469646b9902e043c02e88a9186e117c6de8a651c0a1cdc35c87250aca159c1b991b9071a0b9c36486d305ee31d404b8dcb17ae1ba463c83090f9e1f2c34187d514ea0ca4672821f0c2131e61a48ac098eb1cdc6388185177635ec2da82010dd21f3c3e585e50cbe130c4618c6307ca375c61346b9986e017440b8e0514ca117c6de810f0e2e1ae404b8dcb06f21dfc0d546b980ba22a438b845f18ea16d4100886306f230243bf86b90d7a2efc174830d0f9e1a0c53a86451b2631e263ac7171b9e31d2702ca6508be30dc02e88171b7a043c4548e050e4a15942b391b905ce0bdc70b80971b962f8c70d83090f9e123633e848c9c370d245684e17990631dc6398d4f04021f3c3e8865f0d16230c44583e518ca375c6164e0594ca117c61b805d102e36f470280971b9620a46884e059052320a532c45f186e017440b810f161e2994392856723720b9c17b8e050e6e2cb457b8e0706121f3c32f8d8114bb07fc52e4e0786922972702cb3915fa0f9c7028b378692299a532cc3700ba205c22f8dbd161e043c38b8b3707ce218c1bc877f15f60ba45328e0586121e7c3e74a658692299259bc717166e373e1bc877e90531b64604480f821e123c404880f10261aec2738829098205342b94b0f96221cdc5874dbd821e1cec3998a531b7a025c6768dcb84020f9c6e54dbd98ee218c2da82011a9e1f3c32f8aa98bae18cc5544a538e66043c59c8b1110c616d41f38afd147a1f3c3e8865f0d16294a40bcc37102e36d6577847f172b12e43514aef805e00747034a758b721a14322481780ba30dc22f8b4314ea1c942b3837323721b245c58b8316c216d41f38aeb012e123c403865d0c8a19dc40b4a75968630dc38b845f06f21dfc5ca8b6915de0f9c04b848f10121cfc6c081fd14e9364e33b860a96871cec6da42959c2e37346e78e1a80bb017414a8b43143b288c39b8a1c852b017461b8e171c0a364c14a8709994a1cdc649429584d2117c6de880b109a1c246e08201052a025c630873718bd370658c8737162936f664d8737191d364e02e8d8396e61cdc5b6405d986e385c702826908be01745a18d831b132934519c7371465360e5a18a2f1016211c39f8a15148327246c04a1594361cdc50a4a2f94821cdc5174c7d93ee1cdc4f74b438afe29560b48c090d7e15ca2f6c73b1b79017661b8e171c0a37346e78dc513aa09a4454845f02f604ac52a8e1d021e01745a185670bda387c63683e710ba1cdc5988201012e370242ecb4519d6) (ReplayFast.packedGroup 6 0xbc140801d0cd2086c1e480c71ba2117c257848d0e6e1b944ea8d610bce08043dd83e7213a1ca484c47bb98d6309c34283e521391b9639b8cc919ca275426285b90dca29d45088bd6891b1234417873717062bac5b08d9307ce360487d828f1f2512be335848307ae120425c91c31baa19b4017801d0cd2086c1e480c708be12bc4da8d610cb208044ba83e7212912be6b0834e8257342400f866d00ba19ac241802f050219a425781650e661cdc43181ab118e2ccc6688bdd0b6a0f9c10084c505d21ba4095471f84661852257c483005e0a0400e821b079205940538863095e320c5a483e704024252257c5b50e762cd46698c7317be080426283e705d21b8c095d2431185029e4fa8d10803f017400f80a70db204ac38f84af14651c7e36c8a4d095f197425746bf97222d9c5cc8beb16b51ab66858c7f1a2e2fac62b463f8b82293a053cd09003f007c36c812b00ba117c31f865d014e1c7c51785b50d5a1a8c33b8645108e212c3e688130d6e1afc39b89e3040227544fd89d305d21cc61a483068d7f28e451686bf22f202e451346bf947228b450984c50a720f9427146ad93de27dc4f68ddb18f1197638b8c508cb32c3459f8beb162119362c280a6891b479432e848c869f2e5c5b58b9d17d62d7200fc12b00ba0d3c36d801f15de120c60485850f710d3e095805d003e1ee41bf84af0b0a1c5c39384af02ca117c32686770d4e08541a78b3303560804700434f8e2e1c9c048845f0e661cec6768cd315922cd4100834f0d7e37d441783a923ca37dc8ef464d8c9a2ccc41d81aa8c9b1ccc39d8ced10762cd20b2cb431715007e16f805d02ca007c24045ab80aa1032291c8090915007e053801f179d04ae02e86590e3e1964095805d0c9a27542d5873708322e1c0878523199a2f6c10084c505d22b1418687cf0fa2197c34587ab09ca36f467745ab88be337c6858b9f098a043c67587cb0fa24794345855909ca16ac67d464d8256394409589588a47117c5938b311bbe20d458f85231615151601782808a471514291412b80ba196438f805d0cb21cc432686ad0e6e043c0bd91c308be203c4ea85e7042a1eec2da8201107213143518677097219145fe8847109600b400e87cd10261adc095830d1c0a13942ac8fbb05d21bcc2828bc890732f3435182e914391eee6648ac1098a07ec5eb82e90f760c3421b87d10a5629ca2f3c737164a2bdc59684c505d21ba42da85e70e921a0c4118e090c89203e39b810f166606ac66885b5040213144f583db07ca310c35186770c8a211c4098d8309c91ab602e817b0cb21cc4326810f101e2754356883904021a8c25c8bfd005e00b400e821b02563ef241cc45f19da33545f18ddf098a0ba466085230a56386c54a46ad88be2cac59a8b3915fa13146ef85b505d22c8c291852b166e13943568b40901f470c59981ab040227ac1ed83e518ba1a8c355845909720b8c5fe880b803a46623fec09703111cc6326805d0cb2378c38fcaef172a2ff232cc17b00ba029c24084b9103919360bd805d168618fc05386a30e2e117c33b84b917fa0f541eb8aef170616d4322884710961adc5c586d913aa24cc39b8b4d16f61ba426285590e92164c1738b770de61b5a31fc05d095f2e54240448d94ea2df45ea8b8484d309a43e7405d80ba10464c2873712f109a60c88683052e191416886770d51033e134880a80bb0174335866d08be19340678d890cd61c843988411091a3054636448d8cd2342c20cc73719cd10463368b44819f0174336866b0c9a104438f89e7019e08041f38d81106e20e4345870b1bd6363c39b8638819f0174336866b0c9a19a40678a2e87bf2a4427440cf93ce104438f805d0cda19ac32688a91ba21c8434e845f021e025c40783df07c212343998737142a275406785ef024e3cec7a08f43095e106431f86590ff9033e3348bd719ca30fc17486e90b7229d405c8847019e32da3ddcbd70f76339250ac6690355123602e872108221c7c4f3845f012e203c1f0810f0cd2313450a8d11017233b4660888b091a205250ac05d0cd227d639d8cec93cf0174336866b0c9a2854208871f00ba19b4335864d0cd2117c08789e7030a16d410089f5146e1bc470282150f9e049c3418c751f8128de39988c693eb19ac33689f513aa28da3ddc2e90f7629d251bc73718d635ec6088a7493eb1ccc33588c693cf043c33586690cda31dc10089e7190627ac1f28c2d017231cc632888b103227543858d4e93d7043c6f988c293cf16d422f8aa90ea320bc41c865d0e16202c6eb8d4e8e3f0174336866b0c9a31a43a889eb07ce16d402e866d0cd6193420889e708be043c38f873313e227d442381270c8a19dc394872b23d23f6a4f8c66d16651c7e4f5845f00ba1c843a883e70822043c336866b0c9a279c0b786691a8a1c7c3248afd13e22d2421b852b166e27cc01949f1821e294c51e82691c061f3a4f5c9eb00b91d463a8805c93cf19a4336845f0ea227ac4f889e7148227a24f8c66d08be043c4f887330e6e2ccc51b882f0cba29d45974a3787ce19b46c081ff13ea211c53a8a5e93eb1f3440984e909ce14ac35a8711068e0c224f8c10f0cd619a4336845f167e27c45a489d515fa27d441c870b166e2bd24facd8113e707fc53349d585ee218c1ce86f506ae275419e49f187ce16d4529861904d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfc36d871700461c3441b8b3d0e7120de011870d0b060dfc36d87170e6a1cdc39987270cd233f2386c59f0b06192420283f10b3e13242c191a710ee150c27d8117030a00c48d680c90b49061636d871705fa170436b40238046160c1bf86db0e2e11dc3938669114620dc39c88390e1a1cf446988d119c232040c2883a8e1b0fe438648398e72160c32488390e1a1cf46708c8110773314232858b22c51c366398cd308ca1c3241cc5471b751c3667f8c450e1a2b2241bc6db06fe1c5c2c187270cd21cd43a8c73713511d16641846509151c3631d91648e0b449488c84891f0d1b960ec83ba8d1319a43bf439d8d8e13ac8f142f7873a0bdc44b443183f60c1a0c2c40507f20fc42c186db0e2e13240c2854310aa045c21886f300620bf436b44318b8216ec21846878a0226fc27f465989821212324c4c90a86121231fc6110c1a0a5625e842e80470dfc0488023096e1fa42d282698396477a011c02323860c0c2c1801f04d211dc14a8481090612e4017801d14a214ac31f8e0b0e6e1cf40c28ca30a8e33845f78cc51a36192462d463f935a1cd43998ccf19fa06146518547197636946788dd3188115163378de088ef1b6c337865c869f46ac109429590c60a542a28482852b0ffc337863f10c500862bf885d052a19bc0104269803e228a0c3c3c9090506162648476803f007c053c9a70e6e270200fc01f030a1d1424084b9014e1c8435140a7830a007c0538745090612048e183d508ee0f5c37284b91baa1eec1e4801d005e1b7422f8c09090a19b4295854704361a1c1a785b508e6042c1348737030e196441188470c8a29d43948ccb22ee32e232cc2e90f9a1ab418482011c0d09a632c820112da09a46cf909484d316d45f5861b04d11a1e5c186870e6e1a22346c58b17951a2661f8cb719ca28d4664468799aa33046838c4d17c633b4324c58b098e16e4174868c86cb16343864185803e15ec40f80a7099615cc1b286dd0e0a22a423f84b9181206146ea860f10d6171c1194185803e132c2bd8573014e1c144548477103e0d9423f84b90f7620dc36e8c090cda053422f81850c920d3e1a78737109519262bd84cb0c921cdc41c883b134a29d43448b070d0e2c6a324c6590c92286c5238beb142519262da864912e906160c28a2f136a1cdc59686890ea1212e5ac8b850d0e2dda41dca2514621a1c506483998c631ac3438c26906f151c42d845b250a1aa23a8cced14ea33922a0c20114b911de2a18dee830f2f645e48687176d029e0b281870e0a120425c8419030e1c1424183d5003a00bc24084b9014e008c8e1801f08be11dc14087510b0629440d588c71666218c10088351bb216d441b87371a3a2fc45f582e918ba1ab42a0882322f2331a41bc5b517ba193417486ad108d20d6668873719c51d460c387050906007423b802f0436120406380af014e06ac46387b91666025c1008f668e3f00b400e81228e131be42e386d6814f029c0b247058e8a007a173c2812371029e0c3801f0e8a120c017848109721064140886307920f5400e86bf00460b9c2c18a5108e614ac08587330e76029c6398cd3166a2f7c10082e906961b8c183880f07c61c1462284c70a8232fa173c7450d7e120425c8419090600bc14083d7005a03441bc91c302e6387c8dc82e70d921c7c399873b014e33d459a8bdf0b6a186410087088e8b1b74335858118111c261a588608dcf111c220913e895f164c65b418782ca007c40f87b9030e007c25786dd0af627c460444af803e061c2bd86dd181219b46e886690cd6132c2b989c70dce16d4454814d08be080446380970d1229d432287370cee1ca46798f6b095e086c0f2860e8d5b1f3439f830d0d5a176a373c57b0dba28546044689909a212c35d86890e111a1e37385b50d0a29d420a861b108e1d142fc418782ca007c0c3881f0bd9061e00f8733030d192604b820117ce0f8c4b642698ea2175a0c3c4cb0af615cc36e8c090cd619a46a2866d029a05bc22f80a70b6a061c324873b18e62cd45ef809704020ba41a58269060d061e2da86dd181219ac336873b18e62cd467a8097040218645f3888d07b620dc23986870216061a415c0530815207637b86d6901f02844614709812e123c0c386ad87b6042c239464d9a0229d467944af8af6132c02ec05500a211ca00fc01f00ba1c2223bc66915dd017625784770cd6017401191c30122193435184b917fa00bc1eb86ac8c9b19ac35184b90d3512be23b866b095e1b64326882a88ef12bc00f805d2386117c2408483018e12e4017801d07aa0f5c1e48dd50dca08dc3dd8d610832086c23b881d0e6e324453a88470e7e203a40ecc9b18c22c645e28c3119422ac41f18201044a41c2407cc8f162a1eac556447796de2dc423b861b16ad1eee33486a28dcb1b6438b82f70dea1b5a23bcb7316de2d7c5b88b5714ea0f8c23b463f8c7e0a0235fc6690902120c25c881d15dd1ab614088630d560b8c11986ad0d921842356c37901a60a041cf836e895f007c656448d8cbe1eaa20cc66d0d4504ae3648820803f007c336805d0cd61204241802f003a19a410d83c907ae12e406391c308be04ac6ea848d095e1ab420c8c6d0e6e27541f38b3119de08dc1009071213a17dc84846ad9ac21afa257cd610d59123602e801f0cd6120c1eb84810972470c0958dd50cda) (ReplayFast.packedGroup 6 0x1314272881510221a0c8f283090e6a16c22aec37f13d616bc2ae87210d0e165c1fe877c8abb0dfc2d788d505ce157409548d5803600ac464455d86fe0b9c17f855d07560a041b9474599a61cd466745af85e20d644f7455d833606740258128804311dc01186db06fe1cdc3a28093004223545e88dc1191a31846528b730cd2302435f867d08ca27540a6818f178a0ba4558834903f60c1c3e591e50e72157405c85af186220dc8308629194123563a284770042024c39b802311aa26844f8c9c112ea28744b649ed8e6e2d845cf8a1d16b923564ea873708ee0dfc05c8e0d0cfa053446a89ed10461ce44e049ed8e6e1f34499894d05d227b41a4890693db0c1c48e81fb120d235639b89a0918f1cdc4e248bb8a02015410947458e6e008c3a28bd1195a22ec17e88cc8e8b27b439e873b0e6e11dc4f888c71a4a20d446a82fd0e8927c64f682f10e7a1cdc23b802306fe1c5c1ac88cd062e0c6405c91c90216064c3448c81198a33845d184651bbd27b623b8228908327b44af452f8a5e258a114c37f05e205a48e4841b237208a436d88409197031c2d3402180460084049837f02d227ac2bf86db0e2e27c437984d10b361b5c2b882ff119527c62bf871706fe1dfc0b482690b4e032c06384b723be2fd42b883ab11af1b1c41048418afe05a438b839f075630245fa80c71b8a01d4420486b8cd227c2412c103028d0bf61bf82f10f12233c435866905fa34fc2cb81672649193623283e1142235ac412853d01861a0c46b864c93df472418b48d78b761b6c37b8d6d0dae134c46b452f8a5e26224f6c53312ed235e204918f09f9233e08d8211063523361ac829b90420a6c38848cb88fe0074464c1290abd10c61748430906f19a43788d6913de34b2398c2e903f61cc240bc55f009e067a3cfcbc70a011ce69868c651422322233ec9eb0cd21a1c33e85968b63333c6378cf108ca29d22adc67919e90d2e0f28610861331cc5088cd28127024c709857f06fe1c5c32441f5896e11fa010c1690afe00842ba409382ca024c41a87330e76334a049c4770612024c0fa42fd8cd227c434382fd05fe2f1a0fac02306fe32b468488c7098a11941a587371c16235446b866913da2fc417485b107b60ff41f581f510aa46e40a6855b0dc71e7c41245b18cd235a44fa86ed1a390d2e68488c708ca008c65684c506fe232c4648d010e6a33f433489ed17ba0ba4374883713ea34b41fe83eb03f207d442a91b9029a2b1c50a83491a82208a049c73b0e66008c23b830906fe32b46848739119a233c59a8c73098a19a435f846513da2f7c17486e3069627d41ed83fd07d6024c403885503ea14c438085b10b720dbc65f91270b2e33d454586f7102d27d63438501029a16c48f0918293db07d443149e38cd234b240bc4270c210c260b2847713ea0c2439d8835102e1d1626287370e76342462e853907c21d1450984e2902f1cec463430993ea11dc4f6802306122f744f18cd119f20ba440b48078bca1d243e58807108e0c1c247828f0c95205e638846518860f841bf8d010dd21cd467e8669102e030c41b8d691a5a1bdc4f7c05507960614109483799e620dc32648178cd211942718d6b102a0534341864d1ad234b433ec0550ef90c26399881719a5024e1bf8d971ad6205440c814d0cfa1c2c4f5848f06120c1c049810b03f2067c3908596902f13143998d0917be31144f7873905d21b8c1a5853d1b2e19a440888190bca1c2c2dc8307102e33d250ec4c508ca14e41f084e31437122c509c67d102927b623b89ed0046284c6848835118e387c232814d13be35ac1f0896a942b31c44f18cd1230633e22afc19b033e0394057455b8ab6157c64184651a45284e64a8c9693db11dc70f814d13ea1ccc684873b19a627bc63989ed08ca35aa508c4c52305283600d802f081127d60118cac93e327ac8e48596858f1b6c2dd82c68ab713142ad49ef98e60f84622486b8b8216fc43549ed8a7a258a29fcc990a7e30c24f5c6d30b820b9a4f3caad03f62c524f1ccd1098a325a4efc9ab12d614e44c14269819209a24dfc4b70b4d25be0458091094107d60fa8280821b21541b740c38186043429a8982818726fc4b780c2937f321464b8537185d25be298853d18692566217860e927f25b4399896a8f13023401382e68187310c2978cbc80470dfc06189610e2e0dfc2c180c30d12008c5c440c38186160c1bf86db0e2e2564178811f0f120c6a061c37f018624fc4b0c2f1023e0d6418c493f8046160c061871706fe1a245c445198a322e042c58b788a3316442c68b748187008c49f80c3023e1462061c4770b060dfc239884d0daa1334267895906360c648c782090422030c0578281076206824acc0230a3224fe2c186db0cd23022469c0af0341225e1b88373011e2152446c08d011e0dca29ac5350a7e2582435c37f10aa00c40b382e690c3258c29b898890bb031c2d0485585fa0bfc018484d811a022c0cf484b818e0b9241dc98f08ca25ba41cd30d127d20de2dc89de8c931b6c59e40238606160c1bf802309962a2440f81690ae212dc13485a70e1a192424284730a2a04740c282e70da620dc39c83030046132c2c181690ae2207c25b870d08e604741bf8a8904d2169c2428515030a0b9c36988370c921cd439b8e0e906f19a46c6470d87fe0f2423f40238b06)) (q (ReplayFast.packedGroup 6 0x1ccc4ef42518e2648fc12848d5805e00ac38a91fd24aa0344468cc1d00110f561ea847c90bb031442e486b871221aa467c9bf0ae105860b0819b03760422464c1c90211230e0fa857090d7463c407886a91471be435386d690d7045418c486198aa189c5504847878e203a422c669106e0a1229ac53510c109960fd82648a2b07ec90c450f8a1e14548d548418b2e1b4c18b483784fe15da41ac115006120be2de85772656165a407c2f305ea00c2353c2f9101d05660ac86a6901f0bec018480d8d361aa2404ceb50a163c6a3fac7f52176098477447f58492093c77d478997ca0c6c17980308efb047c18e46fb9e0e440c12390c88a7f1bec26a82fb0dad14f62c1917d0062045c27d45398a7214f429f475581522cea29ccc5d195214e4680453d8a7a14ec622464d8c9a265c2c989888147028c42047499342097e2c5899484bb0974131825f049a3b623a3c0fb01fa1b5a3a0c6670e261c9a384c709216a093c77a47398afe147a394c2eb05d22eb2384c24904c23b6a374c4bb08b51b8e37b860c8d6f25a439a896c860f357c18346ad878e10ca13ac4b904e91a1e30d8d188c5718c4319862b1539196662e873518b117a61ac83b88bcf490c3a645af8b0613ea2c4cc132305157641a83068ab310ac305448b8b8a276a00fc01f0e66122a298c7090061134e1ed86588917122c4d644c58c662b22260c055081600bc10b448b8e76007e00f89ab003e11d639b89c685ff134c1cc42698a622622067c66b0cb9008603a89a2803f007c01089a3003e008403ac7371369007e03a8aaf04d2269c03a84750b3e0dfc4ea82ff0b0609a401087170b6a16c43a2801f132e249c06784c10d6a131c58d8cbf18c6080423286ad108e19143948788819f033c5dd8af717be2f2423282010b261e22067c5b505d2033c2f486b7131225c44d684651019033e37486ef197d01d613489a70042033c408848b00ea09a44ea85b10172101c4cb892712f225c423285890402179c59a40cf84d2269c4ea82690916033c03a85af0d0e13145dd8af7169a2f245e1846507ce08042c984c70aba230a262c9d504d2122c06780750d0e16bc37485b5124e0ba44bc84c50bca1d2441788230ab22c6c5768c628ab313142c9855908ca25c2343c5b5164a32ac6458bcd16f6211437784c30d0d16be65f8cfb19a62e3464c84c70b6a32fc59a8bdf18e61bbc10082e924863602067c48b04d20dfc17883590b5e05a4388852b134e265c4bc80cf12e1122e38b837f0b0a17ec2d8826984d22abc13482ff0b061cdc4ea837f0e2e11d470687451266268439c89c10e6e122c5e08bcb17721194371448b8b6a1cdc174874112ea0ba42da873708ca0f8c3aa848b106e20223a0c737185a1df461c4739a3ee151c3638711090a13ec1a383db0216148c40789c08a4708043a0447585fe01d4265847484d31cdc4ea837f0e2e09a437988110e7238343a280b90e8e2684291873713e1148e39b8bc51b8232946308c3105d2080423283e31b96148a3a3c73716e627b45c0473990221cf439b837f0e2e05a42bf80750e8e296c3fa91d70bf6167446880d284d327541bf87170e7238343a282690e6e27044a68737134216d449982e912ea26543bec4650ea91ce639b802106fe1c5c17883590b5e0c5c18c814d02d207e4085818b02360efc3be874505c61fbc46688210e223584370852b0826268439c89c08efb1cf439b877d19c1162626283e708ca230c41791e50ab2162400f83e708ca0854849483595fe230a1f2c3e707ca309a3c4c21521451b8e1f186e322f11d5637784c70f1115763aa882e85ff0dfc4b0407593aa1b64010837f0e2e05a42bf8c090cea09a4379874709a2166c2ce80750aba0bfc0a18834908b2dec5768c668ab736942ad8cfe84d30dfc0b482690daa0b9c265857f0e2e1d1446a483796462f2c10082e91b961b1c35648358de622a423f8525003a150c46448118de6201e1ac88208f1347848bc474193e62bc239cc73910461cfc3a08789098e162c286478998ca3604644477d932a4c344118813111626123a2c5850bf51a2637a835586aa2082343c2e9248519f62c68591196519362c68591130d17ee335877e8abb1c5c4ff82e684d315fc0b4837f108a15c413489be88eb05a41bf8801108a11d413485a688ef07f447b443181d2068217ec2250bf508a625c8c2117f9064e01784da819f11941f38d971ad620540a68683019e46e2049c6ab002a1162011c3e71b2e37b42ee402186fe1c5c01184770042064c0498d0905e208a43c488cf086205340b38e111a9a0bf42ae8cad0cfa1ccc638864d188519f6639864d188915766698733106910c64358e128327008423b802313aa10c42ae8169032619f45e88c9318be2f0c6458c9916da20dc23282e9192229d455689e7108e0d246a0467d832615740b4843113aa008423b80230b6220dc4938997098a269c4b889ad1282244c47e8963134a119437482e906920f842dc8806832715740108023032515761bf80210b5e19f42d8443193aa008423b80230aba05340b481930b6225e44cb89a712e2119421883470e22208429586c51ad60f6c69f4431898a460c41187cd124e2504489843111f916c64d483098e6a26b20c9c169029a11dc1bf871705e20d6418c87111042042c0c9852b0de21a244518bd10e8a) (q (ReplayFast.packedGroup 6 0x24d47ca835d006a05fc0ae878b25fa01b204dc4910ac22cfa01bc8770cc21a8c34886ab10fe273482e8d7d0c821c9404d84dd0a8613d427585a70b3e3f740e481cb038a00dc81191370ae24104078865302fa43f408980e10eed026e39288770cc21a8c34886ab10fe273482e868f0f4243645ed8407090e086c84f809b081a0f341e484a1005e09dc151883681370374029804f1fba3e545e9809a906f101c33086d9081a0f341e484a1106e039c658421b8cc20154152840d005e0f341e4821b06f620da5edc6610d561b646d88055054a2f6c33086ab1b620a94392871310a6084a5edcdb10e260824506850f105e11e42cf47a18e2627f46d887a1046e006c017840c8f431b6437a8821046a07bc00d87a096b7047c1c485831099128e33784a2916709b4048808b011e023404b8f771ea211940a988b2942f285c5ad476d811602343b644a38b020ffc2514bd7802e009c10c4bd58cd61a8a5e6c67323152f2e2228d7c95a72b4c7d04bc19eb240a40c08fac8b43032c0648a890a86168228ac24f04c2096c83541998a2a066411d4bb983023d6a5dbc5f51e012e765ce8bb71d1e0a2c74a4bb7851a0a3c7634bad8d9236ca5d2cd291d852e8e76b86431dd92e7e06580c90b4d0dce1bc837290b3023c046837b10b12e767498ec505223bba0b6c66f02d92e6e017802d06012e663378500972319b43bf4b8f811e02443cc4b8b81ce02b2596c41b113201445c54a63802a0efa48fc91f1276043c46d46b98e7623f209cc0f1027115062a086b9165911d623a89aa8e93298c351464d8c9a1d244d643458df20d125c5c27b04fa085a17ec6ed05f92e2628085970622015410486d7055e13640184b29a192405c1939112837306e46b34265965209925c3c6dd07161f6a5c2c1ff06920ba45d84b838e8e00c25c0cecd0886427a3c0c01b0f012df6179831696f319c42cb4b7581d2076a5b9c58107fe1212531c4bf13990b261598a631da50ace15982470482421a159d07b04a642f2128c71d0e320acc12842bd85920b1415e90be96e31c84391819c96071b7438a857b0e4d2bbe3908725056d2b962c18aee94af2c0c57281ff14ad2dbe46883c900112d8e02984849223170c4884af996c62be40c0902c96db19bc27f4b6981f203f42b94b678b0611ca5b2c68f0fed2d8e0c18af896c3060c0be8f4e845b0f0c2fa82cb04592d7e0f2833904650016258800480af035c02b4b4f969e3cca5aec01d00f12d6e79f8fa902fe3ed25a7cfa302fe3eba57ccf5d02fa3d4a571cae3169e07ec57c4ae383fe07f45714b59808e0d3a5abc6351a192d461238f7296970e0418a83be96930c543ab4b45847208d419981f0968700a420549b58e6626d25a0c1f304fd2cfe25b809880df069c0374b3d8aaa05ca0d4c1a91fe52cee066822a966f0d643884b3180322cc259ac1c902912cce02a803107e2086a1dec33906620ef2598c02d08152cbe017802d06020aba595cfff06423fea593cf4706423d22522c0470432084c3388500941f283c3168a44924b249c4928591126507b60f68232825301140944b258292051c062801900f12c8e25a83cf00fd0f5e1eb85710ae613f458fc3c903e92b163318ac482ab19b40aa480188f2200258dc0f7028d2c560e381489623043c57a421b80aa086a432c12b062e1c8c4324b0f86f60c6a586c5c5085618421ebc6d10ae615c41eb81f485271b7c1494b0b8e2619943bf4b078b861832577d17d0909219643288208f830e043e04aed86a647ca3e0c3530f812bae02a89e695d317dc2f9911e958f0dfc1b886c106e6023c32e86650ce6477a20bc1f1046d0f1625483c5082d0e9e1d38726958b16f42bc49e58af62792556c327221d222e94f8a8d11151dae0ff855c83bf12c40ef876a80df03740374aa98b06474a550c3f91a7d28c61918321201127be33483f917e524463308a30909f19bc42742078ce2081a44cc37b13dd220e2bd88828f1f00bc488449f870a226224ec49f0e4212723b5c5f70ed61e3a54ac04723dd2a4616e80d294eb014c8e6812494e71a6c3514a71850e0ae2537c0d10d2d128e0458091094529a66a88d5294cf45c48ac84451e4d297636386c90211296e2df83f10a01000e06d800292c3258427f4a55875a0022529c6050dad294637c8610949f132c26791fc948f120c0044a41837247f251ec1a1033a03e44604a3980a604a251bc1bd0269059e0188167112d28d68568f29048243a2519c9070e6e23f2435c21110d50a4e1778398847709b414940258586009411d4a318d1e15e2397c72f2111279e04889e6945b1c545164a2f945e43cc7bf828f210928be517828b05223de2517cf69051a4202516c6a714290946161800904a20a0a371c60f0dc60f0250ec63d0c4a2b6250ac4d1180d25663718958942316f43348d2d0d1e24d42bc49ff84da0d824fac049241520be2de8597111e20ba4f9c6690b2d00969208025051a0ab24f8c1e7050922ee43b80d283d31b4c0f488ba93df0bc418c49eb93d627b64d6873b138d27ae3998737135523560e191fc900700ac401488f80aa1402030c061033a068404688d501f2223c029800913cf0f2401849df85be0aea4edc9550a7625424eac0e7141613fa4e0c7330e7626b24dfc6db0e4e1b2c2cb4961881216fc2cb48f785be0a1c15945398a72) (ReplayFast.packedGroup 6 0x19ec3408d149713347469286791a45149637b852496a3170c2e382868e930fd469f452f8e921aaa051c0a30a5e25e25a2c58109091d0e0438742954b200c6d5481d8b7620723c1cb9b0fb11d36175830c814302843a646458f060d022c4c35902562ea2234c38106b20c5c364846888cb11942c48644804707fc01146658cca197237dc6630df5095e8ed8800847f095c11f4847a0da42241938ffe8fcb1bfc70946a18d421c9a17cc6d305f60be45e38d3e8bd716cc37585ea860f0bac18345e9870217a20bbc3f516d90196032884682e305c40bb81c50a3d0f863f283e115492a4e3ec842e940f006c015812487c3281c3f283e1153124ae18a88c08fcb2a4c503468791d625f4087892a8067043c019463781fa37e21b0c6470fca0d82298c66711610a4e17782930a61039607c8172815b039402580ac8c4b1f64219461f8c4e2b222e7c4d909ae463a151c6df101e234436b42578546093412b45cb8c3e18dc2e586310c4a340a2e5c6370b96343211fc2a304ae092c11f8ed28b97173c31b868684ef172c13b44dd8cda137259fc02b0032085a587c5810bf52c1633082bf00aa05e20aec15d21de42c41208f2e82bb0574776825b20f92be657c8b0519b92c1e83c824f1da12c1612d82431dc92be68548cd921c91dae1f3876a8a4f19845b289110a4e1952440c71311012bb63368c3694a710046cc45598b8a156251bc42719ad1e4e6b2836e80c70244031879292a7024425b895294631c8c1db49cd8b1633124b6ccaf0b22332a4b1cccf0cfa3382486c7250771027604e89ab130614b44c942699aba24fa04ec09d04d225e204ec53b013922be8da85a6914f1b6c69b485d85be0eda262c0630f150f5e6d883d684fb198c13e8bc702f1063e0eb818f0292297223cc4c519d909ee333827b0aed09de23c82768fb70dfc38b86dd0fb51d563398754906f1b4c362833c81cf039c02680af230e4a8a400c38507751f1e0e18a368f630e04576461f8c3e24346b98c588f431a5434c84b90aed1e661788b0e8f170794006478383e208d23bbc04923311c26023920a8df716f427c4609820a041c304464197fa11fc2be85728c13180430486d6827b04f48d983c48c2717fc52945a583ce0a641404001849e0b3400045a183e60a1a2b1c29905c9147625e807e8a2f0e1c8f9450f803a0a52165c1cb0745034e02f80eb01a5003615788ae800317cc1658001001a1f1a26ec66b17e912a68a3843f1e41121e028812488e32be458240dd81ba0742220c0c52331086e10d8984883f243c46c810f1211103636d86df03ca086209dc1a70a1204ea1e6c055081d0b2e166824f1b290b26378868f160d0a8e151908d2192090478342a38546093c1218ec8854741b412d8eda84b308e40f6891084af095c83d82631d85095e12b82591dd509861a38a310e1d097612e82611d2a09247484261849e09847b7425d9f022d4474d422f84ba1c2437d421b9b1e24ca0d1c1e904290576121824f1da9056e0ad9047049e3aea0adc25b04863af2089c10502e1038616480e10a2a2e92070c2c904aa096c1218ed8812b21dc8ed406d90a60e140934013802600de4b6873712c5004e33086ab01c201cc43b86610d461a44355868f079a00dc20680e103462734389809500da111475f8113039607147858eb90026057427884f509d6167c3bf85711d4a1554329817d02b63bc420a835f11d60dfc4ab415d8cc21a8c34783cd006e044c0e5809500da111478586ab081a03840e28eb90a96004e28185430f423b942fa82cb064e308c3c1878524721fc460f822f1de2004c329841f09523c72089c6610d461a3c1e6803700da1114355840d01c2068c34888770c821b6415180d31aea1e840738ee50bea044c28186f31042086c2d280550aaa36c4238840708f23c72089c6610d461a442d34095812a1984351868f079a00dc03684451d65025633086ab0d461a3c1e68037081a1a440e485170b4d01b643b86610d461a44355868f079a00dc20680e10346273436c8f2520ca025403691a10f5207240e2913d204a410c0ae84411f2e013c089444181ea05fc975415d863e0c9c11c90e480db198435586a30d1e0f3401b840d012a1c1c43b869101c2068c4e6906501ba1b6406282e101ce0a8c0ae8f970436439401a805500a636c48548fe5080e09040c184870f6201b204ac6610d561a8c34783cd006e103407081a30d2221dc41086c70de6025406285a6812b198435186910d562734832912b23421ea40e481c5227a40948218095064603d4975817b0ff620042cf40e18cc21a8c34783cd006e03846a4914b087e3c9204ad043227a44ac8129065012a3e5a206cd5d01d601e4024840d088210f48a3440da29610ec8b543cd914e229428e91e28547150c2d3421b8e26086c6d885bd054610241e68213105e143c23c885c879b2e2453042a3855e0c44901421b880e10341e48d770b49068e00b8029171e16842064037806e455a0aec7130db21e842758b448227198438988270f66125c05740e18cc2026c35540378cc21aac04d803680e703ac039409b81d601f201bcd5d1e2a21dc33086a30d221aac43f89cd0d1e1c4c36c8d7d20ba037401b872709e21e8486c824f013616946d681a3039244dc30990228137026c06e85550afe15f42b18407208236c43cc81a52546)))) (q (q (ReplayFast.packedGroup 6 0x2d042bb422985da0bac5a641d18cde0ffc2c08d6e83670fd45cc41a9a3c61b1427e417d8b06138209ec6c50d8e151c41f413b846e04e62e081e50b2d04be0978ad2826f04dc0c0817f1f6504de79e817d1ebd023604689ce825f2f040c1817d1e99041e28c8b7716f5040e081862b1b46312431e8acc8207040c62c8b5715c1040e6d08da30c5e2a7a07ac73313d103ce04b8f3c81e310f48a9400b80161c2206fc569096e0f5206ac37723f9020e1be836e81031424283910480bf1c5436b84d909ae00c2005c00b241e0cdc1988047233227f437c80c1002a020420681e500be035404180f710da00c421380f105fd002e90789fd0df202040f2800b06aa035602380d48017011c4fe808103ca002c06ac2190b762912005d20f06a6483c023919913fa030400a8081081a079402f800b0c0e1d4c2ff8457148a0bbc309917d010618dc2a6400b81aa483c023919913fa1be40608015010210340f2805f0c02108c52286a7067e002c5a1808381060c643918bf281ab483c02389fd1b4e02fc00a809f10110206023840d03ca017c228887f002a483c11389fd0df20354078878b01be02044fe40f18d961d4c30540df8e8e03e42dd80bf04320e1c08c814f0ce60adc70f8b5081ab0bec1778bc70431020e0f280bf04320e1c18c4081810621fc22a84510872011c04f8015241e4664113831f0df2035409a80f301ea020408181a901be06a4078903120c6417482a8f5f20b606042848003026e238c09e905306ba1494268905f0caa305a081c43908a2115404180f3008e027c00a822710fe03d404080f12332035490786f9063e103402f8a8b066a16543c581090da2182c11481032062418c82e905f035a3052081c1a701bf037c8d8879d14520742040c1e51fea3d2c7fc81a5010103d60239199018e483c37c840d03ca017c5af8331066e2dbc3c58103058e02fc28b821881e7027c1138135241e0c7c00a81e5008e017c7d38fb31e7a05fc07983bd1f3d03ce0d28fdd1fc604bc07a8509027a238c7ef852509aa279a041c45508a210e407980831f3e3f8c7ee850913fa17bc04f8015241e3ecc18f813b0f0a1fc41e2841d1fbe12c41148fe6810721fc023840d03ca017c1578083043217841f58bc7020e027c9078de7114627f2041c2af0c0a03cc43f845508a20e1c023840d00be027c00a920f2332089c6f38ff920c641747af9055063e0bbc8f980d500b214240418a8b066627f409c905b0f1646c40d982c1020e4adc30984b120cd0abe1578605982236bc0f2805f10fe2f1c08383eb0bc211440238015241e466406389fd0df2369c30282a2855f21fc2288047081a079402f920f0e960e348cc80c713fa2dbc37c82af0bfe306410c82ef0f450abe6d382ae8e97483c18f828901e61d2c00a8227201e1d847be474ba41e0c7c079887f08aa114421c82d10e9608a4302901b226e44ec89c80f1034e3052302c1e5046a17fc3028047081a017c19a87530f471b5c083878a8e9711440f282af1b4e08d2157c1e5008e1ec410c40f390fe0794023805f066203fc5e380bf04320e1c8f98232810305f407980d9007a491c04087a284530f24023805f03ca279c0488451081a08d430284b90bfe483c3a588a30d4e1364609822907ea195415780be98330fac0468bc7020e228a157c9fd0df2011c20681e500be086417783872332089c3a980c1056e0abc309867322fa103a436c0f710da051260ac509027920261c183be86630cc4907479390123caa0d4c1a9035a069c0d9902e835306a40d281af1fed06a60d48fee86ef1e4c1bb4c13897208d404c84d90c252e360e18369022517662d981ff0bb12dde5c6859316ed12be2578cec975716342c58c388eeb1b743ba4b8986f20dba5c1c325175524be497906496cb0c948104b4380be01145c1492f8b5a45aa291c52314ee07f40ff8af091df23bc087892e951b45b434f91069307071c3dbc1bb077102ee09a87b70175254629a896a8cf719ec5c449318d921b4c3064465898e054c232430783fe18bc18345d98c3a1762427cb730da2213a490c01716851e7e103879e8dcb1b94490474d930623c408789308dcb237408789508d7b13a4546874c8b431b2436086cf0daa1682332c1710ae111ae3308b650a3a11aa32ec6650cb914561c286e48567145415942518e2e094206ec1a701b9018638b8060800706bc00146258d7a1892298c7130a61156637b85589823011c05f4025a4da00920aac2df02a9015e01a8056961b1bdc58649df8cda277a416c57b105902b60ca80ac82f3198c0bc4b658cc22d9205dc1c101752b2e38986c30d961a5430884bd0d2d1e3e014878e952b017c54a48f78cda23da0b3c37f02cd29c61c18a7080c31c7403045238606148a50ac7151429277e1c189de8c6318c45654c07878e0f442394bfd986630f42c88c3a97f70de444b4aef842a08640f38aee97eb048c093805311052fc61d2872694cb194c8e344258cd21a4c2128a6489532fc4254844308763c3a5f8d153227e112478a46258d8a1b4c365862497d7047408b848a970f19b45c3465d803e19cc32e4be785c6210a5f2c6f119ae483c6964bdd88ba1dec22d48af837e22ba5edc38b17212f4e33691b695070f9c6128a83102921761c1885c974b004c5394b8f8bae2bfc3a6467b8cf634643428d1e8cf7) (ReplayFast.packedGroup 6 0x3d417483de8aa71ccc57e41658dfe154c2f6834d0e661c040b287310fa21a2c3038a23239e289a303c033195917b600587330e061c045e28a0300662d4a2acc6f7146d154e39987030e02276453b80331561123e509848e87bf1c0408783de8a9319cc3ba453f87e20bcc29245399796352478a45279e06111488d452199aa162c660451b80a60492264ca6f074513164e8863d0d71109e53b873714d90fbe1c588a6868b0fbc5cc43418b76335c19cc3c70c7d0cd61ff8b98865716fc26691d085f3241c39a89028017002c3f241c789fa13fc36889e6828b19c43cf40f7818a0b9202fc6c50da61b2c36886db0c8a03dc0a281c700bd08d67cc904502fe41a207fcb23092903be43f87450fe21402073c31f0929026634880988017002c399873b0c3e33d205dca950e8a116202fc5c1046a20da005c479001621fc3348bf313c60fac05d820900be13443d8405f8df211e400580ef10fe0be436d85bb0cd22fcc1fe89e30176082402f89ef0b0e10943348bf317ce214c47d83a116dd02ee23c800b01fe19a45f983eb07fa10944f189ef10fe0be436d8be7070a23ec1d081d711a2200441383b901ce084c401932b125604e443180bb068903fe23c800b0cd22fcc1fe842513c61be44f786ff01de21fc17c8be711f60e84576821301fe04e451b809c81ff19a45f98be70ff627bc09383fd13c61be4109813919ae0d14213844f01fe467450b85ec81df1d242df86c502ee151443f82f90cd20cac31983530f6203dc077432b8e921b1436586d107ea05e40bb85450cd21b6c57686a314e62d6425e8a20863f147435142db81a229ca0c3c6d3030d08c638489f509fd07a61ff888716e5061e0f485968283162c67a40ef868204e411a400b80161ccc50e8860801711e437f8d6913c601542dd86f90bde19a418f887f028213141958a5b0c7e1a9c118800b0dba181c01885270b3e061c9808b6f060a03bc1b1842f06720b6c3ad826e865713146b489e300aa1be433486db10fe10241e591cd0a92030c1e38cd700160cb41638293066a0cac42e81e8898b35a44f180550b761be436d887f07fe0fbc2a480c30c7e08c40058031065a1d1c3d8842b95da084a0a0cd6913c601542dd86f90cd21b6c43f8a15098a050452d84c910122dbc1d080950d55050637c86db08120f2c2a98b0d0ab210ac0a08520898b35a44f183ff0aa614e426287090659131643f8d6913c601541f786a70db616ec37c8669058e14fc262851b06820d141d486aa948329843514a25805e007410b4631803202ba257c4af199116564f284b70cc9064e31885950c62064a332c4cb0af6199407c8570942b1a4c216860a865f0cbc1a048fb90fe22ea465c0c511951bae330868f0d4511e639984788dbb1b7438a84cb0dad00966ab802488f31cec23c46078dba18ac40445ff803a1baa24ac45b092a4662197c2ef065e051407b83188a6f14dc47d45258242289219bc3c7052907162d381c50ae1050630385ff0a4a050419b8a1514c128b65b184fa8a371b4428d8a50944b046401849e98da218324f3c7210909277607c81248f131e2408649d18e664c4a4e7cbfd0b1a164c61a4953815216140ce47f78e6e30fa309c6130fed07ce0f98284878b131c1e248478dba2aa20c9c193188d0dfe5c386dd0b060dfa1c7c84723910dfe1bf838e924724dc1a688f891472da45fa400d862200321bbc38708e60ddc26784cd041608140184897809e227a43bc58310b613ec267819e90e32a7439e8a9690db355478744d79f0a448c2449116833f135c0cf486b94d6080452c45cb8b9644ba42bcb9b1525186630c88de90ab281c18d484782e6039459f8798811b21dc046405f90ee017a420c87717f51e7e43b879e907f21dc5f5452f90ee14ba13ec87704f90be643b82f88b9f21dc2e7483590ee254a245c87709150a8e43b82a2852721dc149425790ee095a3d3c8770f4d003643b800c906721dc575480f90ee2742404c87711451fc643b88328f5f21dc59947a990ee2b92086c87702191e8e43b8a9082cf21dc0b3479d90ee279a3c7c87714591e2e43b886a8f1321dc3d7453d90ee14f23c2c877101d1d8643b87888d4f21dc353475390ee21523a5c877112d05b643b816c8e8b21dc5e346eb90ee1e3a32ac87713b902de43b80b68c6f21dc3d4463390ee463a018c877006118ae43b917c8c4f21dc8bf4619821e248a309c3c10c29179e2d986eb0bcd181633988b08c030e143a245e1870a161458545958c66186454d41938c4e2a62015c02b032515a626385ea8a3302cc5de804b08e5074e43b81d28a2f16a4438406d8e4601b226bca41034113561f68b4489a321dc08d88348787211c5c18b2b2001077e1e181de88af08343388840884719ac3ba441d85d20c2a1bbc377063510368558f270482439a1c7c881003d088e1768223071e0ca21eac12506350a5e04b8296878b187469743bd8af6215a1bec2412009056e0ad904d1d82090482843778daa11ca1b7c38b015219cc15d4355823e0e245b3833f8daa0c62199c3230642402a17bcb6521a107061298ee68297132c23340ff8fe603fc0a581c105ed0cc619883331a0a18d462943338c5218746254331953e2b3c30d8ad685ff3c946c2915682a7164c2c6815314490bee859824b1de50b0636986c90d9e1b540078610855f)) (q (ReplayFast.packedGroup 6 0xa1450b8a2f11b1012e1c0805f07be173c02580ab05e2106c1d88aed0501012e02f85890a9e030c1c083df0f82173c11980ab05e2106c3cc8aed05ce0b2c07c83bb01c204941b5804b145e23d2055c3810b9e017c3e083df04661624061854f0e8e0f5449f81ab01561aac335840707c2451a055c05f0b12173c17180aa87ab017c2c4854f0b9e19a44f184ff07671ab413440ab8186153c49f81ab1aba02ac20383c70cd60d9e14a86a2815735741e0914707c219ac24e86a30a1e02aa0d5ca350c6a06aa165c3a905022e220e0c1c11a623b3c1239084838342e40e0907685431ae4482415582aa21741b38ba880bf1c242e7838100be10942a58b3705420c441da82ca8543017c212854b166e173c1c082a10cd2121c1798217127e00741ea8d5c85430a8402f84250a962cdc061832d0b9e0e0436f86ab0d460eb4232821107660cec44885391aba24da29cc295129e0f1c6b44465890e0bcc10b893f003a0a546ae442595da173a1ead1b5085d0c9636484868597210c35483d5058f0a54134405f80be08d61ac89ea80bf017c1c083bf07720c649518b8d0d9220842a780c3142e1ee202fc31500a22d2c1898125005a03e407e92a30a960a6c02f920f046a10cc6ae88f912ca25ac5da8936846b173c1c0831507720c4c5a592a300a2049401680fd01f234ec243870100be152c051832d0c9219a436f8d690d4629d424882cb084a1f7c326823480bf173c1c08d3b090e152c051832d0c920b1c219805f1a7e29d42be864d0b3e08d66ae823511bd002e498867700162b3c55a89d715ba2a3c5538abd0b6a119217dc3c1052a180c6ab87d8858b0f046ab4087810e0364772824d1e05036612782632185021e33582c503ea1fe489584a705f6021c47b80d8858b14e46d440d99dd63bcc7608e9b1d6a1e4c16280d9064a1d9244dcac30e6e2b62442c8b9116a22ac44d8885116622da3fbc7f71899241e772844321b110a62148ee6912322444838aad2025241e19283212039224644890cc8e1f09843879015064e431a481c233146923be0c8829690ab129424047e5805a007409245cf8fca2152214d0d7087e436a15ac2b5225d10961c0842510fe0b2c2e78462856b409c874832505690e864988bad08521a5a150c3810e8a0bbc150433d842e0b9401781eb018e22b44ac432f87020bbc37c833d07420bbc37c832e91871f648d68a928a7323bc461824d0a7123ee13188f784964392477c26304960bec877864321bd23264e78bfd1756311229ccba31dc50bfe29c82fe918b1cdc68348c39e3e3bcc3218f2e86971b44363834a915345d4880864322cd0cc627a83ed066122764d5853313251d861c0887f0ec1223660287090639221e602870913ea0c6c36a849a90c72a348b54861989e25a21c7c38f188120be06391b516fd13b636f84ec8a4f149c89544ed90b20bc444c85c509d919f633e882e8b8f1d444e245c58da617142e3885f8a4a0c6242ac85506b2270c1ac873d13552156709854b0e2120de33c92c2905f32ec67f859312c519f633e89cd12c50e3e39b8c5a85430c5c18c80512329039644c841b05e20394150838e86eb448486585f522690a861508374900344ac781844b222d13b627686d68fa70d645c9479f89961e7c1e4857087330e6424588088f6f1ac427342fd8b721a1417e45d58e2a344a1c3c20d175e0e1c42f831707d60ff43c244d38b6a175426985e486630cc418c479f8996230c4f2478b83fe124a3c4c35516b60fc407a443180fa038c60284308e030dec38082f108362264173821113b91df611b801b24151cee08e81170fe1058647789808203051c0a4810102c10cc636a873a8327064c198406d8e3a01b232cc8c50cb105b61a2816c835726d40d540618e3601821a2c5bf06890d9e1b385a08eeb010c95e475b832e13cc09342b98e3a1c6408882b880870064066871d0e361c5c38a8043008a067a0c7c197031d0a4e36f82928e8f0e0c47b427d811e09f2002c2cd000916de331882e821b223408640f58f1603d21eec3dd0b6e17523a2cb1b028e0bd44284595a2a2457421f8f2a825b199423f80d1025a1652056c0ad077d0e261c4877c8e770bcc2928a530f090ad687f912f056a43a2381c09f14c51c0610483de8dff25241a689028def0a9c44e46dd82922c543db453b928214ec49d41e98cde07a2360c2e917650dfe38b837e8c8b1b54364800f126118f61b284ae8c3f15340734457870e115a160c6c10581181e5a78b61177240aa2f6c96d0b1a358a2acc6d305e60bd4262c7451a7d0e3e20d82f1071d11e68da869a87ab00bc016801d042e0f52212cb8d038604b418c411b8cd21b6c8e940ef8c1e22a407740f587121f4c18e811b0f0903be28f86c713d1027606280c703b20e8c12b400b81ea11e426289ef0a8a21fc4f18d6907fa0fac212847f0cd22f9c47d800b041208cc2ac86a30f0a03bc37f85ed062a4664303854d013a161c19688528c0f173c0b588c908c517b61048669070213145f3887f0f0a03bc37f8319233202745f386df0a9a0cb43ef84948aa7302c49c451b9152306a243c31706322cfc24343df85e621520a7c459029e146a1a5c34b0c4d05961bc878881eb131423c89ef1ad2278c1ed83fd03f2084c0f285590016059490b8553069a03d43998af081eb03d43998b1881eb) (q (ReplayFast.packedGroup 6 0x2fe01f800502f202fc081811902f228941c0855106260cac44183371e52170c19c81211aa234cc14a41198cce0a4c1cc40bf800a05e401f838110421c4436486c50632048427985311a66289414a82ff0d6d02ce01f84f50232199c106820502060ddc41983131242102c79481d3078e352c13d8665067102b62a8832a810f1b7c007400b924625aa002c03f0702021c5d4831d05e621fc09082ef000a13d41e3846904d100160438ba90d9e0e0401f80ad084600143e0841b05e60a1436986d50e8a0c0c072846911061214189872109f224fc53486a30466253c11f800b056902b61c0803f010e2ea4179831d0242001443f82ef0d9e02b429f84f707da19d442940ad810e2ea436986d5007e02b4234848506261c8427c81aa815b0394043c0ad070200fc043855106260cb42118005016601542608209067d02ce0568381007e021c2a88005066e0cac0908d69017e085c51281eb0c7e1b1c2428721058e1a8a043c711015a2e4c002803f07021b7c41086890d861b2436287451b3a2c3c18c812109ea13cc0598d3f144a085c6998027010e02ac23c86a8810f2e4c21982ff10421b0c3938b0f05c61a840ac812d02ca46d417f8967010e23e20acc433234e120c46488f9032605646bf87051855064e774886d1e323cb42fb8c2882b3092c87140ad82b200fc19780ad000a0e0419580550d5a064c10481e907e20bbc6ae8a8910b222120c9c19308490cae1c0833707c20484104832b06790cbe3888159807e0e0419782090422056419fc3f1067905660568381000a20bc21a8158867b21fc177432f870200fc2a88005015a022c41086c90632048410b802f0866056617f8036815b00fc0ac8599062600141c0833d015a0154197820907e20ffc17780cb151221642178d5d11090cbe2cc8303020602fc699832f045e0e82189c33f12a102b619e8159000a00fc1c086df066e048408c8313015a08242dd850123a21c6436384cd118646b434b860a87932d14251862a815b00fc1c083370242220c2cc8303020602fc6998339045e0cbc05683a18e8a0ad219ec005007e0e0453c83a100aa0cf41d9c20907e20bba1d0c381007e001453c85c502b20cdc090833d041218ac8e8433d817e0cf20accb930aa1022e02a84f50fc5001601f800501160394234845707660f820aac6ad1ab9022e01f8381000a0c740908ba901161c84338867307aa1b543e084851242019416040e58b121542045cba905e6106c538838117520bcc18e812101160bbc0aa87c104660e82056c53712090016056820b040a083401f838101ca001404883c105de0f241f08551052634e41548d9d045e0bfc43840e585be19b469d885d037a05640ed4005815a083401f800501ca2cdc1f081930d5a10966ae89510d2a21848b940e5807e0e042a88293015634e451881bd115e267441680e487c32cdc0c983988527154414986c31041001601f820d015a0aa495189fd1aae0a4c59b819307321ab46ae89510d2a172c7cd8f2921d2456c8b980d7049600121ecc58107da25bc177439991060f7c19cc9511192167c8b842938702154441088b1016f1b242798318815b02b401f80b705be0a4a05bc381007e0814105809105de0f2431583990aa202dc0558719146206f439083388733220c5a28481236a0efa177c78510bd0a4e04883810b8a0f046ee860b0c1e1be490740ad95da0bbc0568399007e1c64105820d0ce62cc410289210c560a4c907840b078e0f541178d5d10e10f563e985508733082c102803f070202dc1cc87b111320c642d082c1056e022c03243998b32082c102820d06ee102c1e383d486ef13dc1f6896f0a4902b6177803f070202b438c872114620efc0de83398416081436f81db018217141bb862b0626121436b86f10aa102b6177820b040a00fc1c080b7066e0ce4045862b168a02b219cc20d0b32040c1018381066e0c4c08c820b040a1b7c15b808f0a4a1714315839907b207b42fe822f10e22414400853510c61bfa05bc03f0702154405586f1076e46d40de80b7056e4b6c276828685df082c102820d007e0e0416f829925462e4c2a882ef07c21ec418c82330d921b4c19c82c087c30aa4105820d09ee128420582fb878e09a2177c03f17261544081820307020bbc11982fb066d0f7e8b5833f8a6a227217dc5511106040c32c82fb1ab90cde19f849a85f71b7c18982fb0b3e1934454833712010bbe01f86df0f620bbc37c85ff0232149446184a910e50c4639a8c8685cf3b8421d8ede852b0f0414a846c8187253c236404b9dca112486a403f87020b9c01f8709180a01f43e08799018a0b8c0748abe807f0b9c071804b07021c244468c0513ea01f43e083df06b20c6c37d80c501d203ac2a780c3020608cc3f590ad21c23e6c8858a17007d0b9e17383110b12030c2a7804b1b621bac0c9916a8623012c17386610d56012c36f82e7084a0d4c1ac8311241e153c1f082fb04d11096173804b084a1a3c4a7829b0a9e09a2212c2e700960f8633086a2866f44c4795824b21d50b9e02588cd0cb20f841e082e702f20cdc42443e1919a153c6ae43d59aba196217dc2fb129d0bc63d0857885cf030c2a781ab820645aa055c38106b20efa02fc2250c0d012e2e7805f0096038c4ef838107be2234602807d06b20c6c3cc80c505c603a42a780c30fd6) (ReplayFast.packedGroup 6 0xc4c09a88a102c6095c34886a28627075c0ec838884df033c204817903ce023c23c8313126a09bc35444798812033c334808f03ce05e41f5805511421a8c34886ab058e195409a84d1042511de3ae86a28813007c4f840cf93d61b6423b8669125a033c00f87db02f22c142048005240511de002821488df215c21744418a76252a1b4c369060100ae01591aa840b18f4102437d828e052400c84408103442404090110a0a4032177c37d08de11dc11e82ef0a123aba23bcecb0a123ab2237c7d704a6091c69a444da156442411e90e686fb11342848ffd06fa3ac2236c9950e6a26420aac155016d02fe05f88da85c319b4113807d05c20aea234c2f3215e3cac12090ea866f313419b8c2c88cb29ec24d4303844e0c0c03e44578cde219a226c2ef2105003636f800c888f10d421980c716b910ee25984b1223910961ff8b6c82af12fc0ab44238b3e1a5443088c92265054636d8150826f04dc818813714523e9a1e4c3c913b10ff61fe83b882db081c018820f02d90c7638a857d0c0903ce33486db0f861c4c38a831c8163246c4b981270e9a02c407988f084df48fc328826f10890a3e14790f088331894356850082a316140a842f585ea2b42200c8e10e6e1cf468743898cc20e221fecd67076d0f961f289ea83fb07fc0fe8ae687db1cdc55843e58dea371a1f1c73513510f862c68ab687430e8447a81ff12110f7e38f8c0687b31cdc10d43d583d226921e4c73713a50ece39e89b8850b0a1429e8401023a13821d0c20108ed0e6610d873502c10e263d386a2814b16140528a4a836b0e8c1dc41b1893a06546cc41ad835a3fc40da903a835b06b40d8901486ef37743aa43678d8634aa1b2c02f1bf90d5617586c086a70f9c273434b87fe0f2218dc57b0f3d0ae61a4878a80db1c940364285899a135209ec13d23ed010e8cc8775044e011c00d82b90e3a1b3c022831b0e361b3402484731af2107c3898717050a37c46fd8715003a1c6425284831bfe356424480431b72060450c826d14090cfe0bd86e4867b15ec451885a86730a04086433787ce0f8c618433193ee025c5b540998b7a198c2bb809915890cbe368873b16cd0cae3408a4c863b1afc52a4315870a1752189c3fd07d6059a181c0eb05750bee39282ba85eb1cdc56042f3960e096c1218ee8856f089c00a82b6815b02b478642ef8fae3b8411e8ef685af2c8c28e846e858f013437b42b5846e36745be41bb962a05240dd88268413082415a413b8cc604ea15ac7f1098905ae0cf816b102d0a563748bdc82d7013c14a40658c4a0192084c16b02110abe3578d3d136d0a560cf80af018a47f2149cc6b0e6e31ea13dc5b30bf2196c2eb41d383a6327c64e4277818e1a62137c6530509074e6538ba1194906960e981a481e303c4373826f229503c68b580f1228d09be21d915684d334844d642358ae6118c3908b950c8106de38981b68457239c39b88f2842f14cc4a0420d898e179a102d30719a906ae0d5867c83d7233c2b941e98e6e26ea0d5c1ab03a6185c1b2852083a717b466d858b198506ae0d28617095d06962f68cf48327244c39b891c82cb48441dd4005846a00140accb4713d504b61f28c2e82431c6c38a87190e2600245b78854823f11c46a1824b0c0d012e02590e0823306940d3822b164209ba081c2d7087a080a072c8dd072223ca059c0b31a85030e6ae8787016f02dc072844d088e3c3a05fc22511d502de072914b08923c92043c0e105f100fe3e0841b07450016002803f06b2021c2a5811906a9021e59b803f9c26001401f855106b2021c3c4829a810f021c002803f0aa2152c045835907022d6c08f838906620c6426086cf17b5022e2c18585080d021e01f80050aa20d641aa854a807f2cdc4f54005870200fc0028359010e15444434087800a0d642a88087011601540028315016e00fc1c080bf09f61b3426684230c92102a05fc03f010e00140458359016e0c5442d8581017e1c841f883670626167c3268a67127d02fe57684c0811700fc0028087016e21fc1ac83810aa20c4c19680c3011602fc27d82fb0a4902fe00280b7010e0d642a88721127e35741e38366810f00140438315016e0d641a9803f0aa21d9c24d84e10da21c8469f836706960f82043c00506b20c4c00283590aa200141c0803f016e21fc0438359110602fc072d16b228e112c79040bf8b3e15444648339229a42ac2e98f26810f02fc04340c38702108c00d802f0f021d8427b8648817f19a42e084f8810f19a427c86d30b7e021a05bc00506b2384a059c12f0482181a056ceb5064e3baa045c6d5099a021e292831a800b0e04446800480cb0f040614005800a1c4c01f83810dbe01943e08ba9063a1b5436486d30116220404384f309ee1bec1f086610d1e184a045c065000a16246d8893f02060f7c0728065800a1c4c01f83810dbe01943308881011613bc27b889906321b2436982f505e620cc57682ae8117019401f800507021b7c44081790116154405683370d1e244409084191a65022e1c08821016e1c42032c005007e0e0405f805500ca21fc1d9811900aa0e0404584c102062cfc51282171a6609dc0e98295062604b419c4065807e02fc08c8055000a0e04333820d040a02cc149810307b2216c18c831312420ce4032812d9a963ca208cc38110421c4436484f50631))))) (q (q (q (ReplayFast.packedGroup 6 0x2465768091021607441cc41039f863aac1208fcc80e71b2c338850107ea01cc07180b480e71c7405a807324d500960048025241e2a2c1f282d4812302442c2838b0ce2040c4df409181221d52081c345071605b4081889501f2254a081c1b70b0a1b6c33881d7013e059c5e782df0f860ed43d183770d861b2c1c98a55104212d4305810282cf02a41a2820f040e06dc2c2867105321b6c10e8de9074e059a0dbc5850db60e2c0db41cd8bb61a2c3db41c9a1c2441c1238f20834718644af419985de07020c4c4f5147105fe2be851713f105d600d87b482332ca419982f68223241c8704103938219ea044c17f1f1101e60ec88ba80b734e44f5401181ee224a005cb230b6d001e00e802d005200bc38b87130e2a001c03c800b00221a74119829f00b6040c00483051aae484c971828711aa02241618005117a09449018289022218dc40787bd06c64a1c96e84ab05b1044638c86a482070074016802f08be040a008c02f0466007403c801105aa0a7c08881751aae0464126820282eb007403c801105aa0a7c08883930e261c5c01782c3048a04641828287055a190c56d873515bd04661c9829f0e2a1b2c361871308be470c23086150bee1f22088c7150e261c5c2648a6f115a09d4004401182222b2c088800b003a01e4016802f0232355c00881038f3a040c2304119803a01e4088829f07260b3402d87130e2e00bc161817500120c1414383ab095a0014156825104e24b740f1864324060464144874282eb0e4c14f87150d961b0c38991c30c2a095c1014111805e08ca005c01d00f200bc005838f0d961b0c389823315960e4c3068c4e8017007403c86c302220b54410800a8223066400e80790e2e00bc119829f02222a1c0d181888223007403c802f033208cc14f87150d961b0c389875f075204446ab801104420ab48e1846106be18442fa82df02ea09b458441a38d961b0c10f8249161a184416282c28333007403c820283132e9c543822517ed01e638b80e300f2031c908812082f316ec378920f0c7d05be5f98dc317c904fe31182d3044a0994398409987220d82026c6db070a19a42ea82bf0bc205e402680988213042461c411f85a603ba084c737186903be0fd819881bf1414285902681632e048524097812219a46f28097090611f4056c0c701a20e2204bc8430e2a19a46f280910db6025c3f4856f0ace037c0568d690b760154404920f01621a3c50889110dc605bc13e40b188fe12e407740ad81be0b1c0fc80970ace1fa438a845f0cd21b6c4fe80ad15da0c5442982e318121ecc55286a30fe6193c19d8d3f10d20f6c00a80b101721c44295810903920a02084c21b06623cf2056c0970ace19a436d8c0901be27f416380970ace1c5433486db02121f74152864f1a7e2a841a8839b062a1ecc3f98a33006e0cec29388fb023e0c340568629063d047e2a98e988213025c2b387150c91037e33489f30c9e1a8a04bc669023e165c08f8d3f0e2a19a46f280910db6025c02a87250fba037c25c89e50ae6222423f886909b2042439280950f86051c0e6411f8cd2379436885bd03ea08d204bc7150cd2379404886db1a7e01543dd84b90d4211fc06f85d5160615943758869012a042404b8aed0cd2379402a82c713fa0f6c048845f002a047c05c813f13064434150830d0546154c7c6413f876a0d6c0e6813f0c65047e00a8aed058e2f9c4fe86690db6039c2a6811f13062084364828103120d3c0d1833f1f1a3a5c7c1826314650d3e519830d839e0bdc151c24d04c63b72140ca3302be1c3c4928349039f3bfc860824f2225057e4a687371281047e3838359069d04265f386eb0cd21b6c3c78d390c3d025e04886691bca1b6c38a8d3f07b601543dd80df0baa2c0c25c847f0d421594375886917ce025418686330ab20a8c57689fd0e960b1c22f801508120a0408485e906b2057c18c810b012e068c19f811f091e13a208fc7371785025e1c883d7023e073c04b873717f1073e39b8b00821327f41ed86fd027e073408481cf076a042c220872d0e1d110665684e910321aec3998a0115f61ff45df42818a562f7455184410722276c14044099606062405c89ec87af2c9c19183271ee1062657680e70dfa14ac38385e90632073c0858331045606243c8881309d22612198c33112ea286c274430d95da27f43a582c703f2084c4018aa5235602c405c80e7028e14ac38381c904363cf418683310d7a2572198ca231632025c630430d86622bc20e4c1c9061a0e4439b8b54861b1cdc5a641c983923cf418681a3067f1cdc4fd809715ed0c3638782e907220c343e8868b09d2300c2c88c00839307241c8833f023d072639b86391785068e39b8bba816327b439980b0823f1cdc50440df8ada037c2b083d7058e1c5404886690db61a8c29786490c9e0a9469f8a65163e24444fe8381081207242ce83150f660cec0d186d70dfa004c3888aa10ed2049c115811f1465102625b809101290c7e4ab839113750a064e3839112b5039607288da84df19a45d242578d3e17cc1248ad4825306840ce80f90251077e12181de831b0634406416b8b06216c2d7817d099e05aa067c83f16cd02960fe886a809b079c067804d0cd6029469987490b7a0a02102c2050c7a3302026c1e704de34cc028804d125a095c2044313863e116212bc661011e) (ReplayFast.packedGroup 6 0x47c4d84069a5da021440d806900d618d41ee84d3171e17743a789a70d6210fc2c7850c80071c441ac8215021628cc1a3838f0fee029400182c88383042c1c281110bc21c442c0803b039e28cc0038359068e47c40ca832d0426180410a8ae3061e1f3c32f81c1071e1fdc00182288383250c4a386351575065610b8036807729ec1f940038e22001c28191f11636400c0bd8a331d9e00ec037904b07560ed40ca818b211e07048428f69206a07b40019080814325244a180a1128904fe4d289a9027e244a109c5490d9a0cb45ff8c0483df063417c41d594f61e3209dc38502a21dcc1c5411182a21b345b94007800e2a8c55b87371565001e21b8006821f07b41d841098e6a0cda047c61d04cd001e003813480a719c41c186c506fa0adc00a808f077605144028a5c8097092c8f1400781722a8c3888359068e47c4084898d04fa24f43768225021e084c0298007088e1ab40254007a3e21c441a3893d131a1bb41ac827d044a043c10980530212001c1738c051f8d014e1c6893d072a07bc4ca8b890609001e388834706b209f400391f1127a043c57a87cf0cfe197c4c686ed044a084c084862907b617644c580530276265417e898e80a71c444fa91f1127a04241ac90e900a63a8c2218fc480a70e3438f80530246265407c839110820b3a087c98d23e21c4449e8225000e238c1ac827d0216043c4bb81d5022210cc3568766822347c4084823902210c161c882ce83ab27d4071807d09360314074814b026d073e4fa8c0509c1001e21b8007154626320e6c5e3042906060ff83e706161f3c3e8865f039903c60ff833e800f17bc0038aa3021205544fa844701e1001e05c800708d905b61b283cd08b905ae11383430575050e06382e30319001e00380b9026b265439b898881871c448f186c317b60e141b386010d8e02e48f8809d01860074210811ba3322f72061cb23070a01fc28e87bf01a21ce435483b509ba47f400c80f911a5001e5518006811716a40ea81430c6204d2003c0070116001c00e920b0bde00bc014810907261ab43d480c2811700749058d5d0211001e04587110bde0e4c08480070866046c2c180a3070a47c404d80e30302073c602920b0e120eac11c801b21c204d411288a1145e2bca045c5ef0726042400384330236160c390808b10ce1e9405b408b8bde0e4c08480070866046c04584a882370e1436c8881023610c45ed84a9080e20ac0b54007870a47c438987150e36001c241843102da0c121c9c86f0c010e2e38d843106590dee15d804715dd0dde112834921850b9e21482e70892110c8694375886600bc11b43698e6e2f621b0c73719850d7e1d989a486b70d2420e435599ea1cd46784351821e238a1a7c3df085d0cfe0fd8b1c82af032c2458156867703845194335926a2cb42d241e381f21f9c0c581e28663089449d405f935e23a402f8942865f0cbc198904f04aa4142198c243047a415a197d049208e092482643259a7224e2170c34506c9084e1748770804f48448cc4017804e005c10942cf92ba1cdc4aa42a3856a430a07ec0fd09c10a161c0835910422bb4192426d8de21c1c20c852684971b140d9421f87da25e20bbc6691ad2087c0bb41d1850210940e88aed1006469209fc349027d08ee08283688413160c14240c38872030a100c21104110276060809c839f026c28a807c835f1c4c38a8007148d05e60bc8345240619c452d822082ef19a40bb8d6906620fc41104191839e0a8c786824b21a1060638482e082ef278c1a2817881b702e41978176808308042da82eb04da486467b855d0f9e1f2c02081910d064bb46df823b0c8e192c3ca80db0302122416784ad035e4b1a199c2eb040248643e787cb0d064bb455c872b13fd0b2631781ff0bba2bfc185425984b20b22198c1791a590cbe1fa854501250abe3e7865f055e008218fc31f141e28ea18fc61b0c4228fa01ac03500763e42189c3830e8108a631785dc841b09f41898989132e25544d28229041a26a2189c73d061e26444cf89b906aa1c2c2b4416b870a007c0b5427d84fa24ca181c88f0b2d022681e808920b10bde477881485df090c74842419eda3dcc1208e9a85db1cbc84542d9873e349a046c0d1018a06fc0468640859b1b6c40e42c58a462b4459c81fb172d081e1d08206858717942e884e282032c6c4128100852f0d1c1f289ad11fa2e4c4108711000a0e042c48811056a269436486c50a56151c3818989063225e4117810b09860b4427288150cbe06441f1805103f2001447e887915da244c3d589a3036608244b88115052e239a156c33507fe128c19742a587ca057a150c73712990a7e20d889906f6472407c81e2853344f489b84451e150a1e11c822e8503208438886c50de61d2419a854a84fb1cdc4934093908600543348d3f01260f4c189427180aa102c2a383cc84cb3f047e582411d51095e39b8a7c84a32fbc5f4867917d9091e11c907a848b1c24181422197e634b45f280550f0d087e2278be4843b18d45c241bd837a2dd204cc5b90d0a0262107c0970b6d081e48a892903f623fa04cc26d05da026202bc65700ad080e497916e83eb430c5748374838b07142cf41e3824e0494028841a836f0e1c17240138cd21eec00984bf172629ca0b6c83b130d03f6093812301fa121209cc1390465059e1ac83671041)) (q (ReplayFast.packedGroup 6 0x80c49389410f5a0d52018c71106b2011401882270e12011c00a813d15de1d5c07e839d09f500c602280490e220d64018833d000628cc003850323e2478c36186f1009601c46db827d00e602143bd80c701a246d43fd8173026d0216388835900aa0d94001845b081501c609e91e30de201b6003850300a5012e1ac8175169213dc03885e311610126022871123c6119436386c523a22d22022c71106b200c419e8a33000e140c024864d08ca011403681c7009501b685590991da2112422e8036808b089c9428045180a03f409e87210e4a0dec10390a6809709f40ff802080931c441ac8031067a28cc0038503068e47c41ed804900960ebc1d4806b086e01b409e83fb010a042c27b812301f603e41b886d904fa193416782f3253e0abc2988881040e08342004085809247c43888003009601ac1da8a3300da0fec5c5800706b200c419e8437027a09f403980b3029a140c32683db0122208c05080850f9e197c8ec89990bb2266a050c00723e220e44a0409184fa1f3439f8085128617644a2408584fa1cc415c891505be1002039c8e911ca23ac1e288da80db10dc8f8871100d601241ac8031067a001c28186ad1466001c28191f100da193401b81950a66269420a822521b9012e02591f100d710dc11c404b86760126388835900620cf451980070a0647c4113837d13ea11440248777086e04f40a1839d23360314075827704720cbc03983791a4e0e3403582bb0e4213ec085804b010a080c0d5825501010216519871106b2249c0ff88e0809728cc19791e30dc21c441ac8031067a001c281834723e2012c02f89271282107417487cb0faa0ca4326887d134901ae0188a33000e1c441ac91f100d501ce38891f1047200c4519800706b20e8c1dd838300d7081c025805f00d301cc493405f8b5a429a025c44d2006142c8504031809615ec018404b94f61c441ac804b000e140c8f88b35000628cc2428a2d09f61c7c091817500620c6c298880300be13ec281843700c208dc0cc88cb0edd017e29886d9075e220407b81ea809715ac516827909f5010612080411d1e093c7b1404184b60bba01dc3430351000e3888359000609f2018d28b000d000e38883590062017c001804b0429000e02f84370062010401d8003000e140c22b806900d619ac5ea82e3092a039c25e801d023501ae8f8871104720ea41ac80071466081c281834701ee05240358fbf211e41dc8018327123d01ce09f894080d3115c21b8031008200ec00189cb23e21c441ac80071466081c1a3806900d701ac48f80a080d704fc249852d0f9e25ec487848d12f901a6519871106b201ac0fd841f1f9e09547f5405f8062010401d80031466001c281871106b247c4051805f00d210dc0398fbf123e1a1c0d18415044a42841ba907680e707ec20f8fcf04a608f4753877d1f9101ae7df9085083e0b4c0b04069800e140c8f186f10136014a02fc0070a061c2421b805382aa00da018c03b000601a40358031063a478c8d386f10e220d6417080070a06028c339805300be16ac048815511923fa202fc0b7006d00c6576803b0ce601a4035805303f20c741c180411466001c281871106b20d1c8f891e305c21b2436286f10366367422e8bd71b6e0f6c24b83f700622bbc5ee845b03ce0ed41d480d1021a0b5c06a82cf00be0bac183855d1379014e1c180070a061c441ac91f1044e027c384801506f6014c8f1406b8ce60e0c003806b044e091415d80eb0eee140c8f186f101fe089c24e406b8ce60c74020803b0006001c281859f10ce01aa036ca33000e140c326840c80d728cc388835923e201b403591e280db303c0ff91e3123e1bc434382250c3a091a035c6f11466001c28191f100d607fc11c820504c901ae00385030c9a3f02034c673070601661b391e2808300ec001871106b21b641c285850cba01640208895063a02a41da819f1b6e0dba020c00300b216148f88711000e140c1c281010db219742f0803b14660d641a38069040e0b3c17592190f961f44976868b010a01ac26180411226242c48a89190a5a1bbc1618bb080830b3c01092190f964bb4042870b05d617ac0368041066621ea036c437136d01ae4bd890f12fe21d40204069842a140c0348fbf181a3e742838fc1097601841e883cf0389018625d87588077000c3888359024e016436c803b00c201b42c28073068e001c519810b0cba01a4141860100d602962d8852d17a1018636c8bcd01520dbc3bc83b500c101ae38883590006049c2c280590db219740858a33000e0d1c437806b0c0a01a2039c127044e4b94094406b8db21c441ac803b214901a60fd81ff0a82295c4458b1680b3001c281813b0ee6028a01dc1271182200c6db80731799000e3888359000601a40ba803b06960144427403b8e22000c0348b4900761604519800706b247c436c803700d607fc103894307060c4c02c821280d700dc53d8581039e001c2818b45016210dc35640698b0235c2001c6d9070a197400185af02fa21dc24c91888007001c1c281110bc200ec51981c1000600dc02cc533134608744d3400383820ba408591f10e221b6432e887f041207742c080070a060e1408081110bc200ec0e78a3306b20d1c19682130c020854001820705d21bbc8018ecf06b6016409981310f9e1f2c167865f0faa088c03489b3122a) (q (ReplayFast.packedGroup 6 0xd8465c4067858e275202fc445087a3c4a02cc471045501461f381ff006a060435986b50bb637b41a94035806a16c401a8e0c809f0e043818588806b0a941f2834700b2017c1c0806917260ad414b81430b120d0c0f48225006a3bac30e8074806b01ac152806900be00140018547068e2e4c14b88070d92214403381e9044a0f941c082b50b12050c1a1822f075a01640288aed144a1b0c1428601081e02bc0bd843904c600d4027406b854a01a402f8811068e2e4c14b81e9044a16240a1834307ca1d141c082b51d5e098c805406780be01a42c483471726050c1a183e510221d141c082b5054a0464186824d04c6019a034c2a5069a11d2033c3231d5d01861c08061076d0166152834d00b20f941a3847504fa0a045c98865100e00141c0838710fe0a5c10087030d920c64143810b022a0b441158003000a201c3628d3f07b6151c29581f903261cdc4c2897505ee13a2030c41b066a20c202fc27d00b301641a483e5054101661a483e51281015e2c68593179100ae26d86db005602ea027c06f20a1012e1c083590fa60a8a024c28d052241fa000caed070620845c986c5225600041df8049002a2de400582f880932bb417c8b931a7244ac11c90c3049e3c0a000cd3917262bb402782390092000c41086c30db244ac027805905521f0c3628b9315da0b742b187a105e20eb41c18d390472430c02586f30dba017c21c80010be63c2480c90f9222a3e2c127832700ad00061c18aed1726000c41086f30d86013c02c82a90d8a0b742b182f10db21f0c02f80011375017e14d8b0309e2200421140018706208400182dd2256013c02c82a90d861b643e1805f1a721bcc36e86c517262bb42b187a105e20eb411c804b10fe1b243638001070e05143ad818f03722972000c0030a8e10e486186d900c2214424f87e503c6076c8da81ad011a01fc23181ab1f0e44cc78280d708760002030c0030a8e1b641c183650eb6287c34385d5179a06ac24182710e1e1c14192405f8db2469c2ea85a280b32e4c69c823915da08fc17c404f809644ac41086c50d921b0c3798d3900062e4c36c8aed070603a41cb86dd0472027c972807d062e2de421c854708a6013c1d6805f179a0164333869503ea018441a84d70525018634a90c3225a018412187c880c30f0c1768be880bf430c8da869903ea44b43438fb91faa077c7e94059875a430c43f81d7062a034c2cf81ab094e1c3c888908b22324474121822c809f03a48cc809f07060edc0b582b1037a1c8440292ba8097089c69c8b930472012c11f82a7045d012e57682f8809308bc17c4047a26217d488e403b849e28ca018c385073e058c16c819b033a2b1c4f08372804f1c8c24c8b71034203e40c44007803e0a7a001c4370e22000c1138067004e28cc1ac834723e2001c0a1876f0eee0d0c01889df040e00841ea861d011e42b484d8fc3044a02f2018c7770075001e8f880070a06000c1be8a33006245ac81285070a1245bc8ab80611196202a018c35f0c46171a005c00b0c3a188c4d9400b935e18bc4dc4003a3e21c440038003004e00c4005806b14660d64023816d15f1011e28180a3080e02dc3fb838f0c5e04248a7400ba3e201ac38880070a0600c40368047009e01240138a3306b2140c070920308b60a5428e800b0095013e4258bdc8093011c0188a330e220d648f88068808f1c4401383590ce2478c8f886c516f23674036827d0a020fac1ed86e1006228cc003850308b60a545ee8413164614740638849008e0124025c04b0a5a0722025c98112fa26140e986230b2245d2024c9791282269c4d489a509860ba42ad85b90c4620f2023c71106b209f40fc91e30d9200c40138007068e0ea42b18083059e48643e8868b014a45a48e789790b222612018c02700061c441ac80310cd2478c43386c5060634fc0238a0d0855011e01891e30d8a34fc33480070a060fac5f380e6808b051c0dd88028063009c0018031080e01141e3845a808b1c441ac8003004e00c420380070a0605b48f186c50d9247c45198347081e006c027823713be03841da827d040e056c022845b16461efc235805f059625e44d389a312e21ca43b5404592063b3c12790768063117401380031466001c3888359016e2bb410a850301461fdc0fe9097066e1cdc09640278062075402280310b060e148f891e3073a1b2436286f106ce16bc5168047044e27d43bb928525ca0fa4060851516e208e429e802706d607da023c0070a06478c378805300620e742d781170b0628b41f480310b060e148f183670de21b1436480451466001c28191f117ba116c06391ad00d607dc070829d05ca0dfc06140458062160c1c2804514f612142f18058808b00c40ea871106b20d940018055081610dc10c81e503ce077401885830db20854189828903f247c40038503070a04040bd8a33068e478c1ce86c30dc20d9c2d78b8703c20aa4022825d052a1a5408583db0a06011c2418049009622a48808f2b057a09ca025c5030cfa069406f8107040a0b2413d82e90d020942024c1ab0fe9011e28d882c808b00c42c186d90e220d6410a831306ca000c02a840b086e478c3618b87073a16bc085838506ce0aa410c81e503f247c40038503020228cc033809f0686114406388cb08fe147c02281ab01020924871404594661c441ac834723e2) (ReplayFast.packedGroup 6 0x47e07491b5069d01a603485930281042e895810b1e0503ce07a80f305e9046e821916f0aae459208ccf1d0aae3c8a082c00f02ad03e688b8f03006e446a074caaf13d502be1c2843080f3075c03c407f81ae01fa024c0492245024e07c8b3c808b0114521406f9fc23fb42ab8faa80570014338802a80a74174832810b1d7d01268948557207100461fc83f1080a21fc4fa805309d602d403a875307f227d402986cf023221fc03784eb011613d42c186ad07fe10141c2884707de157c2f18093020a004407480490e1a029c6a38a330342227c0704049821a031c42580af01c2012452f41198cc6211a04cc2cf11d6236447988db013223b208bc6f119ae16ec16081390e320e7403a4049973a042c02440a781aa029a05bc109022e02dc44d411780260bd2084c109020e004c4628ce4822b041c6814111822202dc0848a7e82232a040838be0821b042417c4037887e00da085c445006d04263148036820f18d401b40ff887a00da07ec44b006d03ee20a803681eb18ec01b40f38c5a00da077c555090103ae2aa848281d315548fe406b8ae601aa073c57500d503962b8806a81bf118c03540db82d201aa06cc4d900d5035e2bf806a81ab15ec03540d38e2a01aa056c0cb015900c60eb8030817b0e040b340118386004204ac6cf0129012605e80491eea0a2c7bd404980920a3a067d0eb21be155c81b40c38602173403a40c1842a040c1038ea1049e3eda02ec08100b902f683f8f65051a420a05dc81f00d502de30d80368167132c035405d80ba0862058c3bd00d502a60678074814f147c035405593ca01aa006c92100aa1e04598800d0431029625e809e81470c7c01b40a18e420bea01ec03d0f05027e01e846e812f00f45e94095807a1912049c03d03e5024601e8880811f00f4304408d807a2cba045c03d082d022601e87b2810b00f40f8400f807a003a041c03d0fb1020601e91aa80ff00f43934075807a1b5a039c57d00d5016601a805880e31874898406f87e21014353406d807a1972035c9a10e6e265a033c4870d92201a02fc01d23890166112804a809b25e431c8926807b270401e40458656292201ec6d908e900ae0bc8d2c802f00f40d38d868027004c3448045002e01343dd84bf005602e42d3404d8026005c0e581bf0bd1011600b866900fe10dc2898be4802734e45768017002602e406d807f173e232c3dd84bf0c6e083c34d4013802e19a4001816f00260114068826e808b005c3348a408027005c00180130a9619a40b7859b04dd00ae13780168027004c00180170cd2150c2cf86ab075e2c0a009c013002d009601a8a32802f34e442182e315da19a402f813d0172036c03f80670472005c1ac85890702201c43f82110402059c36386c9005a214403980f513ba01b4038846308f6025c4078359009e28cc1ea822b006a022402580d9176d005e02f80b91a72005c022806a802f34e4334805f017201fc11c884315da036c033813d0db6005c41480f3146600d4015812700d60054401802510420b5486186c717e202fc04b819102e2020a012c6690db60ea43d98097004900ae1c28a3d137d005e519803500be0134036813d1a7202e403f8aed0056021440188c11086005c33480db00ce0b8c03785b7012e159c40783a900b101be69c805f017201fc3348a72809b00ac4218aed00be34e405c807f010a005c04a920300e604f440188c10cd208e406d806705a21b6c18a804d003e1f1c0eb869b121a0d1c519827d0172029c167864d01de17c448b402b805601ae334805f000613fc22a8d39017201fc11c803395f228ca015c05f0196210c17180d1071234e405c807f047204f4001852b15da07e404983db00560ea4971801f146609f411580350066430c19883d48057017c05c8d3900fe04f457688030cd2032c42182e301a20e248e392030f7612f4392871b030e08e400182d10db62e24035831500561c1c5198035017209f405382cf0c9a03bc387890a80d719a4065805f10860b8c068838915da471c0c38b89017234e403f809307b604f40fc80030a560b441fe834700d609f4053822b059e03bc019890e80bf00dc3348aed000a01d41188d390006210c519806f074a0ea44108b9304721bcc1b3847700bd01be51980350cd208c4001806f10421bcc136406f9a7221fc5768669000a061c03a82310006210c17186db0e0e0ed404580810a9602345f2817f00de03441c487bb05320bfc13a840300121ecc3008497024e023c2d484670a51023e420813701c901be3348d3900062bb40028075030e022c040854b011a2f9442183af0e0e023c368850100de29ca047c0050006022c040866915da01d44688d390db6061c2a5808d17ca1c1c36b85bd14e502363348477085a144446882cc811719a4576800500ea34e400180970b6e022c23b807f0a860882045c8430db619a469c8231146600d404687b3075e2bb41da80030e0e0b8c5f2823900be150c1e585290b5201c42c382db0115017e2a58b0309e2193402f8594811b0b541d481ae80df2bb433481870db61c4c58285b7110212443e2405f80be01ba042c669057e29ca041c60708e20c841524081855a074203fc177086d01d600e920314b60d144b040738a3a1eea038c2351bca118a037d0dd049e3c62036c13d01b6161a035c52b043e109c01983c880d3)))) (q (q (ReplayFast.packedGroup 6 0x3a41c28583002234e400a8707086200740688031016a027c016c02d006e452a016c02d01fa03fc78a401d93d6000c2a38583070a10c4008801d229600bc01bd157006e3c92017c9eb003a00fc3b680030a8e160c1c2801508621c1c0748d39020200440bd8005007a0d7483290251e4a03743cd926f117e410c06d87e1006a45ba00ec9eb0006151c2c18385086234e4008801d005b3c3c519824f04b643549079094803b27ac00185470022160c1c28015086202d401f876d0e0e03a469c8101000a03f407f8eb31e2a0f0401e837f021a011c017802d003a020c26682331dca00e44528105038900e60748f23014e012411d836d1e163bc419380570071011e4f580e90a8e0f042e48f23006a029a01ec0e9078202d4052803d0b9210cc0538049012a293c054403f93d6005469c83ab10fe076400185470b060e142188707002203a402387e1007e012c16080b501521b443088dd503da018c5c48a4f0091012e4f5803f01d2011c3f080030a8e160c1c2843100220f0402489eb000600543838d390022160c2a380e9031611cc60386d10daa293c087863e8093046c024804b01fa046475c404ba28a155c81f40499e4603f48a4403f93d603a402387e1002a0ed400185470b060e142188d39007e0f04219894f06ea301c354818b0236043403487f505f100fe01f804780220394058403f93d603a400185470022160c1c284310fc2009a00ac9eb1a7200442c183850006151c074882117261b1c239803f00da02bc00a81b503b206c40728b23106a009a00ac9eb0022160c0018547015e2e4c69c838501d203440eb84350772072c00a8027806a009a01fc9eb0b06004441086c708e604741c28367007e075c1dc83bf0386227c0ce403f93d6160c00888210d8e11cc08e838506ce2e4c69c80030a8e03a401f83b9077e06d48c9889f0ec62014012800101f2019400f403f93d6160c00888210d8e11cc001854701d201dc07287e1005300d48a4916f01fa3c8a00ac385002202c407283b90176005402a40279e46452401b9154802327ac2c1838500221dfc0018547086202d2008c9eb000613d42758583070a151c00280e90e3234e401f87070022009c33885bb02a2198c1a08117102e007c03a8085011e0c02013c9eb0006151c01380050b0613ac38c803f0e0e01740148385086234e40078086804f27ac00880291a721c642c18385000613d44268b910bf60dfc04e8a0b03421aa43498078802327ac001803f0e0e13ac38c8d39011600a40138011008e004c2f182b305f1011e4f580270022000c01f870709d61c6469c808b0052160c1c28547000a017415982f90bf6011a014c9eb007e000c27a8583070a151c00283b50051011e4f580030a8e1e04598803f0e0e34e438c84eb0b060e14002809106fe0234061402793d6000c01f870709d61c6469c808b0a8e160c1c28431000a0ea41d58027146603842f1800c802327ac001803f0e0e13ac38c8d3901d2151c2c1838508620404008808b008d00464f580e90b0610c400985df00223c92023cf2502223b9478583271d6500fe4f580e90006151c5c986ad0b060e1401284310077042c88d40298342009c44b400793d61a240128006802b070c3f381b4800f27ac3e983d5000a27ac51589eb0bde08e401d81230a8e0054003869904ee032c06884bd25c600fc44c83430c6e27ac86188210002011c36382e5045e02ac09881db032e078c0354007824627ac2a380070d36208436286c9005201244f588210d92004c2a38381009e162400088510122116424384910fdd001e4f588210d9202b49718001000d01264f580130d3606343cb8335175100a64f58013097a2c8c28e869b031a00bc01487970caa2cb469d827e802b0054886403b93d617bc11c80490e22430c229912b0be600ec78440498bde08e40fa4035806a097c4d640358b2604b200ac05900b604e40338015006a095a00ac9eb10221f4c1c683810772016c02483b701da20d400a80590272019c1b480611646011c025406793d6204402d838d07020ee41db80ed009220d400a805900c21f4c5428be917c600d4038406180ae1a345ef405993d620441c6838107720edc0768049106a005402d86dd0fa608e4387813100b201a200ac9eb025627ac00a80d707020e341dc88510316235c035401593d60e0400280030a8e04e403389eb0b1227ac1c68381076e034c154877f00e601844f5838d07020edc002800310221f4c0248b23002a04e42a3814e809327ac1c68381076e001400185470772204402488af037204e407380df0daa03645d48851090e082c09240e793d60014001838d07020ee40248139102222bc2a380e7140e16248f589eb10220e0402d86dd0fa608e41c6813d0001039e4f5806182562142024c9eb071a0e041dc81d70fa6016c43f88110dba08e41db80ed117604e4030813b0976208436488510fce065c0738049027b00d4152813104c104ee4f58139071a0e041dc8009076e03b4002813b05ca180440386c90b12013c22c87ef10a104ee4f5838d001204ac4f5838d07020edc1dc8ba910a20aa40cb877e827327ac1c68381076e0ee40768005002606da099cb9313d504c609883e1156504c62c58593159104b62c6898882471c444f540e5816603540c581d900aa20d407240a78166029a03fc38500fd) (ReplayFast.packedGroup 5 0x466c094400b93d61c7438b8d39016a026c03e8d5b02c900164f580030a8e00544fa80b513d60014001801b06ae03a42a3800b001a00ac5768a3301ea041c4d9400593d6000c00d835701d2151c005800d005600541c185491662051c00284f10e0e13ac02e88b1051227d427a800f00220cec1558016802327ac001801b001a2bb40058707002a13c40088547000a46d408f87ec802f28cc0ad80410206005c812400d93d6002c00a80030a8e006c3838357000a28cc4f5854713ea13ac074800d07821ffc6e180a7019600d41b18027001e11a2006c9eb022e08541038021020e42a2005c9eb00160e0c0018547002a006c4fa870706ae13c427580b515da152404588a7001a021c4f5800300360d5c074800b0706151c00a89f50d5a02d42a484f1114e1c1c006853115da1a54275808b116213d400883b50556014c519802d020601040ae8019030620dc022400b93d6000c2a38015003627d438384eb000a002c06480b5004e007407b8013040e02dc854401d93d6000c2a38005002a13ac00d8707001603244fa8357047202d401380d101c207ba005c01d13d6000c2a38005002a006c2788829039a0de438384eb00520ea4519802f040e42a4084800a805f0fc42028db1030a0ce2014c9eb0006151c0028015003613c441481cd06ae08e44f580030a8e00544fa833a803b27ac00d83570006151c00a89f50e0e13ac002887f016a022c00e833b004f200c04087ae803b27ac00d835700061c1c00a84eb0a8e27d400e80b5002213c428c84f5076a0ebc0448a33004e177c33180750132044c09b402793d600540018547003627d407486ad00a60d5c3838005016a0234275808b002213c428c84f5042a2cc43c082070182010406190a903060244051401d93d6006c1ab80030e0e0054275854713ea02d4045800507fe0854019401b93d6000c00a8547004a27d44f580150006151c0748b930d5a00ea00cd299132226e407d9160802b27ac69c80110006151c00280e9002a038c602920b00fa2c9404d8d5b1b361c24058801b003203140638d91167a08cc01384730d9a1b4431384fd031a007414483830a62152407782f9065e00b401490a8805b043407981148053033c812806f047a069c6c58f80804f27ac0018547002a482c03e8011018a30140588019167a1c246ad809b01c6001439080a109fe1aac00ec2f9040e04bc85480f5020e28fa00ac01501aa03a43f089eb01d2000c2a3802901a900564f58d390022000c2a3800501d200b41e0834f0976029c06880150092024c239401593d6000c00880d101d2151c059814b0fc201241e08026802327ac0018547000a)) (q (ReplayFast.packedGroup 4 0x40048357068e00340038017040e008490c82cf003e0964330807f002a187448b87311289005e57680118b8e002e39e8308800327ac69c81330016001400380010d0e28cc006891f00220dda000c001146500460998238800327ac000801709860094099800b001a000c29584e510321c2c69c8239218602fc588815e800327ac012800113d60044002815919122aac00c8007004a002c093800d162607ec7dc821500260c4200cc007000a002c00c401193d6002c006801101720d444f58011017211b44f58011017228cc003802500160014093800d0026000410a80f11f7100661ec804c8017006439a800b0ea200660058268802b27ac00680030a56008a008c9eb000a0a6a005c9eb000a0a6c4f58b930172002c0078135002a005c00883d4802f0014208401593d6004c010401193d6000c29585b315061874519400f92ea1cdc4b8400b801627aa006c00704f9002e0048600800f27ac1ac8006801327ac00287170e321c6c06980bd001602e43f0800d024e00241b18b3b04d60b3c0a9821a801327ac00680cd0d86208438d8719017a0014093800300161b2c69c8455044e1404252800f00f600241d4921324da2724021400981a61c7438980090776017c075400f875646d4090400d93d61c6c38c80bd0e3a001405a82270eea) (q (ReplayFast.packedGroup 2 0x27ac00380050002049c10d826900262bb41628003842a3ef2000c9eb00020024300800b118e27ac00080090c0216c2000c005082227ac0088013001e000c004852b00021f3c3e8865f0d16005404b80d71b2e0f9c010401593d628cc00680030a56001c103802100a20f9c26f400193d60044009800f1466) (ReplayFast.packedGroup 1 0x21cdc004400193d6001c0028001024e003402685b100262bb42a080028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35585 : (runProg 6 (evenMask 217) (s35585,get4 s35585 0) p35585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h84 h87 h96 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7206,(R u1 Z4 1)⟩,⟨Z882,Z4964,Z882,Z882⟩,⟨Z1756,Z5542,Z1756,Z1756⟩,⟨Z2655,(R (R Z6382 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z194,Z4056,Z7508,Z194⟩,⟨(R Z1072 u87 87),(R Z5097 u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1921,(R Z5751 u127 127),Z1921,Z1921⟩,⟨Z2830,(R (R Z6688 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z7685 u116 116),(R u65 Z427 65)⟩,⟨Z1282,(R Z5228 u112 112),Z1282,Z1282⟩,⟨Z2188,(R (R Z5852 u112 112) u127 127),Z2188,Z2188⟩,⟨(R u64 Z3088 64),Z6841,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z657,(R (R Z4865 u12 12) u76 76),Z657,Z657⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5396 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2391 126),Z6128,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z6990 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7263 u116 116),(R u65 Z26 65)⟩,⟨Z919,Z5019,Z919,Z919⟩,⟨Z1792,Z5581,Z1792,Z1792⟩,⟨Z2672,Z6448,Z2672,Z2672⟩⟩,⟨⟨Z288,Z4313,Z7548,Z288⟩,⟨Z1109,(R (R Z5137 u84 84) u127 127),Z1109,Z1109⟩,⟨(R Z1974 u104 104),(R Z5782 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2908,Z6734,Z2908,Z2908⟩⟩,⟨⟨Z486,(R (R Z4785 u12 12) u76 76),Z7753,Z486⟩,⟨Z1346,Z5283,Z1346,Z1346⟩,⟨Z2236,(R Z5870 u127 127),Z2236,Z2236⟩,⟨(R u126 Z3207 126),(R (R Z6874 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z704,(R (R (R Z4882 u12 12) u76 76) u127 127),Z704,Z704⟩,⟨(R u96 Z1585 96),Z5415,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2449 u112 112),Z6188,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3488,Z7054,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R (R Z7378 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z973,(R Z5046 u127 127),Z973,Z973⟩,⟨Z1826,(R Z5690 u112 112),Z1826,Z1826⟩,⟨Z2719,Z6524,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z4630,Z7588,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5172 u84 84) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5806 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z6791 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z538,(R (R (R Z4806 u12 12) u76 76) u112 112),Z7799,Z538⟩,⟨Z1391,Z5307,Z1391,Z1391⟩,⟨Z2270,Z6004,Z2270,Z2270⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5463 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6256,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7092,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7477 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R Z5069 u84 84),Z989,Z989⟩,⟨Z1876,(R Z5716 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2800 126),(R (R Z6612 u40 40) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4741 u12 12) u76 76),(R (R Z7623 u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1224,(R Z5190 u84 84),Z1224,Z1224⟩,⟨Z2151,(R Z5836 u127 127),Z2151,Z2151⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨Z626,(R (R Z4840 u12 12) u76 76),(R Z7832 u116 116),Z626⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5366 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6064,Z2323,Z2323⟩,⟨Z3372,Z6942,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z4929,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨Z2596,Z6324,Z2596,Z2596⟩,⟨Z3591,(R Z7161 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3674,Z7224,(R u1 Z10 1)⟩,⟨Z899,(R Z4972 u112 112),Z899,Z899⟩,⟨Z1760,(R Z5558 u127 127),Z1760,Z1760⟩,⟨Z2659,Z6400,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4105,Z7522,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5107 u84 84),Z1076,Z1076⟩,⟨Z1931,(R Z5760 u127 127),Z1931,Z1931⟩,⟨Z2839,Z6713,Z2839,Z2839⟩⟩,⟨⟨Z436,(R (R Z4768 u12 12) u76 76),Z7727,Z436⟩,⟨(R (R Z1311 u30 30) u58 58),Z5253,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2198,Z5858,Z2198,Z2198⟩,⟨(R (R Z3118 u116 116) u128 128),Z6847,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4869 u12 12) u76 76) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5400 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3443,(R Z6999 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7293,(R u65 Z30 65)⟩,⟨Z940,Z5031,Z940,Z940⟩,⟨Z1803,Z5658,Z1803,Z1803⟩,⟨Z2676,Z6464,Z2676,Z2676⟩⟩,⟨⟨Z293,Z4356,(R (R (R Z7559 u40 40) u104 104) u116 116),Z293⟩,⟨Z1115,(R (R Z5147 u84 84) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1990 7),(R Z5788 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6745,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4793 u12 12) u76 76),(R (R Z7760 u40 40) u104 104),(R Z490 u76 76)⟩,⟨Z1363,Z5290,Z1363,Z1363⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u64 Z3219 64),(R Z6879 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1637 96),Z5420,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2453 u127 127),Z6204,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z7400,(R u65 Z65 65)⟩,⟨Z977,Z5051,Z977,Z977⟩,⟨Z1833,Z5695,Z1833,Z1833⟩,⟨(R (R Z2743 u54 54) u61 61),Z6544,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4666 u112 112),(R Z7595 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5817 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6796,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4810 u12 12) u76 76),(R (R Z7809 u40 40) u104 104),(R Z544 u76 76)⟩,⟨Z1396,(R Z5312 u127 127),Z1396,Z1396⟩,⟨(R Z2289 u112 112),Z6020,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3321,Z6907,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R Z4904 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5474 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6272,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,Z7103,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z157,Z3875,Z7483,Z157⟩,⟨Z1023,(R Z5073 u84 84),Z1023,Z1023⟩,⟨Z1888,(R Z5732 u112 112),Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6644,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4745 u12 12) u76 76),(R Z7628 u116 116),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5197,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5840 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6815,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z635,(R (R Z4846 u12 12) u76 76),(R (R Z7843 u40 40) u104 104),Z635⟩,⟨Z1485,Z5371,Z1485,Z1485⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3378,Z6955,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4936 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,(R Z5502 u127 127),Z1740,Z1740⟩,⟨(R Z2610 u116 116),Z6340,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3608,Z7167,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7245,(R u1 Z16 1)⟩,⟨Z910,Z4998,Z910,Z910⟩,⟨Z1764,Z5562,Z1764,Z1764⟩,⟨(R Z2663 u116 116),Z6416,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4124 u84 84),Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5114 u84 84) u127 127),Z1088,Z1088⟩,⟨Z1955,(R Z5769 u112 112),Z1955,Z1955⟩,⟨Z2854,Z6718,Z2854,Z2854⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4776 u12 12) u76 76),Z7738,(R Z461 u12 12)⟩,⟨Z1316,(R Z5267 u127 127),Z1316,Z1316⟩,⟨Z2217,(R Z5862 u127 127),Z2217,Z2217⟩,⟨(R (R Z3123 u116 116) u128 128),Z6859,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z683,(R (R Z4873 u12 12) u76 76),Z683,Z683⟩,⟨Z1566,Z5404,Z1566,Z1566⟩,⟨Z2407,(R (R Z6152 u40 40) u104 104),Z2407,Z2407⟩,⟨Z3454,(R Z7014 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R (R Z7302 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z958,(R Z5037 u112 112),Z958,Z958⟩,⟨Z1814,(R Z5671 u127 127),Z1814,Z1814⟩,⟨Z2680,Z6484,Z2680,Z2680⟩⟩,⟨⟨Z297,Z4397,(R Z7566 u116 116),Z297⟩,⟨Z1123,(R (R Z5156 u84 84) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1996 7),Z5792,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z509,(R (R Z4797 u12 12) u76 76),(R Z7766 u116 116),Z509⟩,⟨Z1375,(R Z5294 u112 112),Z1375,Z1375⟩,⟨Z2245,Z5972,Z2245,Z2245⟩,⟨(R Z3237 u61 61),Z6887,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4890 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1644 96),Z5427,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3519,Z7072,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z7421 u116 116),(R u65 Z69 65)⟩,⟨Z981,(R Z5055 u127 127),Z981,Z981⟩,⟨Z1848,Z5699,Z1848,Z1848⟩,⟨Z2758,(R Z6564 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4726 u127 127),(R Z7603 u116 116),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5182 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5821 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6803,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,(R (R Z4816 u12 12) u76 76),(R Z7815 u116 116),Z606⟩,⟨(R (R Z1415 u12 12) u32 32),Z5322,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6032,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4913 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),Z5484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,Z6292,Z2563,Z2563⟩,⟨Z3569,Z7128,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z3979 u12 12) u76 76) u84 84),Z7493,Z164⟩,⟨Z1044,(R Z5083 u84 84),Z1044,Z1044⟩,⟨Z1897,(R Z5736 u112 112),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6664,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u12 12) u76 76),Z7636,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5207 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z5844 u112 112),Z2173,Z2173⟩,⟨(R u121 Z3046 121),(R (R Z6824 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,(R (R (R Z4852 u12 12) u76 76) u112 112),(R Z7849 u116 116),Z646⟩,⟨Z1496,Z5377,Z1496,Z1496⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3386,Z6961,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R Z5508 u127 127),Z1746,Z1746⟩,⟨Z2619,Z6356,Z2619,Z2619⟩,⟨Z3613,Z7178,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7256,(R u65 Z21 65)⟩,⟨(R Z914 u84 84),Z5008,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,(R (R Z5571 u112 112) u127 127),Z1788,Z1788⟩,⟨Z2668,(R (R Z6432 u40 40) u104 104),Z2668,Z2668⟩⟩,⟨⟨Z268,Z4197,Z7543,Z268⟩,⟨Z1103,(R Z5132 u84 84),Z1103,Z1103⟩,⟨Z1969,(R (R Z5773 u112 112) u127 127),Z1969,Z1969⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6726 u40 40) u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4780 u12 12) u76 76),Z7745,Z476⟩,⟨Z1337,(R Z5276 u127 127),Z1337,Z1337⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨(R u126 Z3197 126),Z6866,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z699,(R (R Z4877 u12 12) u76 76),Z699,Z699⟩,⟨(R Z1578 u32 32),Z5408,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2427,Z6172,Z2427,Z2427⟩,⟨Z3469,Z7031,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R (R Z7357 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5041 u112 112) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1818,(R Z5679 u127 127),Z1818,Z1818⟩,⟨Z2684,Z6500,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z311 7),Z4500,Z7584,(R u7 Z311 7)⟩,⟨Z1127,(R Z5167 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z5797 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R (R Z6774 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4802 u12 12) u76 76),(R (R Z7782 u40 40) u104 104),(R Z517 u12 12)⟩,⟨Z1384,(R Z5302 u127 127),Z1384,Z1384⟩,⟨Z2253,Z5988,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6892,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4895 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5453 u127 127),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7085,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R Z7451 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z985,(R Z5061 u84 84),Z985,Z985⟩,⟨(R (R Z1867 u104 104) u116 116),Z5705,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2767,(R (R Z6584 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4734 u12 12) u76 76),(R (R Z7613 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),(R (R Z5186 u84 84) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z5829,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6807,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4822 u12 12) u76 76),Z7827,Z620⟩,⟨(R u96 Z1433 96),(R Z5356 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4920 u84 84) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1706,(R Z5489 u112 112),Z1706,Z1706⟩,⟨(R Z2584 u58 58),Z6308,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4024 u12 12) u76 76) u112 112),Z7498,(R Z190 u84 84)⟩,⟨Z1054,(R Z5088 u84 84),Z1054,Z1054⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨Z2826,(R (R Z6676 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4756 u12 12) u76 76) u84 84),Z7651,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,(R Z5848 u112 112),Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z6835,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z651,(R (R (R Z4861 u12 12) u76 76) u112 112),Z651,Z651⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5389 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2347,Z6116,Z2347,Z2347⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨Z864,Z4955,Z864,Z864⟩,⟨Z1752,(R Z5535 u112 112),Z1752,Z1752⟩,⟨Z2634,Z6368,Z2634,Z2634⟩,⟨Z3645,(R (R Z7197 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7211,(R u1 Z5 1)⟩,⟨Z885,(R Z4965 u127 127),Z885,Z885⟩,⟨Z1757,(R Z5544 u112 112),Z1757,Z1757⟩,⟨Z2656,(R (R Z6384 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4068,Z7515,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u87 87),(R Z5098 u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1922,(R Z5752 u127 127),Z1922,Z1922⟩,⟨Z2831,(R Z6704 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z7695 u116 116),(R u65 Z428 65)⟩,⟨Z1288,Z5229,Z1288,Z1288⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u64 Z3089 64),(R (R Z6843 u40 40) u104 104),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z663,(R (R Z4866 u12 12) u76 76),Z663,Z663⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5397 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2393 126),Z6134,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z6992,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R (R Z7273 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z922,(R Z5020 u127 127),Z922,Z922⟩,⟨Z1794,(R Z5583 u127 127),Z1794,Z1794⟩,⟨Z2673,Z6452,Z2673,Z2673⟩⟩,⟨⟨Z289,Z4316,Z7554,Z289⟩,⟨Z1110,(R Z5138 u84 84),Z1110,Z1110⟩,⟨Z1975,Z5783,Z1975,Z1975⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6735,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4787 u12 12) u76 76),(R (R Z7754 u40 40) u104 104),(R Z487 u76 76)⟩,⟨Z1347,(R Z5284 u127 127),Z1347,Z1347⟩,⟨Z2237,(R Z5871 u127 127),Z2237,Z2237⟩,⟨(R u126 Z3208 126),(R (R Z6875 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,(R (R (R Z4883 u12 12) u76 76) u112 112),Z705,Z705⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5416 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6192,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R (R Z7390 u40 40) u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z974,Z5047,Z974,Z974⟩,⟨Z1827,(R Z5691 u112 112),Z1827,Z1827⟩,⟨Z2735,(R Z6528 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4646 u127 127),(R (R Z7592 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5173 u84 84) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5810 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6793,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4807 u12 12) u76 76),(R Z7801 u116 116),(R Z540 u76 76)⟩,⟨Z1392,Z5308,Z1392,Z1392⟩,⟨Z2271,Z6008,Z2271,Z2271⟩,⟨Z3318,(R Z6899 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4901 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5466 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z7093 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R (R Z7479 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,(R Z5070 u84 84),Z990,Z990⟩,⟨Z1877,(R Z5718 u112 112),Z1877,Z1877⟩,⟨(R u126 Z2803 126),Z6620,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4742 u12 12) u76 76),(R (R Z7624 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u96 Z1228 96),Z5193,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5837 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,(R (R (R Z4842 u12 12) u76 76) u112 112),(R (R Z7834 u40 40) u104 104),Z628⟩,⟨(R (R Z1470 u30 30) u61 61),Z5367,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6068,Z2325,Z2325⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R Z4930 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5498 u127 127),Z1724,Z1724⟩,⟨Z2605,Z6328,Z2605,Z2605⟩,⟨Z3593,(R (R Z7163 u40 40) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R Z7225 u116 116),(R u1 Z11 1)⟩,⟨Z907,Z4975,Z907,Z907⟩,⟨Z1761,(R Z5559 u112 112),Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6404,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4108,Z7528,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5110 u84 84),Z1077,Z1077⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5761 u112 112),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2840,Z6715,Z2840,Z2840⟩⟩,⟨⟨Z440,(R (R Z4769 u12 12) u76 76),(R Z7728 u116 116),Z440⟩,⟨(R Z1312 u58 58),Z5254,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2207,(R Z5859 u127 127),Z2207,Z2207⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6851 u40 40) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4870 u12 12) u76 76),Z679,Z679⟩,⟨(R u126 Z1546 126),(R Z5401 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,Z6144,Z2402,Z2402⟩,⟨Z3445,Z7000,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7294,(R u65 Z31 65)⟩,⟨Z941,Z5032,Z941,Z941⟩,⟨Z1805,Z5659,Z1805,Z1805⟩,⟨Z2677,Z6468,Z2677,Z2677⟩⟩,⟨⟨Z294,Z4376,Z7561,Z294⟩,⟨Z1118,(R Z5148 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z5789 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6746 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4794 u12 12) u76 76),(R (R (R Z7761 u40 40) u104 104) u116 116),Z491⟩,⟨Z1369,(R Z5291 u127 127),Z1369,Z1369⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨(R u64 Z3220 64),(R Z6881 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1638 96),Z5423,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2460 64),Z6208,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3509,(R Z7066 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,Z7407,(R u65 Z66 65)⟩,⟨Z978,Z5052,Z978,Z978⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨(R (R Z2744 u54 54) u61 61),Z6548,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4668 u112 112),Z7596,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5178 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z5818 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),Z6799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z545,(R (R Z4811 u12 12) u76 76),(R (R (R Z7810 u40 40) u104 104) u116 116),Z545⟩,⟨Z1398,Z5316,Z1398,Z1398⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6024 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3322,(R (R Z6912 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R Z4905 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5480 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R (R Z6276 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z7490,Z160⟩,⟨Z1027,(R Z5076 u84 84),Z1027,Z1027⟩,⟨Z1893,(R Z5733 u112 112),Z1893,Z1893⟩,⟨(R u126 Z2812 126),(R Z6648 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4746 u12 12) u76 76),(R Z7630 u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5201 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z5841 u112 112),Z2164,Z2164⟩,⟨(R u57 Z3032 57),(R Z6816 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z638,(R (R Z4847 u12 12) u76 76),(R (R (R Z7844 u40 40) u104 104) u116 116),Z638⟩,⟨Z1487,(R Z5372 u127 127),Z1487,Z1487⟩,⟨Z2334,(R (R Z6082 u40 40) u104 104),Z2334,Z2334⟩,⟨Z3382,Z6956,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z4937,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5503,Z1741,Z1741⟩,⟨Z2611,(R Z6344 u116 116),Z2611,Z2611⟩,⟨Z3609,(R Z7168 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7253,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z5001 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z6420,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z247,(R Z4133 u84 84),Z7540,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5127 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,(R Z5770 u112 112),Z1957,Z1957⟩,⟨Z2857,Z6719,Z2857,Z2857⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4777 u12 12) u76 76) u112 112),(R Z7739 u116 116),(R Z462 u12 12)⟩,⟨Z1322,Z5268,Z1322,Z1322⟩,⟨Z2220,Z5863,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6860,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z685,(R (R Z4874 u12 12) u76 76),Z685,Z685⟩,⟨Z1568,Z5405,Z1568,Z1568⟩,⟨Z2413,Z6158,Z2413,Z2413⟩,⟨Z3455,Z7015,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z7303,Z35⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5038 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1815,Z5672,Z1815,Z1815⟩,⟨Z2681,(R Z6488 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z298,Z4408,(R Z7576 u116 116),Z298⟩,⟨Z1124,(R (R Z5158 u84 84) u112 112),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z5793,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R Z6759 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,(R (R (R Z4798 u12 12) u76 76) u127 127),Z7767,Z512⟩,⟨Z1376,(R Z5296 u112 112),Z1376,Z1376⟩,⟨Z2247,Z5976,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6888,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4891 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1646 96),Z5428,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 Z2509 57),(R Z6228 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R (R Z7077 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R (R Z7429 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z982,(R Z5056 u127 127),Z982,Z982⟩,⟨Z1853,Z5700,Z1853,Z1853⟩,⟨Z2761,Z6572,Z2761,Z2761⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4728 u127 127),Z7605,(R (R u71 Z333 71) u87 87)⟩,⟨Z1195,(R Z5183 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R (R Z5822 u112 112) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R Z6804 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R (R Z4818 u12 12) u76 76),(R (R Z7823 u40 40) u104 104),Z609⟩,⟨(R u96 Z1421 96),(R Z5326 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6036,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3331,Z6922,Z3331,Z3331⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4914 u84 84) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5485,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6296,Z2576,Z2576⟩,⟨Z3570,Z7129,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4004 u12 12) u76 76),Z7494,(R Z166 u12 12)⟩,⟨Z1046,(R Z5085 u84 84),Z1046,Z1046⟩,⟨Z1898,(R (R Z5737 u112 112) u127 127),Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R Z6668 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u12 12) u76 76) u127 127),Z7639,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5213,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,(R Z5845 u112 112),Z2175,Z2175⟩,⟨(R u121 Z3047 121),(R Z6827 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z647,(R (R Z4857 u12 12) u76 76),(R Z7851 u116 116),Z647⟩,⟨Z1497,(R Z5381 u127 127),Z1497,Z1497⟩,⟨Z2344,Z6104,Z2344,Z2344⟩,⟨Z3388,(R Z6969 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z5523,Z1749,Z1749⟩,⟨Z2620,Z6360,Z2620,Z2620⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7260 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z915,(R Z5011 u127 127),Z915,Z915⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨Z2669,Z6436,Z2669,Z2669⟩⟩,⟨⟨Z269,Z4208,(R Z7544 u116 116),Z269⟩,⟨Z1105,(R Z5133 u84 84),Z1105,Z1105⟩,⟨(R Z1971 u104 104),(R Z5778 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6729 u116 116),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z483,(R (R Z4782 u12 12) u76 76),(R (R Z7749 u40 40) u104 104),Z483⟩,⟨Z1339,(R Z5278 u112 112),Z1339,Z1339⟩,⟨Z2230,(R Z5867 u127 127),Z2230,Z2230⟩,⟨(R u126 Z3198 126),(R Z6867 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z701,(R (R Z4878 u12 12) u76 76),Z701,Z701⟩,⟨Z1579,Z5410,Z1579,Z1579⟩,⟨Z2438,Z6176,Z2438,Z2438⟩,⟨Z3470,(R Z7032 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,Z7359,(R u1 Z39 1)⟩,⟨(R Z969 u87 87),Z5042,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1820,(R Z5680 u112 112),Z1820,Z1820⟩,⟨Z2685,Z6508,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z314 7),(R Z4586 u127 127),Z7585,(R u7 Z314 7)⟩,⟨Z1128,(R Z5168 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R Z5799 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6779,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4803 u12 12) u76 76),(R (R Z7787 u40 40) u104 104),(R Z518 u12 12)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨Z2254,Z5992,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6894,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5457 u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7088,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R (R Z7456 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R Z5065 u84 84),Z986,Z986⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5706 u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2769,Z6592,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4736 u12 12) u76 76),Z7614,(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R Z5187 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,(R Z5831 u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6808,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4824 u12 12) u76 76),(R Z7828 u116 116),Z621⟩,⟨(R (R Z1444 u76 76) u84 84),Z5359,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6052,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4921,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1712,(R Z5490 u112 112),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6312,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3581,Z7142,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4045 u12 12) u76 76) u127 127),(R Z7499 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1058,(R Z5094 u84 84),Z1058,Z1058⟩,⟨Z1911,(R Z5746 u127 127),Z1911,Z1911⟩,⟨Z2827,(R (R Z6680 u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4759 u12 12) u76 76) u84 84),Z7666,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5220,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,(R (R Z5849 u112 112) u127 127),Z2185,Z2185⟩,⟨(R u121 Z3060 121),Z6836,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,(R (R Z4862 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 Z1533 126),(R Z5390 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2380 126),Z6118,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z6985,Z3422,Z3422⟩⟩,⟨⟨Z875,(R Z4959 u112 112),Z875,Z875⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨Z2635,Z6372,Z2635,Z2635⟩,⟨Z3647,Z7202,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z7216,(R u1 Z6 1)⟩,⟨Z895,Z4968,Z895,Z895⟩,⟨Z1758,Z5551,Z1758,Z1758⟩,⟨Z2657,Z6392,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,Z7518,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R Z5101 u84 84) u127 127),Z1074,Z1074⟩,⟨Z1923,(R Z5754 u112 112),Z1923,Z1923⟩,⟨Z2836,Z6708,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4766 u12 12) u76 76) u84 84),Z7715,(R u65 Z430 65)⟩,⟨Z1302,Z5231,Z1302,Z1302⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R Z3095 u58 58),Z6845,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5398 u112 112),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2394 126),Z6136,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R (R Z6996 u40 40) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R (R (R Z7285 u40 40) u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z926,(R Z5022 u112 112),Z926,Z926⟩,⟨Z1797,(R Z5585 u127 127),Z1797,Z1797⟩,⟨Z2674,Z6456,Z2674,Z2674⟩⟩,⟨⟨Z291,Z4328,(R (R Z7557 u40 40) u104 104),Z291⟩,⟨Z1113,(R Z5142 u84 84),Z1113,Z1113⟩,⟨(R Z1976 u104 104),(R Z5785 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6743 u40 40) u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4790 u12 12) u76 76),Z7756,(R Z488 u76 76)⟩,⟨Z1349,(R Z5285 u112 112),Z1349,Z1349⟩,⟨Z2239,(R Z5872 u127 127),Z2239,Z2239⟩,⟨(R u126 Z3209 126),(R (R (R Z6876 u40 40) u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1634 96),(R Z5417 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6196,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3501,Z7058,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7392,(R u65 Z63 65)⟩,⟨Z975,Z5048,Z975,Z975⟩,⟨Z1828,(R (R Z5692 u112 112) u127 127),Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),Z6532,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4648 u127 127),Z7593,(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5174 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5815 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6794,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4808 u12 12) u76 76),(R (R Z7803 u40 40) u104 104),(R Z541 u76 76)⟩,⟨Z1393,(R Z5309 u127 127),Z1393,Z1393⟩,⟨Z2276,(R (R Z6012 u40 40) u104 104),Z2276,Z2276⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5472 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6264,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R (R (R Z7481 u40 40) u104 104) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,(R Z5071 u84 84),Z992,Z992⟩,⟨Z1879,(R Z5724 u127 127),Z1879,Z1879⟩,⟨(R u126 Z2806 126),Z6632,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4743 u12 12) u76 76),(R (R (R Z7625 u40 40) u104 104) u116 116),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5194,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5838 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R (R Z6813 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z629,(R (R Z4844 u12 12) u76 76),(R (R (R Z7835 u40 40) u104 104) u116 116),Z629⟩,⟨(R (R Z1472 u30 30) u61 61),Z5368,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,Z6072,Z2326,Z2326⟩,⟨Z3375,Z6952,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5499,Z1726,Z1726⟩,⟨(R Z2607 u116 116),(R (R Z6330 u40 40) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3594,(R (R (R Z7165 u40 40) u104 104) u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7241,(R u1 Z13 1)⟩,⟨Z908,(R Z4995 u112 112),Z908,Z908⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6408,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4121 u84 84),(R Z7529 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5111 u84 84),Z1079,Z1079⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5767 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2842,Z6716,Z2842,Z2842⟩⟩,⟨⟨Z450,(R (R Z4770 u12 12) u76 76),(R (R Z7736 u40 40) u104 104),Z450⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5257 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,Z5860,Z2210,Z2210⟩,⟨(R Z3120 u128 128),(R Z6854 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z680,(R (R Z4871 u12 12) u76 76),Z680,Z680⟩,⟨Z1553,(R (R Z5402 u112 112) u127 127),Z1553,Z1553⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3446,(R Z7007 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7297,(R u65 Z32 65)⟩,⟨Z942,(R Z5035 u127 127),Z942,Z942⟩,⟨Z1808,(R Z5662 u127 127),Z1808,Z1808⟩,⟨Z2678,Z6472,Z2678,Z2678⟩⟩,⟨⟨Z295,Z4380,(R Z7562 u116 116),Z295⟩,⟨Z1119,(R (R Z5150 u84 84) u112 112),Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6750,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4795 u12 12) u76 76),(R (R Z7762 u40 40) u104 104),(R Z492 u76 76)⟩,⟨Z1372,(R Z5292 u112 112),Z1372,Z1372⟩,⟨Z2243,Z5964,Z2243,Z2243⟩,⟨(R u64 Z3221 64),Z6882,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1640 96),(R Z5424 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3512,Z7068,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R Z7409 u116 116),(R u65 Z67 65)⟩,⟨Z979,(R Z5053 u127 127),Z979,Z979⟩,⟨Z1838,(R Z5697 u127 127),Z1838,Z1838⟩,⟨(R Z2745 u61 61),(R (R Z6552 u40 40) u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4670 u112 112) u127 127),Z7601,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5180 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5819 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R (R Z6801 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,(R (R (R Z4812 u12 12) u76 76) u127 127),Z7812,Z599⟩,⟨Z1403,(R Z5320 u112 112),Z1403,Z1403⟩,⟨(R (R Z2291 u76 76) u112 112),Z6028,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3323,Z6918,Z3323,Z3323⟩⟩,⟨⟨Z754,(R Z4910 u84 84),Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z5481 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6284,Z2556,Z2556⟩,⟨Z3566,(R Z7105 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,Z7491,(R Z162 u12 12)⟩,⟨Z1032,(R (R Z5081 u84 84) u112 112),Z1032,Z1032⟩,⟨Z1894,(R Z5734 u112 112),Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6652,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4747 u12 12) u76 76),Z7631,(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R (R Z5842 u112 112) u127 127),Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z6817,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z7845 u40 40) u104 104),Z641⟩,⟨Z1490,(R Z5375 u112 112),Z1490,Z1490⟩,⟨Z2336,(R (R Z6084 u40 40) u104 104),Z2336,Z2336⟩,⟨Z3384,(R Z6957 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),Z4944,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z5505 u127 127),Z1743,Z1743⟩,⟨(R Z2612 u116 116),Z6348,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3610,(R Z7170 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7254,(R u1 Z18 1)⟩,⟨(R Z912 u84 84),(R Z5005 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,(R Z5565 u127 127),Z1773,Z1773⟩,⟨Z2665,Z6424,Z2665,Z2665⟩⟩,⟨⟨Z259,(R Z4160 u84 84),(R (R Z7541 u40 40) u104 104),Z259⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5128 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1959,(R Z5771 u112 112),Z1959,Z1959⟩,⟨(R (R Z2873 u87 87) u127 127),Z6720,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z472,(R (R Z4778 u12 12) u76 76),Z7740,Z472⟩,⟨Z1328,(R Z5270 u112 112),Z1328,Z1328⟩,⟨Z2221,Z5864,Z2221,Z2221⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6864 u40 40) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z689,(R (R (R Z4875 u12 12) u76 76) u127 127),Z689,Z689⟩,⟨(R Z1574 u32 32),Z5406,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2415,Z6160,Z2415,Z2415⟩,⟨Z3456,(R (R Z7017 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,Z7316,(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5039 u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1816,(R Z5673 u112 112),Z1816,Z1816⟩,⟨Z2682,Z6492,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z304 7),Z4472,Z7578,(R u7 Z304 7)⟩,⟨Z1125,(R Z5163 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R Z5795 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R Z6762 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4799 u12 12) u76 76),(R Z7768 u116 116),(R Z514 u12 12)⟩,⟨Z1378,(R (R Z5297 u112 112) u127 127),Z1378,Z1378⟩,⟨Z2248,Z5980,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6890,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1649 96),(R Z5430 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7078,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R (R Z7439 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z983,(R Z5057 u84 84),Z983,Z983⟩,⟨Z1859,(R Z5701 u127 127),Z1859,Z1859⟩,⟨Z2764,Z6576,Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z4730 u127 127),(R (R Z7607 u40 40) u104 104),Z334⟩,⟨(R Z1203 u32 32),(R Z5184 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5827 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6805,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R (R (R Z4819 u12 12) u76 76) u112 112),(R (R Z7824 u40 40) u104 104),Z615⟩,⟨Z1424,(R Z5333 u112 112),Z1424,Z1424⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3341,(R (R Z6927 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4915 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),(R Z5487 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6300,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,Z7130,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4009 u12 12) u76 76),(R (R Z7496 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,(R Z5086 u84 84),Z1047,Z1047⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨Z2821,Z6672,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4751 u12 12) u76 76) u84 84),Z7649,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5214,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R (R Z5846 u112 112) u127 127),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z6829,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z649,(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z7852 u116 116),Z649⟩,⟨Z1498,Z5382,Z1498,Z1498⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨Z3390,Z6975,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z856 65),Z4950,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨Z2623,Z6362,Z2623,Z2623⟩,⟨Z3642,(R (R Z7183 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7261,(R u65 Z23 65)⟩,⟨(R Z916 u84 84),(R Z5014 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1790,Z5578,Z1790,Z1790⟩,⟨Z2670,Z6440,Z2670,Z2670⟩⟩,⟨⟨Z270,Z4221,Z7545,Z270⟩,⟨Z1106,(R Z5135 u84 84),Z1106,Z1106⟩,⟨(R Z1972 u104 104),Z5779,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2878,Z6732,Z2878,Z2878⟩⟩,⟨⟨Z484,(R (R (R Z4783 u12 12) u76 76) u127 127),Z7751,Z484⟩,⟨Z1340,Z5279,Z1340,Z1340⟩,⟨Z2232,(R Z5868 u127 127),Z2232,Z2232⟩,⟨(R u126 Z3199 126),(R (R Z6869 u40 40) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z702,(R (R Z4879 u12 12) u76 76),Z702,Z702⟩,⟨(R u96 Z1580 96),(R Z5411 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2440,Z6180,Z2440,Z2440⟩,⟨Z3471,Z7039,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R Z7360 u116 116),(R u1 Z40 1)⟩,⟨Z971,Z5043,Z971,Z971⟩,⟨Z1821,(R Z5686 u127 127),Z1821,Z1821⟩,⟨Z2686,Z6512,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z316 7),Z4590,(R Z7586 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5170 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5800 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6780,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,(R (R Z4804 u12 12) u76 76),(R (R (R Z7789 u40 40) u104 104) u116 116),Z519⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6896 u40 40) u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4898 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5459,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2538 121),Z6248,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R (R Z7090 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R (R Z7469 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,(R (R Z5066 u84 84) u112 112),Z987,Z987⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5707 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2770,(R Z6596 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4737 u12 12) u76 76),Z7615,(R u7 Z339 7)⟩,⟨(R u96 Z1222 96),(R Z5188 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2136,Z5832,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6809,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R (R (R Z4825 u12 12) u76 76) u127 127),(R Z7830 u116 116),Z623⟩,⟨Z1447,(R Z5362 u127 127),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6056,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z6936,Z3355,Z3355⟩⟩,⟨⟨Z811,Z4923,Z811,Z811⟩,⟨Z1715,(R Z5492 u112 112),Z1715,Z1715⟩,⟨(R (R Z2586 u54 54) u58 58),Z6316,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3585,(R (R Z7153 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7500,(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,(R (R Z5095 u84 84) u112 112),Z1067,Z1067⟩,⟨Z1919,Z5748,Z1919,Z1919⟩,⟨Z2828,(R (R (R Z6682 u40 40) u104 104) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R (R Z7668 u40 40) u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5221 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R Z5850 u112 112),Z2186,Z2186⟩,⟨(R Z3069 u127 127),(R Z6837 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z653,(R (R Z4863 u12 12) u76 76),Z653,Z653⟩,⟨(R u126 Z1535 126),Z5392,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),Z6120,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R (R Z6987 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z877,Z4961,Z877,Z877⟩,⟨Z1754,Z5538,Z1754,Z1754⟩,⟨Z2651,Z6376,Z2651,Z2651⟩,⟨Z3649,Z7204,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,Z7223,(R u1 Z7 1)⟩,⟨Z897,Z4971,Z897,Z897⟩,⟨Z1759,Z5555,Z1759,Z1759⟩,⟨Z2658,(R Z6396 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R Z7520 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u87 87),(R Z5103 u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1924,Z5758,Z1924,Z1924⟩,⟨Z2837,(R Z6712 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R Z7723 u40 40) u104 104),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5251 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,(R Z5856 u127 127),Z2196,Z2196⟩,⟨Z3107,(R Z6846 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4868 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5399 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2396 u112 112),Z6140,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3441,Z6998,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7288 u116 116),(R u65 Z29 65)⟩,⟨Z938,(R Z5028 u127 127),Z938,Z938⟩,⟨Z1799,(R Z5656 u112 112),Z1799,Z1799⟩,⟨Z2675,Z6460,Z2675,Z2675⟩⟩,⟨⟨Z292,Z4340,(R (R Z7558 u40 40) u104 104),Z292⟩,⟨Z1114,(R Z5146 u84 84),Z1114,Z1114⟩,⟨Z1977,(R Z5787 u127 127),Z1977,Z1977⟩,⟨(R (R Z2928 u104 104) u128 128),Z6744,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4792 u12 12) u76 76) u112 112),(R Z7757 u116 116),(R Z489 u76 76)⟩,⟨Z1358,Z5288,Z1358,Z1358⟩,⟨Z2240,Z5956,Z2240,Z2240⟩,⟨(R (R u126 Z3210 126) u128 128),Z6878,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1635 96),Z5419,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6200,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3503,(R (R Z7063 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,Z7398,(R u65 Z64 65)⟩,⟨Z976,(R Z5050 u127 127),Z976,Z976⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨(R (R Z2741 u54 54) u61 61),Z6536,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4650 u112 112),Z7594,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5176 u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5816 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4809 u12 12) u76 76),(R (R Z7808 u40 40) u104 104),(R Z543 u76 76)⟩,⟨Z1394,(R Z5311 u127 127),Z1394,Z1394⟩,⟨Z2282,Z6016,Z2282,Z2282⟩,⟨Z3320,Z6904,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5473,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R (R Z7102 u40 40) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7482 u40 40) u104 104),Z141⟩,⟨Z994,(R (R Z5072 u84 84) u127 127),Z994,Z994⟩,⟨Z1885,(R Z5725 u112 112),Z1885,Z1885⟩,⟨(R u126 Z2807 126),(R (R Z6636 u40 40) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4744 u12 12) u76 76) u112 112),Z7627,(R u71 Z363 71)⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5839 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6814,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z631,(R (R Z4845 u12 12) u76 76),(R Z7840 u116 116),Z631⟩,⟨Z1484,Z5369,Z1484,Z1484⟩,⟨Z2330,Z6076,Z2330,Z2330⟩,⟨Z3376,(R (R Z6954 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5500,Z1729,Z1729⟩,⟨(R Z2608 u116 116),(R (R Z6332 u40 40) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3596,(R (R Z7166 u40 40) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R (R Z7243 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z909,Z4997,Z909,Z909⟩,⟨Z1763,Z5561,Z1763,Z1763⟩,⟨(R Z2662 u116 116),Z6412,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4123 u84 84),Z7535,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5113 u84 84),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5768 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,Z6717,Z2852,Z2852⟩⟩,⟨⟨Z459,(R (R Z4774 u12 12) u76 76),Z7737,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5261 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2216,(R Z5861 u127 127),Z2216,Z2216⟩,⟨(R Z3121 u116 116),(R (R Z6858 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z682,(R (R Z4872 u12 12) u76 76),Z682,Z682⟩,⟨Z1564,Z5403,Z1564,Z1564⟩,⟨Z2406,(R (R Z6150 u40 40) u104 104),Z2406,Z2406⟩,⟨Z3447,Z7013,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,Z7298,(R u65 Z33 65)⟩,⟨Z943,(R Z5036 u112 112),Z943,Z943⟩,⟨Z1813,(R Z5665 u112 112),Z1813,Z1813⟩,⟨Z2679,(R (R Z6476 u40 40) u104 104),Z2679,Z2679⟩⟩,⟨⟨Z296,Z4392,(R Z7564 u116 116),Z296⟩,⟨Z1121,(R Z5151 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5791,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R (R Z4796 u12 12) u76 76),(R Z7764 u116 116),Z493⟩,⟨Z1373,(R Z5293 u112 112),Z1373,Z1373⟩,⟨Z2244,Z5968,Z2244,Z2244⟩,⟨Z3231,(R Z6883 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4889 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1643 96),Z5426,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2464 64),(R (R Z6216 u40 40) u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7412,(R u65 Z68 65)⟩,⟨Z980,Z5054,Z980,Z980⟩,⟨Z1846,Z5698,Z1846,Z1846⟩,⟨Z2757,Z6560,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4672 u112 112) u127 127),Z7602,(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5181 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5820 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6802,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z605,(R (R Z4815 u12 12) u76 76),(R Z7813 u116 116),Z605⟩,⟨Z1409,Z5321,Z1409,Z1409⟩,⟨(R Z2292 u76 76),Z6030,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3324,Z6919,Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4911 u84 84),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6288 u116 116),Z2560,Z2560⟩,⟨Z3568,Z7124,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3887,Z7492,(R Z163 u12 12)⟩,⟨Z1038,(R Z5082 u84 84),Z1038,Z1038⟩,⟨Z1895,(R Z5735 u112 112),Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R (R Z6656 u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R (R Z4748 u12 12) u76 76),(R Z7632 u116 116),Z387⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2167,(R Z5843 u112 112),Z2167,Z2167⟩,⟨(R u57 Z3034 57),Z6818,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z644,(R (R Z4850 u12 12) u76 76),(R (R (R Z7846 u40 40) u104 104) u116 116),Z644⟩,⟨Z1495,Z5376,Z1495,Z1495⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨Z3385,Z6960,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z4945 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5507 u127 127),Z1744,Z1744⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3611,Z7173,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7255 u116 116),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z5007,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,(R Z5569 u112 112),Z1787,Z1787⟩,⟨Z2667,Z6428,Z2667,Z2667⟩⟩,⟨⟨Z267,(R Z4171 u84 84),Z7542,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5131 u84 84) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1968,(R Z5772 u112 112),Z1968,Z1968⟩,⟨(R (R Z2875 u87 87) u127 127),Z6722,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z473,(R (R Z4779 u12 12) u76 76),(R (R Z7743 u40 40) u104 104),Z473⟩,⟨Z1336,Z5271,Z1336,Z1336⟩,⟨Z2222,(R Z5865 u127 127),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6865,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z691,(R (R (R Z4876 u12 12) u76 76) u112 112),Z691,Z691⟩,⟨(R Z1577 u32 32),(R Z5407 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2425,Z6168,Z2425,Z2425⟩,⟨Z3458,(R (R (R Z7029 u40 40) u104 104) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R Z7330 u116 116),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5040 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,Z5678,Z1817,Z1817⟩,⟨Z2683,Z6496,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z309 7),Z4484,Z7581,(R u7 Z309 7)⟩,⟨Z1126,(R (R Z5164 u84 84) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R Z5796 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6764,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4801 u12 12) u76 76),(R (R Z7777 u40 40) u104 104),(R Z515 u12 12)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨Z2250,Z5984,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6891,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4894 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5447 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 Z2515 57),Z6236,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R Z7442 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,(R Z5059 u84 84),Z984,Z984⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5704 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2766,Z6580,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),(R Z4732 u127 127),Z7608,(R u7 Z335 7)⟩,⟨Z1205,(R Z5185 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6806,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z618,(R (R Z4821 u12 12) u76 76),(R (R (R Z7825 u40 40) u104 104) u116 116),Z618⟩,⟨(R u96 Z1427 96),Z5353,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2310,Z6044,Z2310,Z2310⟩,⟨Z3351,Z6928,Z3351,Z3351⟩⟩,⟨⟨(R u96 Z787 96),(R Z4919 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1704 65),(R Z5488 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6304,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,Z7134,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4022 u12 12) u76 76) u112 112),Z7497,(R Z189 u76 76)⟩,⟨Z1049,(R (R Z5087 u84 84) u127 127),Z1049,Z1049⟩,⟨Z1902,(R Z5742 u127 127),Z1902,Z1902⟩,⟨Z2825,(R (R Z6674 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z7650 u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5215 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z5847 u112 112),Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z6832,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z650,(R (R Z4859 u12 12) u76 76),Z650,Z650⟩,⟨Z1499,(R Z5383 u112 112),Z1499,Z1499⟩,⟨Z2346,Z6112,Z2346,Z2346⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨Z859,(R Z4951 u127 127),Z859,Z859⟩,⟨Z1751,Z5527,Z1751,Z1751⟩,⟨Z2632,Z6364,Z2632,Z2632⟩,⟨Z3644,Z7193,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z7262,(R u65 Z25 65)⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨Z1791,(R Z5580 u127 127),Z1791,Z1791⟩,⟨Z2671,(R Z6444 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z271,Z4240,(R (R Z7547 u40 40) u104 104),Z271⟩,⟨Z1108,(R Z5136 u84 84),Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z5780,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2885,Z6733,Z2885,Z2885⟩⟩,⟨⟨Z485,(R (R Z4784 u12 12) u76 76),(R Z7752 u116 116),Z485⟩,⟨Z1341,Z5281,Z1341,Z1341⟩,⟨Z2233,Z5869,Z2233,Z2233⟩,⟨(R u126 Z3204 126),(R Z6872 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z703,(R (R Z4880 u12 12) u76 76),Z703,Z703⟩,⟨(R u96 Z1582 96),(R Z5414 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6184,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3472,(R (R Z7048 u40 40) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R (R Z7372 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z972,Z5044,Z972,Z972⟩,⟨Z1822,(R Z5687 u112 112),Z1822,Z1822⟩,⟨Z2687,(R (R Z6516 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u7 Z317 7),Z4603,Z7587,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R Z5801 u112 112) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R (R Z6788 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z532,(R (R Z4805 u12 12) u76 76),(R (R Z7798 u40 40) u104 104),Z532⟩,⟨Z1390,(R Z5306 u127 127),Z1390,Z1390⟩,⟨Z2259,Z6000,Z2259,Z2259⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6897,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4899 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5462,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7091,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R (R Z7474 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,(R Z5068 u84 84),Z988,Z988⟩,⟨Z1871,(R Z5710 u112 112),Z1871,Z1871⟩,⟨Z2771,Z6600,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4739 u12 12) u76 76),(R Z7621 u116 116),(R u7 Z340 7)⟩,⟨(R u96 Z1223 96),(R (R Z5189 u84 84) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2145,(R Z5834 u127 127),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6810,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,(R (R Z4839 u12 12) u76 76),Z7831,Z625⟩,⟨Z1461,Z5363,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R (R Z6941 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z4926,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R (R Z5493 u112 112) u127 127),Z1717,Z1717⟩,⟨Z2592,Z6320,Z2592,Z2592⟩,⟨Z3589,(R (R Z7158 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4048 u12 12) u76 76) u127 127),Z7505,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1070 u87 87),(R Z5096 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1920,(R Z5749 u127 127),Z1920,Z1920⟩,⟨Z2829,(R (R (R Z6684 u40 40) u104 104) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7683 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R (R Z5851 u112 112) u127 127),Z2187,Z2187⟩,⟨Z3071,Z6839,Z3071,Z3071⟩⟩,⟨⟨Z654,(R (R Z4864 u12 12) u76 76),Z654,Z654⟩,⟨(R u126 Z1536 126),Z5393,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),Z6124,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩,⟨⟨Z879,Z4962,Z879,Z879⟩,⟨Z1755,(R Z5541 u127 127),Z1755,Z1755⟩,⟨Z2652,Z6380,Z2652,Z2652⟩,⟨Z3651,Z7205,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35585 ok35585)
