import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26525 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1117002667811340360) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 9150485880549023481910) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248573974) (lf 1130493676758532122) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3285391) (lf 7010483400919983849484) (lf 3285391) (lf 3285391))) (node (node (lf 270345) (lf 128651921178730) (lf 270345) (lf 270345)) (node (lf 34638576050203) (lf 9150503900445091135552) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304993) (lf 1130511270421233712) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 999880487445512212) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 864776898818342940) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1035944470044786772) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 7010429355525432049672) (lf 15638257865) (lf 15638257865)) (node (lf 116557292929048) (lf 8781695102167609573408) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 1324114369164140578) (lf 1035922480751755308) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912724082829) (lf 1130494775062216712) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 7010555456314998652936) (lf 2056403) (lf 2056403)) (lf 98965375549492))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 1597603) (lf 1597603)) (node (lf 105564995961004) (lf 8634103147273783115830) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354475983048) (lf 1130500274231050272) (lf 136354475983048) (lf 136354475983048)) (node (lf 3195163) (lf 8560226075896518934540) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 918828887084204056) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1053947873438023744) (lf 12685107373) (lf 12685107373)) (node (lf 15772442787) (lf 1103509464806129726) (lf 15772442787) (lf 15772442787)) (node (lf 3342687) (lf 7674566193072293806102) (lf 3342687) (lf 3342687))) (node (node (lf 103914654638221) (lf 85770363600924) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 1035945570495938646) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 7453160220494521352200) (lf 15906726117) (lf 15906726117)) (node (lf 136348770959384) (lf 7674728331454972461094) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 1351817) (lf 864790092018352180) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 1130485979237498892) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 7453367386077380771848) (lf 8523800663) (lf 8523800663)) (lf 1053942377423388726))) (node (node (node (lf 1368199) (lf 117657073221718) (lf 1368199) (lf 1368199)) (node (lf 1387137825643986964) (lf 8043645209526441345082) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853205) (lf 1130507971080994852) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 7010456383720266088468) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 116555749425176) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 1035937872975020104) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003056068993060733092) (lf 1103509465611436106) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3285391) (lf 1044917583901933590) (lf 3285391) (lf 3285391))) (node (node (lf 15033704604) (lf 8043618180232095678508) (lf 15033704604) (lf 15033704604)) (node (lf 14027399305) (lf 1053965466563592288) (lf 14027399305) (lf 14027399305)) (node (lf 131407344877742) (lf 6493974564656153624584) (lf 131407344877742) (lf 131407344877742)) (node (lf 1116978478823964700) (lf 1071953475719970864) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 6862972516324592599178) (lf 981883682330198068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751244) (lf 1103509461450686476) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056427) (lf 8781695088973470040072) (lf 2056427) (lf 2056427)) (lf 1053944576715079738))) (node (node (node (lf 112711552966797) (lf 1035953267681312868) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577454263) (lf 8634058113476532584506) (lf 16577454263) (lf 16577454263)) (node (lf 123710025195735) (lf 1103509463195516966) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211591) (lf 7674593213570546450452) (lf 3211591) (lf 3211591))) (node (node (lf 1261025489527685128) (lf 136347898544152) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953460897) (lf 1035940072937799756) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720846502) (lf 6124949611188743929864) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707))) (node (node (lf 15369281699) (lf 9150503889449974857772) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 126452293828710) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 6272640657369000624136) (lf 974931) (lf 974931)) (node (lf 1035922481624170540) (lf 1044946171204288582) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 97318390243469) (lf 7527109351664846848054) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1103509461987557396) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523604031) (lf 6051207673089068548108) (lf 8523604031) (lf 8523604031)) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 963882479503720524) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 918834387998048310) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 1130507970409906202) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 7010501415318493364236) (lf 3416479) (lf 3416479))) (node (node (lf 663585) (lf 9060728944) (lf 663585) (lf 663585)) (node (lf 1414164371814563866) (lf 963875880890449984) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 1103496269726875696) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 8191291198819703324692) (lf 3359063) (lf 3359063))) (node (node (lf 18143888187405) (lf 954848890426392604) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 9150639019429028773972) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 8191020976244990836744) (lf 1925227) (lf 1925227)) (node (lf 119856096296984) (lf 8781415881189735350308) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 15503646887) (lf 1116987273641852972) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 1130507969201946632) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 7674638242969750470664) (lf 1728691) (lf 1728691)) (lf 98965375664180))) (node (node (node (lf 9463472261) (lf 1117009264881107028) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 8634112154473037873206) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 137999447277600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 6272568606372032331796) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 1026919677798285336) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 105561572900928) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 1103509465208782916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 6272631657866327261206) (lf 3391845) (lf 3391845))) (node (node (lf 8117414157133615939732) (lf 810742498443296812) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874311) (lf 1117010363788755030) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 5903651732698609958920) (lf 15906676909) (lf 15906676909)) (node (lf 810733703893778460) (lf 8781559997477323096102) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 1908873) (lf 9150485879449511854132) (lf 1908873) (lf 1908873)) (node (lf 16040714443) (lf 1130493675819008012) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8781532959386884407304) (lf 7986667575) (lf 7986667575)) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 117657073336406) (lf 1155211) (lf 1155211)) (node (lf 12685058213) (lf 864793390553235514) (lf 12685058213) (lf 12685058213)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 6272613642368306118676) (lf 3473717) (lf 3473717))) (node (node (lf 1252047979033059346) (lf 1117012562409111576) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105565935550638) (lf 9150639012831959007304) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616135) (lf 1103509466014089296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424627) (lf 8781695096670051434518) (lf 3424627) (lf 3424627))) (node (node (lf 2886000675) (lf 7379562415175108132908) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8634112179761805312100) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 7453205256490795139080) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 819749699509993516) (lf 936853181466984510) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 8633913991695749628042) (lf 9150611980239078457396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 1103469879568367636) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (lf 102263910547514))) (node (node (node (lf 918828892453707914) (lf 1117018061242564708) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 8634112156672061128762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708973774) (lf 1103478677137915946) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3342663) (lf 7674611227969055965204) (lf 3342663) (lf 3342663))) (node (node (lf 1270046982634954770) (lf 8412526031313100505116) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 13624713411) (lf 1117004865827897420) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 7231754255613330292744) (lf 57731273498697) (lf 57731273498697)) (node (lf 94567328481304) (lf 7674638256163890004000) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 15369347237) (lf 8634040091381441675308) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 1117021358905032810) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7453232278088559411208) (lf 679987) (lf 679987)) (node (lf 94567329153068) (lf 1044957166320730182) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 130303739076749) (lf 8633913996089433210934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 1103469879702585366) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040497) (lf 7453160222693544607756) (lf 1040497) (lf 1040497)) (lf 918844284475113544)))) (node (node (node (node (lf 1204359) (lf 1026932874555457612) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 9150548930943806783542) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950551) (lf 1130517866014703642) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 7010528436916257636364) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 774704900767711256) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 9150566950839874437184) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1130531061630828592) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 5903651740395191353366) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397525) (lf 9150566931048665137180) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 1117009264277127252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 5903633718300100444168) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 125353654517784) (lf 936838887815823396) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 1450151) (lf 8633895980591412068404) (lf 1450151) (lf 1450151)) (node (lf 121509793800333) (lf 137997836664840) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 7231979435594699227144) (lf 2007253) (lf 2007253)) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 981902375839809622) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 9150639002936354357302) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1103509462792863776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 675621312663830548) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670533) (lf 981884780365135896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 1603338648727093284) (lf 134705073340486) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539301) (lf 7674638250666331865110) (lf 3539301) (lf 3539301))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1035947769519194202) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 7231817306008113594376) (lf 62129856929895) (lf 62129856929895)) (node (lf 864776899690758172) (lf 7674728333653995716650) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1342104577746755618) (lf 918833288486420532) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 62128917192777) (lf 1103478675124649996) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 1044909887320539144) (lf 16577781975) (lf 16577781975)) (lf 900822189384204346))) (node (node (node (lf 1155085) (lf 119855828156506) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9150503897146556252218) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 720657308937617428) (lf 3408183) (lf 3408183))) (node (node (lf 963870385950048390) (lf 1117018059967332376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592305) (lf 1117002667207360584) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408249) (lf 7010483408616565243930) (lf 3408249) (lf 3408249))) (node (node (lf 11476983971) (lf 864785693971841068) (lf 11476983971) (lf 11476983971)) (node (lf 1486246156249423938) (lf 1053967665586847844) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7584210993) (lf 8781370829800298774536) (lf 7584210993) (lf 7584210993)) (node (lf 954857688331354156) (lf 936856480001867844) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 24741897609229) (lf 1035926878798266420) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 7010429357724455305228) (lf 2007229) (lf 2007229)) (lf 963875882702389312))) (node (node (node (lf 1433735) (lf 126453166243942) (lf 1433735) (lf 1433735)) (node (lf 16711688375) (lf 9150639005135377612858) (lf 16711688375) (lf 16711688375)) (node (lf 1843297) (lf 138000118366250) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 855765297758978068) (lf 3260747) (lf 3260747))) (node (node (lf 102814874558611) (lf 6863008536317934354460) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 981901274516242516) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 8190984947447971807240) (lf 66528037642341) (lf 66528037642341)) (node (lf 100064886702104) (lf 8191237162221244547104) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 125906229502117) (lf 981879285223211052) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 6494019600652427411464) (lf 2007267) (lf 2007267)) (lf 900818890580885556)) (node (node (lf 8707709976289488486540) (lf 7527136373262611120182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832804037) (lf 1130500273559961622) (lf 14832804037) (lf 14832804037)) (node (lf 991329) (lf 6051225687487578062860) (lf 991329) (lf 991329)) (lf 963880280748900424)))) (node (node (node (node (lf 1335435) (lf 112159515082828) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 16711852233) (lf 1130493677161185312) (lf 16711852233) (lf 16711852233)) (node (lf 3375385) (lf 8560145011103226118156) (lf 3375385) (lf 3375385))) (node (node (lf 12013707411) (lf 85769423388696) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 8634103152771341254720) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772475619) (lf 138001460543550) (lf 15772475619) (lf 15772475619)) (node (lf 3490139) (lf 6493974572352735019030) (lf 3490139) (lf 3490139))) (node (node (lf 103914386186381) (lf 1035913683719208988) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 8486529212276024311894) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9224444023324234498218) (lf 6493929528659879837704) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 128652189450264) (lf 7453250308979743342630) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 1908903) (lf 837768494254080052) (lf 1908903) (lf 1908903)) (node (lf 8707800064226900869260) (lf 1130525561388253192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 8191210127429340741640) (lf 8121147495) (lf 8121147495)) (lf 1008906381418037302))) (node (node (node (lf 13221666949) (lf 1026938372113596502) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1116992771602710582) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 1103475378200330276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 5903651739295679725588) (lf 3195179) (lf 3195179))) (node (node (lf 954862087519248530) (lf 105561572507672) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823216705591) (lf 1026930673720262728) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 134706147213382) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359083) (lf 8560172038198548529174) (lf 3359083) (lf 3359083))) (node (node (lf 6509830169) (lf 819749698637578284) (lf 6509830169) (lf 6509830169)) (node (lf 14027399365) (lf 1117012562409291866) (lf 14027399365) (lf 14027399365)) (node (lf 1648379043718709350) (lf 8191047997842755108872) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 1008892087498440732) (lf 8560226092389193351210) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 102815948431523) (lf 954862085505450036) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573321) (lf 137998105100300) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929)) (lf 981886982677020730))) (node (node (node (lf 42334217805837) (lf 123154362925152) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 9150548933142830039098) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 1130514568285077542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 6272631656766815633428) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768329) (lf 1117021358502264856) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 963882478899740748) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 5534653800828964536328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3187075) (lf 6493992588950267789338) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 1053968764158951526) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454063665) (lf 738665110377365512) (lf 62129454063665) (lf 62129454063665)) (node (lf 1008900883859898412) (lf 8560199085085080240196) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 1351106279510409228) (lf 1116991671688364084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 1130507970007253012) (lf 14430134419) (lf 14430134419)) (node (lf 1126034063100707004) (lf 8559955859918876213260) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1053947875249963072))) (node (node (node (lf 106505) (lf 126453166358630) (lf 106505) (lf 106505)) (node (lf 2039989) (lf 1116994970625966138) (lf 2039989) (lf 2039989)) (node (lf 15101321425) (lf 1130531061228175402) (lf 15101321425) (lf 15101321425)) (node (lf 3440973) (lf 882786895523250196) (lf 3440973) (lf 3440973))) (node (node (lf 981870491076804746) (lf 7084387479601361141788) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289283) (lf 1026937270790029396) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282160193960349040712) (lf 5903624711100845686792) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 105562444922904) (lf 999887084515278880) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 1368103) (lf 1026915281496997932) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 1103469878763061256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 7674611221371986198536) (lf 2023651) (lf 2023651)) (lf 963869285364187188)) (node (node (lf 11879702695) (lf 8633941017687197483062) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1130517865746268182) (lf 52232641372183) (lf 52232641372183)) (node (lf 794689) (lf 7010456379322219577356) (lf 794689) (lf 794689)) (lf 1026930675532202056))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1117002668079775816) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452267) (lf 900819989488533558) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 1130494776270176282) (lf 14967038163) (lf 14967038163)) (node (lf 3293443) (lf 720652910891106316) (lf 3293443) (lf 3293443))) (node (node (lf 401417) (lf 128652189614186) (lf 401417) (lf 401417)) (node (lf 32439015923739) (lf 954868681635692608) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890896033) (lf 134701986136112) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 1044916484390305812) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236565) (lf 918820093407363100) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 9150621005030519259220) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016101) (lf 7231790284410349322248) (lf 16712016101) (lf 16712016101)) (node (lf 116557561364504) (lf 6272640672762163413028) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 15503515811) (lf 1053936878321745964) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 1130496974085505032) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 7231916385199915925512) (lf 2056371) (lf 2056371)) (lf 1116991672695062580))) (node (node (node (lf 7158066364012550996100) (lf 1026937272333533268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1026920778115612726) (lf 1466419) (lf 1466419)) (node (lf 136354475966664) (lf 1130507970812559392) (lf 136354475966664) (lf 136354475966664)) (node (lf 3277083) (lf 8781695091172493295628) (lf 3277083) (lf 3277083))) (node (node (lf 29139004497941) (lf 954857684640038936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 9150639008433912496192) (lf 12685107357) (lf 12685107357)) (node (lf 8634112179769926238370) (lf 1130531062570352702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440993) (lf 8191075027137100775446) (lf 3440993) (lf 3440993))) (node (node (lf 103914386137229) (lf 1116978477951549468) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 9150639020528540401750) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 7674521149379438624776) (lf 15906726093) (lf 15906726093)) (node (lf 9060728856) (lf 909818389160575014) (lf 9060728856) (lf 9060728856))) (node (node (lf 1908901) (lf 864790092957876276) (lf 1908901) (lf 1908901)) (node (lf 14966989007) (lf 1130488178260787212) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 7674728314962298044424) (lf 8523800631) (lf 8523800631)) (lf 1053942377691824182))) (node (node (node (lf 1122313) (lf 1117010364392734806) (lf 1122313) (lf 1122313)) (node (lf 169328347742228) (lf 8265006138411358617658) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853197) (lf 1130514568150859812) (lf 14832853197) (lf 14832853197)) (node (lf 3375413) (lf 693635711173345300) (lf 3375413) (lf 3375413))) (node (node (lf 47830433718291) (lf 1117009263874179096) (lf 47830433718291) (lf 47830433718291)) (node (lf 864796144299327662) (lf 9150620998433449492552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074083391570215076) (lf 1130531063375659082) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408241) (lf 7674755344256643710998) (lf 3408241) (lf 3408241))) (node (node (lf 15033958561) (lf 8633913990591875072044) (lf 15033958561) (lf 15033958561)) (node (lf 128107132035209) (lf 1117015860944175200) (lf 128107132035209) (lf 128107132035209)) (node (lf 1076488969238724782) (lf 7010483398720960593928) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 85770967695388) (lf 8191291214212866113584) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 8633859947400709554314) (lf 9150566944242804670516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329751240) (lf 1130531059214909452) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411)) (lf 102263910432826))) (node (node (node (lf 774704907278172292) (lf 1035953267949748324) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282290327) (lf 981886981804605498) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195727) (lf 1130531060959739942) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 8560036929110215540756) (lf 3227975) (lf 3227975))) (node (node (lf 1261025489527668744) (lf 6641602571436743295004) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 869299194305052832) (lf 1053954470507790412) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1908841) (lf 6272523563778688778248) (lf 1908841) (lf 1908841)) (node (lf 85770966892568) (lf 8560036935707285307424) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 125905692565667) (lf 918828890439909420) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634004080183119200394) (lf 1117019159881777254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 6494001586253917896712) (lf 974899) (lf 974899)) (node (lf 1053936880133685292) (lf 1071967769371164742) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 103915728511117) (lf 7822257256844736544822) (lf 103915728511117) (lf 103915728511117)) (node (lf 186922681647172) (lf 1130531059751780372) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 6272568601973985820684) (lf 69826438225983) (lf 69826438225983)) (lf 105562176995392)))) (node (node (node (node (lf 1335429) (lf 1008918475777507404) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 9150539923744552026166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101255893) (lf 1130511268944838682) (lf 15101255893) (lf 15101255893)) (node (lf 3449251) (lf 8781388846397831544844) (lf 3449251) (lf 3449251))) (node (node (lf 663601) (lf 9329164400) (lf 663601) (lf 663601)) (node (lf 1414162721943142426) (lf 963875881829974080) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1130517867491098672) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 8560226080294565445652) (lf 3408215) (lf 3408215))) (node (node (lf 1279039888305635348) (lf 9150539909450900865052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670172896167502018) (lf 1053958869493825620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 8559955857719852957704) (lf 61030076604459) (lf 61030076604459)) (node (lf 123154362794008) (lf 7010555471708161441828) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 8486322024707295297670) (lf 94566456623148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1103489669972656136) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 8191147077034557440008) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837769595577647158))) (node (node (node (lf 10000343173) (lf 1117009265149542484) (lf 10000343173) (lf 10000343173)) (node (lf 3959840787) (lf 1035927977370370102) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224275530) (lf 1130514567882424352) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 6493929535256949604372) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 98963563118616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058221) (lf 1116998269160849472) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339076) (lf 138002265882694) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424613) (lf 6493992586751244533782) (lf 3424613) (lf 3424613))) (node (node (lf 8117414157133615939724) (lf 9150395803058917769260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 1008926171754922074) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 6272586614173472079880) (lf 15906480301) (lf 15906480301)) (node (lf 810733704162213916) (lf 7010555475006696325162) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 1044931881714614408) (lf 900818889976905780) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040845519) (lf 1130494775330652172) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 909801896486158344) (lf 16712130791) (lf 16712130791)) (lf 100064618856502))) (node (node (node (lf 1269899) (lf 1008926172627337306) (lf 1269899) (lf 1269899)) (node (lf 12685058197) (lf 864793391492759610) (lf 12685058197) (lf 12685058197)) (node (lf 15101304989) (lf 1130534359360454692) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 6493974571253223391252) (lf 3506485) (lf 3506485))) (node (node (lf 118209782145171) (lf 119855223881752) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844192430) (lf 1053952272424058952) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616103) (lf 1130531063778312272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506547) (lf 6051252716781923729434) (lf 3506547) (lf 3506547))) (node (node (lf 11476967587) (lf 7527136367765052981292) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1035953266137808996) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211049) (lf 7674566185375712411656) (lf 7584211049) (lf 7584211049)) (node (lf 837764098019508268) (lf 1044939574134489150) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1417261) (lf 1026919679543509044) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381)) (lf 900825487650652224))) (node (node (node (lf 7527046286980775231620) (lf 1053968765702455398) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953510069) (lf 1035930176393625658) (lf 12953510069) (lf 12953510069)) (node (lf 123160269373646) (lf 1130500274902138922) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457353) (lf 7010555462912068419604) (lf 3457353) (lf 3457353))) (node (node (lf 1270064574820999186) (lf 810733702350274588) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15235375299) (lf 112158642667596) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 630578719320277000) (lf 66528037642343) (lf 66528037642343)) (node (lf 98965106622488) (lf 8560081971703559094304) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 12148056197) (lf 9150548925446248644652) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 136347898544240) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7674593206973476683784) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 819754097556504628) (lf 8781695125257353756746) (lf 819754097556504628) (lf 819754097556504628))) (node (node (lf 6936768500368374268044) (lf 837769593765707830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 186922681532436) (lf 1130491477466808342) (lf 186922681532436) (lf 186922681532436)) (node (lf 1040481) (lf 7674521151578461880332) (lf 1040481) (lf 1040481)) (lf 954873081225707592)))) (node (node (node (node (lf 1335431) (lf 1035940073810214988) (lf 1335431) (lf 1335431)) (node (lf 7583703085) (lf 963870384271835190) (lf 7583703085) (lf 7583703085)) (node (lf 16711868617) (lf 1130525562596212762) (lf 16711868617) (lf 16711868617)) (node (lf 3162391) (lf 8781415867995595816972) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 819740897712504856) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 981890280339488832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772459235) (lf 1103512762401538096) (lf 15772459235) (lf 15772459235)) (node (lf 3391835) (lf 6272586621870053474326) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397517) (lf 981870489130188828) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 981902374027870294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 6051207670890045292552) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 126452897726488) (lf 1044925280483328036) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 11879637129) (lf 819754095744565300) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 1130514566271811592) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 855758700689211400) (lf 2007221) (lf 2007221)) (lf 918834388870463542))) (node (node (node (lf 11074117765) (lf 1008923973335646294) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 1053942376819408950) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1130531060557086752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7453160227091591118868) (lf 3260711) (lf 3260711))) (node (node (lf 117110136348821) (lf 981886979388424216) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 9150566955237920948296) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132963) (lf 138003608223814) (lf 130307766132963) (lf 130307766132963)) (node (lf 3457383) (lf 882787995034877974) (lf 3457383) (lf 3457383))) (node (node (lf 35736342732825) (lf 8633895976193365557292) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 1053962167089184858) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574827) (lf 693629114103578632) (lf 69826572574827) (lf 69826572574827)) (node (lf 954848891969896476) (lf 936842186350706730) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1342130966025822242) (lf 8412670159695316156468) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 7583965257) (lf 1130500272888872972) (lf 7583965257) (lf 7583965257)) (node (lf 16577781943) (lf 1071931485487415304) (lf 16577781943) (lf 16577781943)) (lf 954865384912748602))) (node (node (node (lf 3020136461) (lf 119856096591962) (lf 3020136461) (lf 3020136461)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 7674566191972782178324) (lf 3506487) (lf 3506487))) (node (node (lf 117659959222406) (lf 125352782102552) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575613) (lf 9150539935839179931724) (lf 12953575613) (lf 12953575613)) (node (lf 65427854647335) (lf 1103512766159634536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3449251) (lf 720660607472500762) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 864785694911365164) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1117018059967430756) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 6272631650169745866760) (lf 62129856716849) (lf 62129856716849)) (node (lf 963864887317676076) (lf 999906875724578884) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 26941055082509) (lf 1053941276368257076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1103475377126588436) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 7231790286609372577804) (lf 1941725) (lf 1941725)) (lf 1008911878707740736))) (node (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 2039991) (lf 1053944575842664506) (lf 2039991) (lf 2039991)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293515) (lf 7674701299961603538964) (lf 3293515) (lf 3293515))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 9150566961834990714964) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 8559919828922833928200) (lf 62129454227529) (lf 62129454227529)) (node (lf 102263641554968) (lf 8560172043696106668064) (lf 102263641554968) (lf 102263641554968))) (node (node (lf 125905692565637) (lf 8634103141776224976940) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1103464381204840456) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 7231889363602151653384) (lf 2007251) (lf 2007251)) (lf 900818890849321012)) (node (node (lf 8707709974640019669132) (lf 7822284278442500816950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295802005) (lf 1130507970141470742) (lf 14295802005) (lf 14295802005)) (node (lf 991297) (lf 6125012663782550487052) (lf 991297) (lf 991297)) (lf 981894679258415176)))) (node (node (node (node (lf 1597579) (lf 1117004866834595916) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 981884782781349942) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950537) (lf 1103473178908606496) (lf 16711950537) (lf 16711950537)) (node (lf 3408153) (lf 7674728317161321299980) (lf 3408153) (lf 3408153))) (node (node (lf 14161191059) (lf 1116978477548142616) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 8634112159970596012096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7231844335302459260950) (lf 3277151) (lf 3277151))) (node (node (lf 121506572230797) (lf 1053928082228723740) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468229558448218178) (lf 1026938370301657174) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224444023324234301610) (lf 7010438362724686807048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 9060614168) (lf 8781415882289246978086) (lf 9060614168) (lf 9060614168))) (node (node (lf 15637733513) (lf 9150422829054728552500) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 1103509461182251016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 8560145008904202862600) (lf 8121147479) (lf 8121147479)) (lf 1026920779927552054))) (node (node (node (lf 13221798021) (lf 1035945571099918422) (lf 13221798021) (lf 13221798021)) (node (lf 169328347856932) (lf 7379562422871689527354) (lf 169328347856932) (lf 169328347856932)) (node (lf 9224362949183415074970) (lf 1130496975964553252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244331) (lf 6051225691885624573972) (lf 3244331) (lf 3244331))) (node (node (lf 954862087049461892) (lf 112157702848536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1432179870104240182) (lf 9150611991234194735176) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 130307497435301) (lf 138004682096710) (lf 130307497435301) (lf 130307497435301)) (node (lf 3441003) (lf 8781532967083465801750) (lf 3441003) (lf 3441003))) (node (node (lf 53330676293657) (lf 7084387488397454164012) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455598217) (lf 119855224062042) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 6051252706886319079432) (lf 131407411994831) (lf 131407411994831)) (node (lf 1035913685262712860) (lf 882802288686039088) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 129205167038635) (lf 8043744285419708792884) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556937) (lf 1130514566540247052) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161192) (lf 8560226073697495678984) (lf 206716307161192) (lf 206716307161192)) (lf 1008908580441292858))) (node (node (node (lf 9887797121271134789636) (lf 123154631360608) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11437512780695877238806) (lf 8265123232001670463546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576312652513886294) (lf 1103496269055787046) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3244351) (lf 7674584206371291693076) (lf 3244351) (lf 3244351))) (node (node (lf 18143619751945) (lf 128651317035032) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559217) (lf 9150566957436944203852) (lf 12953559217) (lf 12953559217)) (node (lf 1071984270166999206) (lf 5682227753418909384712) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3219847) (lf 6272640667264605274138) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 9150639029324633423974) (lf 120410416439491) (lf 120410416439491)) (node (lf 7583965233) (lf 7453223270889304653832) (lf 7583965233) (lf 7583965233)) (node (lf 1026915282100977708) (lf 8191291225207982391364) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 97318390292621) (lf 98964503134260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1103489670777962516) (lf 14698569923) (lf 14698569923)) (node (lf 8523800671) (lf 8781316788803793485836) (lf 8523800671) (lf 8523800671)) (lf 105562176880704))) (node (node (node (lf 270349) (lf 128652189499498) (lf 270349) (lf 270349)) (node (lf 2040001) (lf 8043681241621995257920) (lf 2040001) (lf 2040001)) (node (lf 15101321377) (lf 1103512761998884906) (lf 15101321377) (lf 15101321377)) (node (lf 3457357) (lf 7674728321559367811092) (lf 3457357) (lf 3457357))) (node (node (lf 981886983818403978) (lf 8043618171436002656284) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 6124985639985762959368) (lf 136904835916005) (lf 136904835916005)) (node (lf 109960223064088) (lf 1044923081460072480) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 161631833481250) (lf 8634112148975479734316) (lf 161631833481250) (lf 161631833481250)) (node (lf 1495239061920055308) (lf 1130491476527284232) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 8191120055436793167880) (lf 2023635) (lf 2023635)) (lf 981883684142137396)) (node (node (lf 12819243183) (lf 864791191529979958) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 1103509462121775126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 693631313126834188) (lf 3187075) (lf 3187075)) (lf 1035937874518523976))))) (node (node (node (node (node (lf 1106053) (lf 109960223506504) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 918834387058524214) (lf 12819226791) (lf 12819226791)) (node (lf 16577716439) (lf 1130496975293464602) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 7674566187574735667212) (lf 3318163) (lf 3318163))) (node (node (lf 663561) (lf 136348502524016) (lf 663561) (lf 663561)) (node (lf 1414164371814629418) (lf 9150539929242110165056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101206689) (lf 138000521019440) (lf 15101206689) (lf 15101206689)) (node (lf 3490133) (lf 1071938082557181972) (lf 3490133) (lf 3490133))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 1035944470984310868) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 666607516339306504) (lf 15638241481) (lf 15638241481)) (node (lf 117656804573208) (lf 6494019616045590200356) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 12282355879) (lf 9150638997438796218412) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1103478674856214536) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 792708305905909768) (lf 1859795) (lf 1859795)) (lf 1116991672963498036))) (node (node (node (lf 2483200005) (lf 1035944471588290644) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1130511269347491872) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 5682272796012252938260) (lf 3293467) (lf 3293467))) (node (node (lf 46731190542357) (lf 94565516541976) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559221) (lf 1053947874377547840) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 8560009908611962896406) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 7527082324569524437036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 1117010363386036310) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 8191029983444245594120) (lf 15906726061) (lf 15906726061)) (node (lf 9329164312) (lf 936839987327451174) (lf 9329164312) (lf 9329164312))) (node (node (lf 1450121) (lf 8043681235024925491252) (lf 1450121) (lf 1450121)) (node (lf 16040730831) (lf 1130491476795719692) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 8191237149027105013768) (lf 7986798679) (lf 7986798679)) (lf 100064887177270))) (node (node (node (lf 4899151881) (lf 1117010364661170262) (lf 4899151881) (lf 4899151881)) (node (lf 12148170901) (lf 8486367067296275890234) (lf 12148170901) (lf 12148170901)) (node (lf 14832853149) (lf 1103509463061299236) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 7674539170375017906196) (lf 3391797) (lf 3391797))) (node (node (lf 47832447000599) (lf 116556688949272) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565935583414) (lf 1035937873914544200) (lf 105565935583414) (lf 105565935583414)) (node (lf 9003074085041038983332) (lf 1130534361910591562) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 8560226081394077073430) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 837764096207568940) (lf 2617548835) (lf 2617548835)) (node (lf 15638012041) (lf 123153758945376) (lf 15638012041) (lf 15638012041)) (node (lf 131407344681134) (lf 7231844327605877866504) (lf 131407344681134) (lf 131407344681134)) (node (lf 85771236130844) (lf 8560226095687728234544) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 8633913991695816810634) (lf 8486529193584326639668) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379)) (lf 1116994971229945914))) (node (node (node (lf 918820095354028164) (lf 125353654616164) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015642841255) (lf 8634085135074296856634) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 1103512761730449446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 6494019607249497178132) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9150639015030982262860) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 6493884492663606050824) (lf 62129454243941) (lf 62129454243941)) (node (lf 85771235328024) (lf 7231916398394055458848) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478226456714) (lf 1117021358502314090) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091)) (node (lf 1116987274648551468) (lf 999913472794427462) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 130304007577741) (lf 8043618185729653817398) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922681647124) (lf 1130534358286712852) (lf 186922681647124) (lf 186922681647124)) (node (lf 14093884494345342271550) (lf 6493929530858903093260) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 105562445430848)))) (node (node (node (node (lf 1597573) (lf 1008918476045942860) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 954863185017077814) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 137999044624410) (lf 16711868629) (lf 16711868629)) (node (lf 3514795) (lf 6272640659568023879692) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 136348502573176) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 8265123235300205346880) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1130525564072607792) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 8560289130689348747284) (lf 3424599) (lf 3424599))) (node (node (lf 1279038238836817932) (lf 954848891365916700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 1117009263874408532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 8781316786604770230280) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 123154631229464) (lf 8781442902787499622436) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 1368229) (lf 1116987274044571692) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 1130511267736879112) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 8560081958509419560968) (lf 2040053) (lf 2040053)) (lf 864791193073483830))) (node (node (node (lf 11074084997) (lf 116557293273172) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 1035927978309894198) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275482) (lf 1130517866417356832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 7010438369321756573716) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 1116991671687872536) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058205) (lf 918844282663174216) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339044) (lf 134704133701702) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457381) (lf 6494019608349008805910) (lf 3457381) (lf 3457381))) (node (node (lf 8117414155484147122316) (lf 7527091331768779194412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 8634112174264247173210) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 6493947543058389352456) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 819740903148535836) (lf 8781442906086034505770) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 1400875) (lf 918833287546896436) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1103475376589717516) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 936823494653034504) (lf 16712130775) (lf 16712130775)) (lf 100064887291958))) (node (node (node (lf 1400971) (lf 1117012563415990362) (lf 1400971) (lf 1400971)) (node (lf 12148056213) (lf 900822188511789114) (lf 12148056213) (lf 12148056213)) (node (lf 14832804045) (lf 1130496976098770982) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 7010483405318030360596) (lf 3522869) (lf 3522869))) (node (node (lf 100065692762246) (lf 1035953265466703896) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 1117002666804641864) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 1130534362313244752) (lf 57731273252903) (lf 57731273252903)) (node (lf 3252619) (lf 6272613645666841002010) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 8043645201829859950636) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 9150621013826612281444) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913489) (lf 8191075019440519381000) (lf 62129856913489) (lf 62129856913489)) (node (lf 864785695783780396) (lf 8560226103384309628990) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 26941055131685) (lf 1035926877858742324) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 1103472078591655956) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 6272559594774731063308) (lf 2007277) (lf 2007277)) (lf 954868683179196480))) (node (node (node (lf 1433739) (lf 1053968765970890854) (lf 1433739) (lf 1433739)) (node (lf 1499317) (lf 1035930177333149754) (lf 1499317) (lf 1499317)) (node (lf 123160269340878) (lf 1130507971483648042) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195211) (lf 792714902975676436) (lf 3195211) (lf 3195211))) (node (node (lf 1270064576834273307) (lf 9150395794262824747036) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1017928978064244931) (lf 1117004866230616140) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129454243913) (lf 7453115184498247565320) (lf 62129454243913) (lf 62129454243913)) (node (lf 98965375057944) (lf 882793492593016864) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 15369412773) (lf 8412697176895033917484) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 8560036922513145774088) (lf 2023669) (lf 2023669)) (node (lf 837768496066019380) (lf 8781695136252470034526) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 8707709976289488486564) (lf 9150422830154240180278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916741) (lf 1130493676490096662) (lf 14295916741) (lf 14295916741)) (node (lf 1040449) (lf 8191029985643268849676) (lf 1040449) (lf 1040449)) (lf 954873081494143048)))) (node (node (node (node (lf 1597575) (lf 1053954472319729740) (lf 1597575) (lf 1597575)) (node (lf 7583834161) (lf 8634058111277509328950) (lf 7583834161) (lf 7583834161)) (node (lf 15101239497) (lf 1130531060154433562) (lf 15101239497) (lf 15101239497)) (node (lf 3277079) (lf 7010555458514021908492) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 1008911877164236864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789635) (lf 1130534360165761072) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 7010456384819777716246) (lf 3440987) (lf 3440987))) (node (node (lf 103914654638235) (lf 1026906484464451612) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172896167501956) (lf 9150566962934502342742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411765419) (lf 6124994647185017716744) (lf 131407411765419) (lf 131407411765419)) (node (lf 126453166161944) (lf 8191264186018032074788) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 15637815463) (lf 9150404814656219037748) (lf 15637815463) (lf 15637815463)) (node (lf 8707854109071898132676) (lf 1103496267042521096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 7453340364479616499720) (lf 2023543) (lf 2023543)) (lf 981884783653765174))) (node (node (node (lf 13221601413) (lf 1008923973604081750) (lf 13221601413) (lf 13221601413)) (node (lf 12550824099) (lf 1116992771199991862) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 1130534359092019232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 7674521155976508391444) (lf 3309863) (lf 3309863))) (node (node (lf 810733704834072708) (lf 1116994970222805016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823350956091) (lf 981894678385999944) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425541) (lf 134705744511046) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309929) (lf 7453367393773962166294) (lf 3309929) (lf 3309929))) (node (node (lf 53330676293661) (lf 819749697698054188) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874249) (lf 9150639022727563657306) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574823) (lf 7453178234893030866952) (lf 69826572574823) (lf 69826572574823)) (node (lf 954848892238331932) (lf 1044928579018211370) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 1342130966965346338) (lf 954862084565925940) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912858317001) (lf 1130507969470382092) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 7674755336560062316552) (lf 16577650871) (lf 16577650871)) (lf 963872584167505978))) (node (node (node (lf 5167620109) (lf 1035951068658057312) (lf 5167620109) (lf 5167620109)) (node (lf 65424633159703) (lf 954865384040333370) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 134701315047462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 8191075026037589147668) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768341) (lf 126451354222616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575601) (lf 963882477960216652) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798918) (lf 1130534363923857512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473785) (lf 7674566195271317061658) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 900814491930394668) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 125352782200932) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161873) (lf 6493992579054663139336) (lf 7584161873) (lf 7584161873)) (node (lf 963864887586111532) (lf 1044942872669372484) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 1351106279510458404) (lf 9150639001836842729524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698602707) (lf 1103478675661520916) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 666609715362562060) (lf 1941693) (lf 1941693)) (lf 1035933476472012864))) (node (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 1581237) (lf 1116994970223247418) (lf 1581237) (lf 1581237)) (node (lf 1585320401457250336) (lf 1130517867088445482) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342667) (lf 8560145015501272629268) (lf 3342667) (lf 3342667))) (node (node (lf 120409073885339) (lf 819740901605031964) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 981901275455766612) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 5534689829625983565832) (lf 66527500738633) (lf 66527500738633)) (node (lf 102263909990424) (lf 8781532972581023940640) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 125906229436549) (lf 1026915280557473836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104516) (lf 1130485978969063432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 765686708141637640) (lf 2007219) (lf 2007219)) (lf 954862086109429812)) (node (node (lf 8707709976289488437388) (lf 8043645207327418089526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1103489670912180246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925793) (lf 6272586616372495335436) (lf 925793) (lf 925793)) (lf 1008916276754251848)))) (node (node (node (node (lf 1335443) (lf 1117004867103031372) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 8634085132875273601078) (lf 12953460911) (lf 12953460911)) (node (lf 136354475983060) (lf 1130494776672829472) (lf 136354475983060) (lf 136354475983060)) (node (lf 3424537) (lf 936825693676290060) (lf 3424537) (lf 3424537))) (node (node (lf 10403111059) (lf 85770362912792) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1035933474928508992) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 1130517868430622782) (lf 15504007331) (lf 15504007331)) (node (lf 3293535) (lf 720658408449245206) (lf 3293535) (lf 3293535))) (node (node (lf 88521223348365) (lf 9150638988642703196188) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229559387750471) (lf 9150611998930776129622) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9224435015574619766954) (lf 7231799291609604079624) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 9329049624) (lf 8781442903887011250214) (lf 9329049624) (lf 9329049624))) (node (node (lf 1450149) (lf 7379562419573154644020) (lf 1450149) (lf 1450149)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 8781505937789120135176) (lf 8121147447) (lf 8121147447)) (lf 1035927978913873974))) (node (node (node (lf 1122439) (lf 1035945571368353878) (lf 1122439) (lf 1122439)) (node (lf 169328347856916) (lf 7822284280641524072506) (lf 169328347856916) (lf 169328347856916)) (node (lf 9224371956382669815962) (lf 1103478676735262756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957683957892) (lf 1117004865827602456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691405495) (lf 1026930674659786824) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041039229124) (lf 1130517869235929162) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457387) (lf 936831191234428950) (lf 3457387) (lf 3457387))) (node (node (lf 123708011454621) (lf 7527109346167288709164) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495625) (lf 1117012562812010586) (lf 13490495625) (lf 13490495625)) (node (lf 131407411994799) (lf 6125039683181291503624) (lf 131407411994799) (lf 131407411994799)) (node (lf 85770967580700) (lf 7674728336952530599984) (lf 85770967580700) (lf 85770967580700))) (node (node (lf 102816082649251) (lf 963869283820683316) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322191048) (lf 1130517865075179532) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040055) (lf 8781587002582412951560) (lf 2040055) (lf 2040055)) (lf 1035930177937129530))) (node (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292327) (lf 8412697184591615311930) (lf 12819292327) (lf 12819292327)) (node (lf 1576329145255452762) (lf 1130517866820010022) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685140) (lf 136347495825432) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559201) (lf 9150611993433217990732) (lf 12953559201) (lf 12953559201)) (node (lf 1108013067185963174) (lf 5903588682303826657288) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3416479) (lf 6494019610548032061466) (lf 3416479) (lf 3416479))) (node (node (lf 11611185315) (lf 8265060173910305767468) (lf 11611185315) (lf 11611185315)) (node (lf 129207314800843) (lf 1053968765098475622) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488242360368) (lf 8191093033839028895752) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 1026915282369413164) (lf 8560226106682844512324) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 103915460059301) (lf 1116991672091082804) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 134700107087892) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 5682272791614206427148) (lf 8523735135) (lf 8523735135)) (lf 105562445316160))) (node (node (node (lf 401421) (lf 1117021359509012586) (lf 401421) (lf 401421)) (node (lf 136352328237236) (lf 900825486107148352) (lf 136352328237236) (lf 136352328237236)) (node (lf 123710025113761) (lf 1130534359763107882) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375445) (lf 8560172037099036901396) (lf 3375445) (lf 3375445))) (node (node (lf 8043618171440365453450) (lf 837755301054070812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182403) (lf 1026937271729553492) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 6272559592575707807752) (lf 128108608659657) (lf 128108608659657)) (node (lf 109960491499544) (lf 8560226086891635212320) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 161635054706722) (lf 1035922479812231212) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912724082885) (lf 1130493675550572552) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 8560054936911655288840) (lf 2023603) (lf 2023603)) (lf 1008905281637974068)) (node (node (lf 16040468655) (lf 864791192469504054) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1130534358420930582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 7674539165976971395084) (lf 3219847) (lf 3219847)) (lf 1035937874786959432))))) (node (node (node (node (node (lf 1138821) (lf 954875280248963148) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 9150503894947532996662) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 1130500273828397082) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 8560009903114404757516) (lf 3326211) (lf 3326211))) (node (node (lf 401441) (lf 136348770959472) (lf 401441) (lf 401441)) (node (lf 1414164371814629402) (lf 954868682575216704) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714698912) (lf 1130514568956166192) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3539285) (lf 8191264177221939052564) (lf 3539285) (lf 3539285))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1053958868554301524) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 7674512142180183867400) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 119855827861528) (lf 7010528450110397169700) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 15503581351) (lf 1053936879261270060) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 1130500272620437512) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 7453277314084833198088) (lf 1859763) (lf 1859763)) (lf 98965107228724))) (node (node (node (lf 4630683653) (lf 116557561593940) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 1026920779055136822) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 134700912394272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 5903633724897170210836) (lf 3326235) (lf 3326235))) (node (node (lf 46732801155093) (lf 1116987273641295896) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 1116998268758130752) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264581) (lf 134703328313412) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375461) (lf 8781370837496880168982) (lf 3375461) (lf 3375461))) (node (node (lf 8117288054694580748428) (lf 7822230229749414133804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 117656200806486) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 8559964864919107715080) (lf 15906676941) (lf 15906676941)) (node (lf 774704907143184412) (lf 8560199068592405823526) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1908913) (lf 900818889037381684) (lf 1908913) (lf 1908913)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8560172030501967134728) (lf 7986798647) (lf 7986798647)) (lf 1116992772206690358))) (node (node (node (lf 109960357789828) (lf 117656804900950) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 8633941019886220738618) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 8781343814799604269076) (lf 3424565) (lf 3424565))) (node (node (lf 1252030384833749010) (lf 119854284357656) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105565935583406) (lf 1053952271484534856) (lf 105565935583406) (lf 105565935583406)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 8560289131788860375062) (lf 3359091) (lf 3359091))) (node (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249731208) (lf 1117015861346893920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407076245678) (lf 720650711867850760) (lf 131407076245678) (lf 131407076245678)) (node (lf 810742500255236140) (lf 8560172060188781084734) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 8633913990596238000266) (lf 1026919678603984948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 1130488178797658132) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429)) (lf 1116994971498381370))) (node (node (node (lf 918828891447050372) (lf 1117018060974129252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 8634103149472806371386) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 1130534359494672422) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293511) (lf 7010528441314304147476) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 774704905331245084) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1053954471447314508) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7010393326728413020168) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567060045848) (lf 792721500045443104) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 12148121765) (lf 8265105209906579554348) (lf 12148121765) (lf 12148121765)) (node (lf 8634058123378647646346) (lf 128651317084266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 747672309632122888) (lf 811059) (lf 811059)) (node (lf 1116987274916986924) (lf 1044949469739221062) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 103915460010125) (lf 8486340043499488362550) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 1130488178931875862) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040505) (lf 7231799293808627335180) (lf 1040505) (lf 1040505)) (lf 918844284206678088)))) (node (node (node (node (lf 1138823) (lf 1026932874287022156) (lf 1138823) (lf 1138823)) (node (lf 4362477613) (lf 8412679167994082541622) (lf 4362477613) (lf 4362477613)) (node (lf 15101255881) (lf 1130514567479771162) (lf 15101255881) (lf 15101255881)) (node (lf 3293453) (lf 6494019602851450667020) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 136348771008632) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 981890279399964736) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1103509463866605616) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 8781695095570539806740) (lf 3490135) (lf 3490135))) (node (node (lf 1279039888305586188) (lf 9150548916650155622428) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412634141899923931268) (lf 116556689178708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 5682272789415183171592) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 125353386082328) (lf 7674728330355460833316) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 11208532105) (lf 8043600170231632674868) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 134699301781512) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 8781442887394336833544) (lf 2007269) (lf 2007269)) (lf 864791193341919286))) (node (node (node (lf 13221568645) (lf 981902375571374166) (lf 13221568645) (lf 13221568645)) (node (lf 12550856883) (lf 1053942375879884854) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224209946) (lf 1130525562998865952) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 7231799298206673846292) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 98964502642712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 9150503904843137646664) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 138002668585030) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 7453250300183650320406) (lf 3506533) (lf 3506533))) (node (node (lf 8117414157133615890572) (lf 8043600165833586163756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 1035947768579670106) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7010456377123196321800) (lf 1957999) (lf 1957999)) (node (lf 837755301926486044) (lf 7453340383171314171946) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 58827831877675) (lf 9150503893848021368884) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 1130496974353940492) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 999873890375745544) (lf 16712130743) (lf 16712130743)) (lf 864793392365174842))) (node (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 9002857884217955877012) (lf 8043699252721969889338) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803997) (lf 1103478676869480486) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 7231844334202947633172) (lf 3359031) (lf 3359031))) (node (node (lf 117657878806662) (lf 125351842578456) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738356162593) (lf 109959619412040) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 1130531064717836382) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375481) (lf 6493974574551758274586) (lf 3375481) (lf 3375481))) (node (node (lf 15235063971) (lf 8633941012189639344172) (lf 15235063971) (lf 15235063971)) (node (lf 1486237360156401730) (lf 1035953267077333092) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 62129856913457) (lf 8560009900915381501960) (lf 62129856913457) (lf 62129856913457)) (node (lf 954857688062918700) (lf 909834881834991684) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 26941055131661) (lf 9150620987438333214772) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 1130493676355878932) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 6493920523659648335884) (lf 2007261) (lf 2007261)) (lf 963875882433953856))) (node (node (node (lf 1695883) (lf 126452897808486) (lf 1695883) (lf 1695883)) (node (lf 1581239) (lf 1053944574903140410) (lf 1581239) (lf 1581239)) (node (lf 122610177982670) (lf 1130511270018580522) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244363) (lf 7674638249566820237332) (lf 3244363) (lf 3244363))) (node (node (lf 1270064576834265106) (lf 810733703289798684) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1613893) (lf 9150548947436481200212) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 7674476113383164837896) (lf 66527500755017) (lf 66527500755017)) (node (lf 100064618266648) (lf 7674728328156437577760) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 15369281669) (lf 9150566939844758159404) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 8781397851398063046664) (lf 2056437) (lf 2056437)) (lf 864790093830291508)) (node (node (lf 8707655931444491223180) (lf 7379562420672666271798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916693) (lf 1130496975025029142) (lf 14295916693) (lf 14295916693)) (node (lf 991345) (lf 5903651734897633214476) (lf 991345) (lf 991345)) (lf 963880280480464968)))) (node (node (node (node (lf 1204363) (lf 112159246647372) (lf 1204363) (lf 1204363)) (node (lf 1369155863667154988) (lf 981884781841825846) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16711950549) (lf 1130534358689366042) (lf 16711950549) (lf 16711950549)) (node (lf 3293463) (lf 8781442889593360089100) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 1026906483658555416) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 1008911878103760960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789603) (lf 1130511271360757822) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 6051252714582900473878) (lf 3473755) (lf 3473755))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 981902374967394390) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234498250) (lf 6272568599774962565128) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 128651921014808) (lf 6494019617145101828134) (lf 128651921014808) (lf 128651921014808))) (node (node (lf 1368201) (lf 8633913994989921583156) (lf 1368201) (lf 1368201)) (node (lf 8117504253868195217548) (lf 1130517864806744072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 7674701293364533772296) (lf 8523817079) (lf 8523817079)) (lf 1008906381149601846))) (node (node (node (lf 11074183301) (lf 1026938371845161046) (lf 11074183301) (lf 11074183301)) (node (lf 12550824083) (lf 100064014762038) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 8559964871516177481748) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 105560632983576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956087) (lf 8486529204579442917448) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307766132933) (lf 138004279394374) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342697) (lf 7674728322658879438870) (lf 3342697) (lf 3342697))) (node (node (lf 4362346521) (lf 9150404810258172526636) (lf 4362346521) (lf 4362346521)) (node (lf 12101532530700077006856) (lf 1053962168028708954) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324327) (lf 7674539163777948139528) (lf 69826438324327) (lf 69826438324327)) (node (lf 963856091224653852) (lf 1071950177185087530) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 102816082665643) (lf 9150539922645040398388) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 1130511268005314572) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117028512710705334) (lf 8191264170624869285896) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 981886982408585274))) (node (node (node (lf 5167751181) (lf 1053965467436007520) (lf 5167751181) (lf 5167751181)) (node (lf 11437512784544503578662) (lf 963872582355566650) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 137999849930790) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 8560009907512451268628) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 128650377510936) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575585) (lf 9150548943038434689100) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365787996386) (lf 5460866824533992112136) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539321) (lf 6272631660065350516762) (lf 3539321) (lf 3539321))) (node (node (lf 8338730055520019054755) (lf 7822338316140471222316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 1117018060370149476) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161841) (lf 7231862342004387381256) (lf 7584161841) (lf 7584161841)) (node (lf 981879286095626284) (lf 7674755369545411149892) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 1351104630041640972) (lf 1053941277307781172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 1130500273425743892) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 7674512144379207122956) (lf 1810621) (lf 1810621)) (lf 1035933476740448320))) (node (node (node (lf 113261375733894) (lf 126452897923174) (lf 113261375733894) (lf 113261375733894)) (node (lf 16711688373) (lf 102263038017594) (lf 16711688373) (lf 16711688373)) (node (lf 15101321437) (lf 1130525563669954602) (lf 15101321437) (lf 15101321437)) (node (lf 3391821) (lf 8781505944386189901844) (lf 3391821) (lf 3391821))) (node (node (lf 837755303000948874) (lf 819740902544556060) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042086981) (lf 8486529211176512684116) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 5682263782215928414216) (lf 66528037642313) (lf 66528037642313)) (node (lf 105562176487448) (lf 936836688792567840) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920104460) (lf 1130488177992351752) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056439) (lf 7453250292487068925960) (lf 2056439) (lf 2056439)) (lf 954862086377865268)) (node (node (lf 11879702699) (lf 8486367065097252634678) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1130514567211335702) (lf 1761367) (lf 1761367)) (node (lf 925761) (lf 6493947545257412608012) (lf 925761) (lf 925761)) (lf 1026930675263766600)))) (node (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 8486529194683838267446) (lf 12953460909) (lf 12953460909)) (node (lf 136353804878024) (lf 1130496975696117792) (lf 136353804878024) (lf 136353804878024)) (node (lf 3490073) (lf 1044912086343794700) (lf 3490073) (lf 3490073))) (node (node (lf 12013756563) (lf 810742494416699416) (lf 12013756563) (lf 12013756563)) (node (lf 12685107381) (lf 1035933475868033088) (lf 12685107381) (lf 12685107381)) (node (lf 15772442819) (lf 1130525565012131902) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 7453205264187376533526) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 1116978477548830748) (lf 103914654638229) (lf 103914654638229)) (node (lf 1468229559387742274) (lf 1035945569556414550) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9224444022773874507946) (lf 675614715594063880) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 136348502523928) (lf 882796791127900198) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 11879620745) (lf 8633941016587685855284) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898083468) (lf 1130534357481406472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 882780298453483528) (lf 8523800679) (lf 8523800679)) (lf 1035927979182309430))) (node (node (node (lf 1237127) (lf 117656804786262) (lf 1237127) (lf 1237127)) (node (lf 1387137825643986964) (lf 7896071256936496496698) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 6493947549655459119124) (lf 3457325) (lf 3457325))) (node (node (lf 954862087519248516) (lf 1026937269984591896) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115691405487) (lf 8634112164368642523208) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041039229092) (lf 1130525565817438282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244399) (lf 999881586957139990) (lf 3244399) (lf 3244399))) (node (node (lf 12886220956) (lf 7896044227642150830124) (lf 12886220956) (lf 12886220956)) (node (lf 15638077641) (lf 9150612004428334268512) (lf 15638077641) (lf 15638077641)) (node (lf 131407344877774) (lf 6272613635771236352008) (lf 131407344877774) (lf 131407344877774)) (node (lf 1116978478555529244) (lf 936845484885590064) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 129204361715875) (lf 9150548929844295155764) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912791199944) (lf 1130525561656688652) (lf 114912791199944) (lf 114912791199944)) (node (lf 2040041) (lf 8560289124092278980616) (lf 2040041) (lf 2040041)) (lf 1053944576446644282))) (node (node (node (lf 112710479093893) (lf 1117015862219309152) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292311) (lf 8486484160886587736122) (lf 12819292311) (lf 12819292311)) (node (lf 1576329145188302934) (lf 1130525563401519142) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3547567) (lf 6272640663966070390804) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 8456634392) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557105825) (lf 1035940071998275660) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365787996326) (lf 6051162634893771505672) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359103) (lf 7010528444612839030810) (lf 3359103) (lf 3359103))) (node (node (lf 12148056227) (lf 918828889500385324) (lf 12148056227) (lf 12148056227)) (node (lf 129207314768067) (lf 1117019159479058534) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 8560027915313891016712) (lf 974947) (lf 974947)) (node (lf 1035922481355735084) (lf 8560289157077627813956) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 130303739125901) (lf 7379535399074901999670) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 1103496267847827476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 5903633720499123699724) (lf 8523735103) (lf 8523735103)) (lf 1116998269764829248))) (node (node (node (lf 663565) (lf 1117021359777448042) (lf 663565) (lf 663565)) (node (lf 1531963) (lf 900825487046672448) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 1130507971886301232) (lf 15101305041) (lf 15101305041)) (node (lf 3391829) (lf 936830091722801172) (lf 3391829) (lf 3391829))) (node (node (lf 981886983751221386) (lf 8043645193033766928412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 8634112170965712289876) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257893) (lf 6493920521460625080328) (lf 15638257893) (lf 15638257893)) (node (lf 112159246352408) (lf 8560289137286418513952) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 161635054829607) (lf 9150620983040286703660) (lf 161635054829607) (lf 161635054829607)) (node (lf 130306155323595) (lf 1103473177297993736) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 8781415865796572561416) (lf 2056419) (lf 2056419)) (lf 1035926879402246196)) (node (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 1130491477735243802) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 6272613637970259607564) (lf 3252619) (lf 3252619)) (lf 109960491827272))))))
set_option maxRecDepth 524288 in
private def p26525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x407e80f8c58a0433f64300901f811601f480ecc5d0bf62eaa80dc5c3010e022c60e833b18b91a9e2f38a70876b15ac1da86a6a033177459b50178066018a80ac1490c0a404e0d9862f20231b6c31c50058b8a17048028b58a01f022c608500d8a662cc2805c083172525ee2e0897b130214cc7fa5009809200a403150078b8a1704536853314d124662e285c3165e29ac07389189ff300fc02385cb0b9200a4015812c9fdf01f45d745fb874217ea7f6c0831705198e366866292fb18d434f86668c0b05240be46019fb2085c6288ff90c0200fc7f38c6b029225f4014804706423ff40be86350c0a199c642831b05ca3e446404b4989a20b9c18f497d970e02047f78c208bf701242e185c10bf518067fc8fd918a22fc47f38c6b029225f45c3808118423ddc7f68c0702f6024c31986010c2a031c06b8bd705ae047409f497d9fb2085c7fc8fe70052314463581490092172c2e385c50afe15dc2b781a9034213646488c3f097e07b4265806702fa18c42ff86bf1692322c2a6897d0a7240160d78a6a969317041c683811902321c254850b1691400e17383f9063d3f9e2e282011fcd400600e81c89fdb17141288fec9fff3ddc6104ffd89a232127fccff90b8a0b145d9807b05ae30827fccff919162ecc03d8c2104de3fee24281429ff301fc5d94fe980963fa27fbc47b02853fd62e0897d130614dc4c54ff3809e3fc61d080769fcb17045548aa10a6e2a727f1c08b01062e5a7ecc2050b8a3f624b8c049023a3f92311c6c10c45182e2e285c102a2072210bc2170c1632540fd85c5043e0b1a305c60b12e2012410b85cb0b8e17142e0820d03da08040e4800b1fb7022c0418ccd1f2e2e7a7ecc25d0595182e4b8821703c2182c64a4f7782261b224bac5c51fcd188636d862092e3085c4b481fb0b8a0b1c10b821f12d3172c2e385c50b8207c40fa804d0402052c0e4496788f611aa16cc5c503f60b6416349538c461b0433846c98b8a170c02580fa842f085c49f8c350d9232540d28081173d24fe2e282d7058d1b260438c34842f0a0c63e821703f632540e6860b189519060bd862d8c2a1b04319460b8342020c5cf42178b86085c4b8860b0bda253230bc0291f2d085e10b860b8c2e07ec64a808705ae30d210bc5c5042e254c16282730be626321dac6e10d8d0a0e2e285c1009a3fc210bc2170506170c3058cd10d9200fc1da82d9186a18b403b83a301123332316cc350b961724024804b178a04ac60b81050e4d182e10b8283007e182c1da82d9186a01ec0448bc5199a01247f48077182e0e842148cc4876b00fc64a808b00fa020c6668bc5173e0124014804700ee0ed4033460b8b861704036807503f63fa464a8c170852022c03e860b198917ee1c08364842f0a0c2e282c5058e094413381fb0402319c64a8c7d029205ec31685fb0c82085a305c365199a0e045e242178bda17a410b42838b8a170c5fe828319a224fc1638075040211bc63e83f70c1602340498fd8927f0a0c66885c30c2e1b260fd8c95010e022c61a833b1999185e2e28fe285072ff42e285c308b20a0c2148c17009603fc7f9808d18fa182c7f1804b0b86171407d81fb192a021c61a807d02262f12305c5c5058a0b1c12882050192319c2edc617029205ec213c6050c690a0e22a845908a63f6c4ba85c90b8a170c2e085810aee33140278ff3081231f44b3893f12d2123428686bb0c161b241418c1701f603fc00f836900ea0e84163813d090d0a0e21382830bb63dda7f4c5c50b863fa27f9c5c50b823fc610081c49fdf171412f8fed85ae0b127f5c04b1fd13f9e1638fe384de0b2a7f0c14902f53f6e7f08fe31fce01b40fd8fdb19293fa604e80fe9fb7171c2bf856f0116333403e8083178a2e7c7ed8067071a011c28284bc9fcf3f842e282ca9fcb00c40314fe38b8a01c41654fe184e63f5a7efc3f301753f5e7eb8fdd8bce3f427edc5c70afe15bc016802f09853f667ea8c169faf26342f489889fab17142e18fd3809603fa7e8c5ef13153f367e686549f9f039c08546458dba1912327c6e10c9d3f3637086429f970f241f24fc9818a0962340c6c90ad5187e36986808c13031421686930c121a2c1fe460d8c1a187a7e3c67d0d231b84348468d8d1a10ac30586949f8b0fec7e1c67d0d131b843444979847a192c306868507c925d64bc85e912e93f0611e86298c52191e36986469f7f0f2c2164fbd882211ba251c01d003e128a7ddc1550406070a7dcc0c507f93e062bf85711f013ede15485d89f6b08040e04fb383fe070a7d8c44d0a4e0c0c1ca4faf878e0f8a7d6c009003e0c327d5c2951f5201340a58201038507760a581dd0381091e123809901690a662e282a105313ea62e282989f4f0a9c2ec4fa5807a011a7d1c6651f431b0430a4f9f80de01cc0114f9d829a053c2c54f9b849a02d27ccc5bf08453e5e01e8341008d3e561d580769f2711241cd4f91807a0cf40234f8f88920e7a7c6c5c10b8a29ca7c5c1fd0a8d120e24185d89f132e4c2148b98867711f41d1846a82eb00f419d804682cb05d40b280229f0f11447c2c2af0bb13e0e2c085731f030aa47bfc4510bb13df60a881c08a230d2c28846a98dba1aa27bdc4490bb13de61a584309eef12342b54f75877201da36fc6e10dbd3dce1e883d300453dc611482b305093dbe0a881ff0315) (q (ReplayFast.packedGroup 6 0x30fc25f815b14cd0a260e5899f18d63fa45f88c7f0b9617042e2826f05c627a43198253031a3142115c5c10b8a3e341158a4704f61a9a115c5c10b8a0844537420b980e02ac4ba8c090b8217143e08f8d0396172c2e1822b00ea082c60081cd03a630145d181c70406002c60b80630bc6304c2358a6f0422291c09e82e2841702ac4ba8c07045617042e287c1039606345518c0300ea1704602820b029206d431d86cd0c621814263853e845717142e080ab0f82072c0e28c05039a30040c681a3180630540a481b50c761b343188605098e132c2a08c1681fb17bc5b340ab92ea1b643088289015631fc0ce8c410bda2f1a055c6d90c2230247f48bf30396267c636822b0caa1b8432181cd039e2ed407e8bd9011e02ac5a0c22704751b6630886d904a2184c0e5899f18da2d040e681d118fe2ed40d28b891eee0204611499f809617042e2899e968331040d0819d1712020c63f4aa38296071a309c5c50c251b6612886110b8a3024309d01f059518460e585c10b8a1844309825105720acc4418881154a1b6460281c7003a05446018253019a2f9a36cc5c111060ac40e585c51fd2185413a89d70db2267e0e38991803a3f5236cc56f0afe171c2e08bef1876094c0ad8c4d16a2066425f422b845618441458229044e0a2415a85c1132217044cf826d13f1184636c8aa316820ad46238611033a2ddc629c083180d311e60081cd180e2f1e2b7857f0b8e17040d384bf178e27e4510815b13212f1e137826d133e056c54c4b418ade15fc2e385c114662d0460081cd180e069c13689d7097e056c5a84b418b8206741378c07154a08445b34aa38db20ac40e585cb0ade15fc2e385c104a20ae4159888311022a94551818d0346067413a8c03180e0b8c4eb88db04a6073c5f38ba3019a00cc4b8801d00ce2f1c0bb80a7097a0c0c5854aa38ade15fc2e385c1180209d40e689d7180e056c5a881a7097d1b6615885c10c260ae41598aa50c2a1b624bdc15b09e2311a36cc5c111b609d44eb8fe90096172c2b785c30afe171c2e280ff012e18cc17181a7097e2d440ad897b183118ce0d682e11eee083c5d981d1187d185602585cb0b8617042e2819d04f60b8c5b480fb027a17c45a0461385120ad414485c10c2627e413d85e71461184e2e0826f04e6179c55142898b8228cc1378273154a17cc5b4422b850e0a241158229044e02ae8108975015518460d281a1180e073460040ab839630245c48fe917e640a45da900901fa044c5ec8c2301aa3fa45f980fd17b2031c30986150db21b04308863301563f840128c53031e3102814c1d1039e31040cf8c7ea0434084604808118463ddc03c8bb48157012c2e185c501fa2f64055810101f503f602585c30b8a025c08b80fca043171480f82c70b8226461378275132125d64ba901f841207ec0bf500b84520ae41435005874a15127facc050a16303a7c4cf8916ed3f9e1d483a50756022c6638cbd0852304265bc96f08b225aa637c3ab0a89310e2e08544986f0e9403b4bed898e15025e7c3ab08d52d6604b8fd492f72f3c06a8bec84bf00fc12f46bf841a05fa12fc25f019918e61138638841f083c8148bae8c03035c0634215810601f45b6420f83a6073c61d417f9fb21804107901f041e18040bf81a12016068410a463984763f3414345ff8dc2195229cc5530a9e332a141c4cb09a232da0bfc17f041e18047ec82170b96171c2bf85770a7213641418c471fce153c26581ed187640144bd42838afe15bc2e384bf0356172c1418fe703da17fc2a7853118f207344bd45ff809e3fd40e681d318e22ebc63c84d100522d2c03384a9070a31ba141c5cb0b8e408c141897b03da080449f85fd810e30aa141c1cb039a0a0c639453983521804107900b0c020856041807d1fc617ec5b641b3839a40520bfcfd90c02083c61b817f0b8a0b141288217042a40847ec85770afe085c30085c5186e0b14128817f09c205247f0862f0bfa18e40d981cd0a7206a40d1808316f914e62e0902d2056084465b84d116b108562e0857f0aee31640a48fe10c5e17f431c81b3039a310c0d184d92056330a0bfc5c5058a094410b85c10afe15dc2708fed0402313463884d1153605fc31885ff0d7e085429c4fed8b8a0b1a631c201058d315e0438c1e986f18047ec82170afe15dc16b8c3709b2315c0438fec9773170c2e0804f06ca2ee41c08cae98af1704631854f18ae13245ac4c378c0206a448cc08701062dea107c6011fb2085c61b89190a16021c041820f05ae3fb40d48b7a841f30dc48c8149042e142c30085c50b820b1412882731fc218bc2fe86390366083c55185e7154940b62e08a9b1fca14d45524fed8b8215fc2bb84d9205630ca48cc60112320a0c043808b010601f460f8c7517062ebc16b803d0052011c02480670776050a48cc6010b96171c48c81ed03423fb248cc969009230dc10b86011fb217142e185c10afe15dc10081c9127e00747ea808701062ffc5bd81a909b230cc2a784cb165e24645ac834b00c22b7a815c54f09962d62814c1cd1751409e0158fa4a04b17045198a2f0a6a28a261bc2171fb218048128c4d0a16172c2e385c1204e307416b9029034607b461b81cd130e17b44a750298b8215fc2bb84d918c6153c5b385ed1fc9409e0438600a04b080449f80871839408e62c84d11955) (ReplayFast.packedGroup 6 0x30ec040808300f2021450d8c4317b20b646164cd585aa0b1a5ecc04f0b8617045ec4c3b954615dc2e08be70afe138453285c5050233542f18c3a99ab01e40428a6697b30e845ec8368994b13340d38cd4954b085c6524a6597ce299455281f7188f020c0428c439eda17ec6454aa5810a2a92532cbe7009e17042e2808300f2021453281c9002601dc1d08c8b038a2ef261dca7314da14c453b4be78852311c61d8429188e2f9c0fc8c4297cf2a8c2148cc50bc63e34639828117cd3e36623842903ee310a623caa3085233146238c730102020c6158c8705b2326c14085e31f1a2f9a7cdca6d032a135a7c6c5c10b8a29cc2bf857714ee065429884d714d92f9e5f38cc4988f10a40418079190e07145dd4c3ba03e326a5f3c57f0aee1714270902314d92f1e0428cc70bf601e45df4aa395462f1c0fe808319192f1e5f38bc7154730ec55181fd0852311c2fd8f6d810601e45d94c4783fa310e0418c8698772a8c0fe80850106322a551c5c1200a2a8a602cbbb03e224ee0e7893a97e70fdc0674be7874a310a5ecc01500ed2f1e0428cc6954717042148aa3075215125a8c2090a892a9603c8a649547021465e4a9b874a2a662e08a7184061512533cbc50bf6333250dcc9f193a2ed42148a1a94cb31dc5d78c75085217ec63949f993f2326a50ec2810b82171450e4a2987e6108a510c0ab1fea305a489c5c30bc610a44894a1d8a16177c5394a1b8bf6326a49dc2cf050224ea50ac5c318da31cc2f18429166127e6285901892f7170c2e2897b05660adc53149f58b8617144fa8a93057229024cbc0371f350aee14082ba92f7170c2e28a1b056a27924b4cc7f04a62fc231ec69f0c79253e01f8407019d236e04a825e8cd3197433441c5809217042e281db038922060fe85448f83013430c47bf8bce2d523d0ca2b05722d823b1c57f0aee137236cc28103611a9e7ea8097025d1a4e0fb81c88c3317042e286188caf1b7432b467f8bd22a9232ac04903c2405a319c2d9180d18660a881ff0391180e34f860285131b74349428785b225a210cc6dd0cfd03ee113823c81c3089c14340ab815608644ba80e101f60a2430acc23010e31fa305c1a919450a2607d828918fd0b4663f85cb05c60a267bb807d176903ee7f487630b96170c2bf85770b8e17042e2828905a21b643df82e304f603fc07d8f77003a04f40f881f5039206340d1816900ea080c26c846b0c2a182c2e185c1057228545188a1d144228a4812845509ce3db2305c5c30b8217147c68a6114e229945338a6908aa139c66742d18ec6172c2c185770b8e09a40c2860b031a09bc0f6888085131d8c2e585830aee171c1668881051209a40c2860b0c650a2616685c10b8a0a22070c9750b82171460482d101c20b34144c6a705123e32070c0ab12ea302416886d90432301c2e585c701c207b40d0808316ed03862e5821912ea302416887bf05c604c413a87a1180e17040d681ff0406300c60b894f0f82275c46d8a33044e094c14586550dc2186404180e08f83170c4bd47bf8b8217143df42d18f4208646038975181202ac1288185180609bc3e0820305a2261e0438bfe85a3305c60385c30b820b44552897b8bc6304c4b9c33b201d253e60b8c070b8617042e28f8d0bc6304c19d8c111267154c53748818b8217144a18987056a253a3e0cc050292404c7f047a192ea086405587c10f42300a3e0cc090ec617042e2860b0f8222044a18987056a09bc4a748818b96171c31947c19812172c2e386330db11efe3538a468db317042e286d912851e8605582190ec625d42e581790f820b8c137827b0f411d8e2e585c70b82013402481f10ec51e8610c8c0712ea30242e185c10f7e1e845198a15011601dc6088fe70676305c2f18c128f7f1efc10c8975181202ac2e585c70b82171415c8253130e22045b48be7019a00740e48c0503da40540d18169182a139c5a847bf843225d460480ab0b96171c2e085c512861efc4f48a7104a62f9c066801d039230140f69015034605a460a84e714cd1f064998bff12ea1f0401f8219180e020c045807d027e050c5bb8c1117463fe40248f74926708640438c068f83300c60485830aee17042e28be704d2094c35389e88c6706340f642198156086416a80ab043208ae80f8fec843308642e0863318121f0410f86a704560ad45b3856f0afe171c2e0819d034e09cc60a84bf16d213c45a8422b8c66069c1158c148f8318cc60482190b82261c15a82b9129e09bc49946338432160c2bb85c11fd2064413486330d4e087c36cc987057224ca353c5c10d4e0acc15c8aa48d4f170451982b513f118ce0d38ca304561704308c5ed0bee2d9a115c5c10afe15bc0ce85c7034e12fc11581910aee2a6455084e509ba2a6a115c21f04f6260c4b984f1130908662e085c51286087c10c8a6f148e3fb41158fe90b8a17045378f8d0ade160c2bf85770b8e06440ce81a704d212fc4f48a67056e328c27284dd14d108ae7c6856f0afe171c2e085c518120adc4f4819d034e09cc60a84bf14e213c4533420b8d9a18c47f040ab841602ac1154289856e27a2115cf8d0ade15fc2e385c10b8a06740d384bf14ce17b4523827b04ea29c44cb897b14dd082e0558f8d0ade160c2bf85770b8e17042e2897504163fa41158c7f0512291c15b89e904d209b40c68199132e))) (q (q (ReplayFast.packedGroup 6 0x17142f08b888ec706545bd8089172d18ce0ca81a5170518c626e85408c0307f42e081a70ec615022edc195036b06945c44195836a065466585da832b020c04081b5032a18cc5ff4369875618ea0dac369036a176e04080831ffe3db21b4c1b5032a314a0dac1950156170c2e085c510a6176c6048aa5009603fc00f81b50a16326c1b483a10c6106d62ed81b503ee31b22edc8531166176c3e081f90f6e286c0278a6e8bb722cc0ca85c30b82171443b85db009e0da4606801f01fd176e43b88531166065405585c30b8a28540258fe901fe1edc046809703ee176c7ec888118e5176e5fe8c7d18ce094c2ed860091030654055850b010201e460f8f77175d21de45985c310ee11ac23c863090ef22cc0ca85c30b8221dc0278369003e3f5403c86310bf62e8a43bc57710a615fc27088b3032a02ac2c1858110ee3fa43db8269081207dc44089f90a16408c65f8bf70bc6297a4fcc08100f227e243bc5770afe13840ca8c171806304c50d85e309a201340fb887700ed1ede2e185c50f6d286e0ca8a20916706440ca8085143601d403780ab0b8617042e288b31fce303407f801d039231c42858cab17b232ba50dc07500de065405585c30b8217141d18a1b074e304465e80ff0a1600740e48c74916715dc429857f09c2021403a81950b0222cc5ec8ccd1822317466384d11fd2178c5fc840914bf0fe459048b3832a214c03a806f0156170c2c185770b82171452f8fe901fe09a400e81c9010201e444089f90a1630ac7bb8bba910315dc2bf84e118ee22cc4404a5f832a02ac60b8ff5038a01e45d1460197fa2f943008c66942b0654606460184a618024fccc351eee2f12459cc7d09a23132440cc7d189a2fbc2f182531459214e30c86308f6f012c07f801100ed18c60ca808100f202146168bbd1eee304230cc3a50c6106d60ca85c30b8217146048c6d0096400407f41958102020c0ca81b5184205fc104893e836b332c0cac085010602040da87b7032a186461d8c99191918660c88195036a020c03c80850f6e22cc04085c30b8218646238bb5154a327c2fd89f88c3317142e181b5032a0a043db8a630b8229842bf857709c2297c29b8c67194a32ea0cac083032a1edc0428081187606d47b6804918d618647fc8c84832b06d40418079010a1edc45980810afe15dc5e38c2911022a6402087c103f231dc5ec88531772065463c84d70992285254cc07919aa02040428c290f6e2f1c0da87b70afe15dc2708f8d09a2170c2e08b2c9167170c2bf85770b8217146458c9d199a2f9c1408fed14c2298c663850b0a6e32f452f83a7154613823dbc08317da0e943188c8517da0e9431880831eda01242e285c3036a2a6463f82810f6e01dc1038c510bf6321c1738fe113ca25a406988b3019a0fdc022808d063203bc80ac6210cc13f865f683a50c62020c54c8c7f050217140da85c31eda01243db8077040e31440408c2104a23f8413790150c692fb60428079010606d46458c9d17ce0a040c881fd0b8615fc2bb85c517da297c80cc1a709b9405e1678a40a02b1a7c09f8625020203b24fac1cf128125ee4bd89f495332a64635501387ee11ba806c54f16752cb65968b2ea013136459850078b86154c2f18b3a965b40345964ff98aee15fc27085c318fe314464a8c8d1967178c2688b30965f170c2e08b3b166614dc5974c9998fe3fb464a4aa3954632f2429c5c318fa31b42f1885300ed2ee65dc8c711fce32646598fed8b86171414085e314c53f9e65d83a5195d3f662858caa9227041448945e1850217845314bed8b822fb236dc6610cdb1b6c3364f9b809a07dc03b4365809e0d927c6c1b50b8615fc2bb85c1196632ec27085e3166e2cc42988b3a99ab31340e28baa91032ed40e28c6c83f70b840a141b58b8a06d444080810106021462381fb1875332e2e281fb83f63352623c5c3193a0cec6114c438b861704535c04f06d1299e2e2900714d522060da85c301020214533888097730e8c6574a67836a020403c8085188601240418c3b18520a042e18bb908d629bc53385fb08f630b2537c04114dd2ee60da83a71771310e2e18bbd06762e92533c5c30afe15dc2e085c50c621384533833b185630d460e850b14c9299e65e8ccd0a16299a61dc5c318420cec6454c298b862f9c19d8c1f038a2e925f3cbbd038a31d25e3cc7d038a2f125dcc08500f2020c0da83a3143632f46458bbd038a287463a4a678afe15dc2e085c514ce3172551c04f0b8617041b4801514df07e403b4a69859e291a31dc5c10c75286e1d183ab19992206614833b195d1b3623c846a8c77081c2a246318b8222020daca1b178e06d216cc53714dd06d65518a1b19a215fc2bb85c10b8a32fc040808300f230bc6468bbf05b2327c0e28c770a160a040da8cb3032a135c66784c914d106d62e085c514e6020c6468079177e071463b8cd118be05240da863b0d9a18c4302853514dd299e2708a6589a229a20e2c1f70389286e5518be714ca2ee45338079010a3f6450d4a678502299c0fc8c4694cf0104027808300f2021403b8a670742178c6458c3b010a013c0208077074232bc0418c8b099206546654c3b8afe15dc2e28f9a977329945f38aa318762ee40418079010a286c0fd8c42977301d42bb857f09c217141408079010a2ee453385e314da134480e4c3b97ce) (ReplayFast.packedGroup 6 0x17140fc8b93190e30ac6398617059e0a040148a4b148e1b341b488cb198907e614181c50b960b8c0cb87c1032a2e1c47883690c610716141819508b60a0c0ca8343038a0a0c0c987c1032a2e7c50e8b82838b0a0c0fc85c118de0a0c0ca81c508b7064c5c441c5850606540e2834383262e4a0e2c2830686064c0e2434385061f0430c8193032a2e0c14088768507170c2ed8283180e116c4b982830bb630246098343182e178c29c8c17180e06545bb856f0afe171c0d0845d02ea300460a84bf1816153c2548b548a73305c2f18c0f180e06545bb80ab0b92171c60890070aa60d2c3198aea868714e4603819516ee01f45d18029068514e68078c0688bb06540d48b7688b70a0c2ed8987180d0a0e2ed8283193631fc22e813108b6022c623445b88b6170c4ad8c9f085206545c4856f0afe171c0d0853902ea325c2618a9b188231fc0ca8b890b96170c2e38c6d03da07344b684a90c1505d601781748a7331fc0458c9c88bb0a0c2ed861488b706545c48c9f085206a45528c7f0afe15dc26c8ca30a9e2cba141c5db0bc222cc22d82831fed0b6630082b514110a0e2e1833b0afe15dc22e869d1fc606a426c8539203606a413782d905062d8216cc5c10b8a1a8415c82d914cd1a86515853720491a7609881950afe15dc5c38c51187606a426c8c91099615342ef8b608c4f06542e085c517062e5c140850b126511762e1833b192a022c666445b8bc2176c0ca845b1726331465f85e3035233146438c590afe15dc489445b8f4222cc2f085db032a116c47f845d173206a462f857f0aee1364667854f09963f9453382b516c111762bf85770852178c4408195042a04fc0a18101023a11c45b8845d01221a84075865d0c4d18960ca8b831f123fb45cc445b832a160c2bb8b9f18ce334401e842912f606841288269189604fc0a28143020205ec23886350d3e189434e80eb08b602345f947a18bc2176c0ca857f0aee1e845c98c59190e331465f85e30352244e26c8cc30a9e132c5b047a18bb617840ca857f0aee244c3d08b8118be22060d484d912751e8648988ff0afe15dc44081a904de136449d8ccf0a9e132c3d08a669277170c2e084290bc62cbc59b85311661244e47f8195173e01f45e280291fb523fe64a8c8d0852178c0ca8b87192a31442e1857f0aee06a47fe900891f707344a048b38bb622cc2fe48cb8a662922459c5db0bc206542e188cb11fe23ec0438b7b005222cc1d1808b185923ee04388fa91ff172c2ed82e30bc223fc04385c3186a30bc21485e30352403461948ff832a170c5cf8b7b1f122e6416785e31525232e2e582e3032a170c5c38c21192a232c64688ff005222cc61083a30112322a47fc07b1765232e2e184290bc62a4c09b88ca8c6306542e085c5173e2e0c5bd850b050229a22f0c5db0b82178402682030b8a07240098077074a18c447f81a91fc523fe0ca81a9170d18c62bf85770b8218c22fec5fd190d17862ed85e111fe06545c98029190e022c4898cbc86870e9401e8343008d244e0ca8f97172523fe64388f980fa2eea459c46b116611ba1a1c57f0aee17041a148b3807a244a366c5c30b8a29045258195172600f465f845908aa28fc4898a428c2f31cc64385cb0b8e171460245e18bb6170c45986cd067623e447f893b0c2e170c19d81950bc22e6249dc2810bb6172c2e381f1127601f44f0493b832a170c2e28f8913ea2db247fc2810b860cec0ca85cb0b8e17145c38c8d085206840f68c3f1282074430b8bb291f30e940ca857f0aee17045c18c6b007a3fbc014804706870d0c49e46cd91660e942e186cd11f123ee03e8ba491f3172c2ed82e311e223e447d8281127623fc2148087185d23fe01485cb05c615bc2e1857f0b8e171452082cf02ea06840d484c3184a306447f8c32927700a42b785c30afe171c2e28c8d085205d40d081a91902130c61f8c9111ff12a452e48fb98ae31aa47cc5cb0b92171c2e281f1025623e414088fb11fe10a4617893b177d23fe2e185c51482250416781cf174923ee2e185c518422ecc6468105085223ea47cc5c318d62ebc60f8c77020a0b3c21488fe91e306542e185c517062e1c5bd8f890502405a459c5db11e2170c47c88b312b70eac4b3493d89ba14fa459c93d005201242e585c90b8e06840f688b300cd24f62e585c90b86171c2e281f10736256c14089e1127a322c66381cf085225024f0c5cb0b8e07c42e185c517662efc21489e1128124f62e185c506de24f452781cf085232324adc5cb0b8e07c42e18c6b175e31dc63a842906de256c4f0c1a1041d23e62ed88f89227103c02348f991f2322c0438c2c91f3022c0448c2091e306545cb808b170d07160ca85cb0b922e7c7c48b9916f63fb45c181c50256244c5b648b39f220e5243bc5c9090e06542e185c51f122e645cb8b7b08e6296a300c5c30b8217144f489e5069627822edc6010bb5214e2f78b3a8c03171430085c1009a07dc0e48013038a21dc42983a300ed21de43b81a5110315dc2bf84e1032a170c5c08b9f17223e246598b9890ef186430081c510a706940ca8b9700fe2db23dbc8f1056e23e2319c39b0f6e0e52300c6010c66288232dc21d00ed18ce3008633034a06542bf85770b8217145c08b8917262e7c140850b09c229945c8420b8416196a3dbc0291f21178621481950b86)) (q (ReplayFast.packedGroup 6 0x374a598c03701752cbe208814281d3024c07441b1809a080403b4147828e07440d84b2d8b66162a595c4c906352c8604e80d0954b102c207830c95470af4117829295370eac7c54a99891612b2546c3c707c929be1ea8436817f025c07b40b9817e002405c4a6984020b2218ac46306c5077610181dc86170c2c006831494cf193411d4a6586b2256a531c22d1f51298610c86a9095615941f14a5f879e0fd252ec30307e9296e2da8408949f0a942ec4a4b8606130a524cfcd01f5291e249851694871114520c0f5086d28fe24b802294431a5430f83e4943b02c41fa4a1b892e12540114a15879e10d2504c2a10bb127e6059824e93eb06ec28c49f183760a4a4f4c6330d2d0a2e113828a93cb052c0e149e1891a144a218c3c908612646100829105950e562ea85d70729261e221843a93070d9453582e91f1d25f61fc90031f4603224bdc4990a2d25ce225812e92db0274066496988ce0f5421a4967893215124adc3d5087e118421a46c98a421b224a0c075077d085610a817c927b04743d0420b8942082a49dc2e11ff507960f282209267113c2ec42df85be1762498c1210bb124be05d844f0255246633a86950855244e0da81d491ff005c06648fb8bea221a47cc2d5044123c616d85d89197148c28e48b3892612f2440c1e304411d8e16382c905461d8a43bc03f00ed1f0624584ae8f430b8409f4763845e3ea2370c5470a8a1b7624c851c8da70b9418c46cd812a0342365c2091f291b26249851c8d8f126426e46c58622149c7c946c18b1a176235ec01d02ed1ae623c83c28d6f08242a346b5880e034a359c44d0bb11ab62c9858d04f91aae303864283df01d416541eb83de17540f546a584120b22350c2ff0a4e3e0425e469f89720c4234ec6410ad51a6e1c680668d3300c403142838a4a07c20f4c1e905051a4e1c985d88d1f193c3214685812a265a092c03102491a064be831a8cf717147d54677832a3e2233ac6d30d011876369861c8cd71b4c355465f8dba19da326c65f0c99197635286988c831a94347463f8d4a1a12315c6a50c5518ee36286bc8c6b1b1435946338d8a19ea318c6c50cd5189e36286ac8c0f1b8430346258dc21ae230cc65d0d6d185e34f86b48c2b1b0434d456b8d9615aa303c6c70ad5000e30380028c1f01347dd460b809a3eca301c04d1f69091e01b824683bb01340ee4361809e0d82035c04900d5019e0248066897f163c25f424f8b26093a1b1c04f06c50d9e02783668a33170428c418b8082062a0e0c04d0381070e02681c28c0301347be41c7809a071a14ac5c5052910de2e184368a3b170428e44398b8610e221dc5c3087510d62e1843481a700fc069406580920192031c04900c501a6024806881a300fc06840cf807e033a25ec58f097913162c784c48983163c26044c38b1e130a1fac59107e9146e2e0851a8a3f170428f45178b82145a14dc5c505350a5e2e282968527171414940f9809603e207bc04b01ed10f62e1843c80b70d2402d41f9809a07e22fec02f1f2117860208f6e8bb706545cf456f832a2e6229cc195172d11760ca8b9288b706545c84369832a2e321a6c195170d0d0e0ca8b82867706545bd42d9832a2dd2168c19516e10aee0ca8b9c824b0474092428383ce1762107c49505d9082e24f80228393025406641c58a4617620dac6c50c7d066e2ec852704ea05da092c04900ca018c09f81250a560a9c0f641278a4e1762092c04900ca018c0a0852b03ce3dea088c1270bae0492066c03f019903fe235846d07aa10ea063c20b0575023632e867480b7332c023c1b50336011c643805b1eee23e202dc19b036a17f4023c0e501563fa402585cb0ade170c2c185770b8e17140e2803d032e06a40d08269011a3ddc36480ff03ea04040888009133e093c02380c700b6083c0e482d10afe15bc2e384bf011601f45d58bbd17862ea41298175126212a45db41c98286106c13e405b8b8e172c0fa85830aee09a42e18c5117ae2ecc61f8c6b12d200940e8814502f624bc31a834b0d3e183c02d40c797e201f45d0408d8c2a172c1718fe90b0615dc13480e5015625ec1a681c90096170c2e280ff011a025c0638c1d18322f2c1298145004a05ec10ac0030c0618d2063c5c30b8a012c07f80971fd2021c6288bd7187e25a40a28641018d07267f48beb010e2fc20e2c1c51eee065410a8b86838b065448c8b86818f023c06a80c6836b06440cd8fe9032a160c2bb8269038a06d402585c30b8a03fc00e81f91eee03940558fe905c206940e441f98b82171434941c992f606542e485c717022e4c5ba8b8304a60d2c28581c9173e18641cd41c5833606940e241c985b227c20e2c0e50156012c0ca85c10b8a2e4c0e28b9f0a162e0c0fb89910391071630c876283370654141819b032e2dda0cdc283032a066c0cb8b8883370a0c0cb81f9050207140cd82830f820cec1a1818d032a2e1c2e585c30b8e17145be81ed11f50d0e0ca83691f110cee0ca8b871726170c5cf86250676189a0fcc2830f8206540cb8b82838b0644141419b85061f040e281f9193631b41a18aa50a162a943e08c6d18fe06545c485cb0b8e17040cd818f194631040f6854f039a260a1a1c5c1040e401461185cb05c617242e18c9d0c760eac2438c9f085211cc59585ed151907e62e581c505c60a0c3e081950b82) (ReplayFast.packedGroup 6 0x20c441a845510911d5e027804b088a10e23a8c7511bd60db46f3475186de0dc475b47478bce17bc445472f809e013436480490036001c29187948e4f15ac390c63f07c51bb6228839a833723fc13d872103361cbc3bd874904ea1c9c3a3844f0dd91d1e3a386e90452005c003804d00961d4405d80a7047a190c325864f0c7e1ddc3c983e48e4f09d43a386e904521c9c3a8879917891c9e3c086ed8e6a1d5c13a87470dd2012c39386ed0146039c71280c50eaa17c420587588f33013c02583c5079210ec3ab4795873a0e6c1dd83108f270f243aa85f117551e063788ba48ef7087c1538049009a07c40f5852b0a4a14a40ac85ef10ca21ec40c848d04ea1e045a086490c4e12b425785f109ea0bdc42d87ff082a209a3b6c4ad0ed7189c324472f84f62e4c390472b82d207aa38cc225014608f2384c22504791bb600b800704ea02d20cdc27b0e4223fc0cd86ed0f151bc615480490096212a376c59d009e005c003804d04ea1bd43b682250dda02d439780a3047a190c32586890c7e17c43dd86f10f661cd43dc840b0f6a03141e583fd1c5238cc2148bf68de3013c1f28a8d07921ed44ad87b88ddb0aa4497813d1721066e13d872110ae23fc13a86ed055224bc09e8b9f04ea0aa449782e105ae04f43788049009a066c38c87090e56074c6f182531c191cae75682531e2d1c260cb87088e3301240268f2b03a63842384c7091c1e020c671470983a601e46b8419b84ea0aa449782e105ae04f4378804d03362f2c78281970106354a0cdc5f1009e01340e58007003205dc364858f031a0aa4497813d05ae012400b804b0e12066c096880d01761cd43cc470988a211143cc880c8de3072c0278049000e013400c81af0e120a045f786f117cd1c260d781cb009e001c026801917d62f0c378cba902ed1bb613a81cb04f61c8442b88ff009e012400b8007009a006402580b50dda0b8416b82dd02822e8c38c81af0de21c245fb8beb0e062f0c2c88447031a05dc0cd8bf30d92016440a4709802e001c05a804901ce0a043848dd1039e39aa378c1af0396013c0248007009a00643b586f10f46028c3648bf702ee1e6c140815b17cd1c660a082dd05ae0b8400b8007016a072c024804d0032012c38c876b0de2028c5e98e3d1b9a3994073805903a61e543c98e59087e066a38cc017000e02d4024804d00961c640738bf10e1237340e9872a8e131c0c39a870901461dea395c72b1cce3964129818d1cbd1c666fa8e931dba3b7c12981d31db6063476b46ed84f61c845d18017000e09d405a81cb11fe013c024804d0032012c5d981af17fa2fdc5fc8ddd1bde035438c86ed0d9205dc388815b1be12ff613a8017000e02d45d9806d00920a041658b8897f3073c0e881091d9e06747654bf78092012c6e281cf03a238fc0ce8e3a97e737746f982531bf12fc6024804d1c1e041c7324bef83a2073470a4bed85620b8a5d4c6c917512fae024804b03a207346fb4be79c12073c7854be5891a12b25d9c04d17662f9408281071c912f965d98049009a37340818dfe90af01b402782cb008d212e225813d02551e66027804d0f32212c5eb885697b30d2c2864bcb9e0e3aa41298f02977312340d7850e97430d2c215477784522f2a39ac04f009611045de472b97422ee416b8e2c8e071cac39a86ed01521c0a39ac0a501461dda395c6e50e56029c39a4bcb8b5203145d08258977338946e181051c4d2e8671482811c4923ee2d48fc88e431f1c5dc8bcb0e82039c4278721087e23ea390c7c717722f2c3a080e7109e1ea4027804b174210e421d884508a60f141e7882b0e4216a406280a507fa3f0c1f24bcb8092012c1548bd9179604aa5ecc44b11f52f5e0d7834b1e5e3abc1298f18979704f447d4bc78696144a5e2c0a712f12efe11e8bbb8c9a1a1a497c049002e001c025892e9773012400b800700962ee43a082a904ea1e145df8bbb0ece2f14170892f925e04425e2c04f009201340258bc302b621a4364887f035e37d40e98edc97870124026804b1be23b5c0e78ed8977f09d43c287a902b218e415c888e977b0f3c21d4bbb85520124026804b03d607cc17085d302552ee65dc8bbb0202012400b8007009a012c13a8721016a1e140518dc51c76074471e4bbb8202012400b8007009a012c0ce82750e4202d43c280a31b8a38fc0e78e3c97731d9c024804d17721c843b382a70202012400b8007009a012c0ce816703e202d43c2852b0146207402a8dc49773087c0f54bb788a610b247dc8fb10bd2ed631384aa97670124026804b1bea3b340848e3c975f0ae43f24bab809e1d5c4ad8758975317c442b4ba58be21d625c6c04900962e345c4cb891c9a041c7004ba38bce1d125c6cb8d1da1293e2c98a4e9743013c02583d508752e7e2f88798973b1674114823d17331a3c12c4b978212040c6fe4b938bde1f0a5c8c5f10f752e3672081091bf12e2608181051ba12e1e01a806682a7054c0aa858a9707162c0aa8fa89703019c157806496fb11ec2364b7b80fa021c66e4b7782960702597cb2f154d2dc62f38b7096eb13d42788ac096e317bc5b04ab989d613bc2738ab8955717bc2f38ace954f290455585e90bda2a9a555cb6b0bee2aaa520c5ef0bce17cc554480f87aa29023fbc48d095d1f9e3fb87e705ea203a3fbc2f705e21fda5b6c36f06da)))) (q (q (ReplayFast.packedGroup 6 0xc84193832d181a23a47ae47238bce1c8a606c4df064204ec51444df83020c840398c0d09be0cb4607c3c31d15137e0c0832100e6303a26dc4df0af2136a607c3c31cfd30360c08321181323a46044c0b8a563e9a604c1a717f3020c737469f802a001434f4beb864223a25e2c12300c52e7e5cf8ed3020e380a5cfc109020637ea546c5690ac60fea52ec4b70bb1241e2268a5c900b17c438f43b18a5601841cf4181876204ec0c046db8db60d3a3fdc2a3058d1f3e00880f9109a3f4a169c07105a60b223e6c24b055209f23c6c62d19f2335c0828cf68c5b18b466e81071a5118b6084810319b516b60ad84b0830317c4442413b8b7e09ec0c08b9f0276104c2068907028600440028bf917e2300c06a8bfd04a300f468583291a0904ee09d8b9f04a2031413d83e70bf217ac3f143e784e61e5a128c27b151904ee09d8c0904f62e7c0a18181075a00f42d6825117d6036c20c83470f9a0bbc5e285a9078e1dec1f3425180e600fc12845ad84f62e7c0a18073007e1e34128c46d1d4504ee4028c0904f62e7c0a18181075a010401e8c0b04a203143f787cf10662f1420c83470276353c69e8d4705de16b4266825304aa1fec3168d42981709ec0a18073007a302c2368d4c981709ec3c68b9e981309ec5cf814303022fe45f88bc5180603143c6c2730f19300e01f803d1a4e0ca468f4bf9807e0cd41958ec101b23bea5f8c03d1a9e0ca46a34b9f84f62e7a5ebc2a317e12f0e24584aa97272e4c19583311cf12e4e01e8d050646340a4b3c5f511112016039803f007a11b469247fb8f3a209441d83c7018a2e4a3bfc5290bb11aae355823a8e531e0454c462d8d4a137a2d6c0730b5a11b209dc03d0276050c6a642cd89ba259c26f418195462fe460187fb180e01cc23585c308da103420283f7007e16fc5e58bc3077a060416680db01ae3a74752832d0fd6029c13c8770859b2a8c5fc8073180611b41fb8405081a11ac2e187fb0b7e301c5e58bc3077a060413d82cd1ca2395c19688050bda1f2a166c03f17ae2faa0c0cbcb180e010401e8015000a060467c8d0b19f6341426680c717d60c94681831114ce1f5409d8854818f00fc01e8cf5008233ec038801100260b34153829d05520b4c0e080f71a0233f467b8253018d06060c082a505521ca20c0cc070baa16340388041007e00f4009877f1a7a353c6a38d11099a023c13c8729055e0a8c0e082c71a7e350c0a48253030218b4064477f808200fc01e8015000a1f345f580d5014e029468a8d1f1a4e13341928d1d0622299c39dc77f17561cea5e1c5bf007e00f413d8bc31a962fce69180d51a0d2f2e0088005049602ea5e1c03f002200145e18ea101ae2ff472947fb80e611ac2e1846d081a10142c68c010b7e23a413d87fb08862fcc2ec47fb80820054002830d18122f0c77e8ef71dde3b845e584cd0fd61fec53387e6978700fc06c8bc317d5302601e8d4b1b7636b46d1832517d52fce038852b0442010401e827917e606aa602c52106c5300e6008aa317f2300c2df840d007a30144748db8980b302413d8c049813036477f8ef9065a1fbc06282730f21301e0a182a90281300e5fc8aa3007a01cc2df8c0118060f0c6dc4c0384f600440028c0517fa300a602c03f1d8e3afc751832d17d5300e06b80d91ca92ffe01f803d1a4a2ffc6a64c0184f6050a5ffc0d51a112fe6039841308da00f401f8bf91a4a09ec0a180811d452fe6039841308da2a8c20c803d002200145ff8c0104e209dc5fc80bb018a342440f80a70ef13006039846d007a004400281431a9a03545fe8d0897ff004400280d701b209ec0a18e5517fb09e405d4bf98f2e17ac3d54bf7908e17ac4194bf3800a004c293852b02ed2fc622280f502511e363cb813b0f192fae3fa86fb02761f2a5cfcb9f0e152f5e06c80db1c6e0cb47184bd381b2036c71a4bcb9dde0ccc77e4bc5906604ec3e74bc39d7a0cb47624bbb94ce0c425d9c71314ce1c3a5d5c2ad1efd1bce14e82e28ca71bac5a086f28c83190432947338e521cca5d4c4450bb12e9605388bf17472eec07d47cd8e02208409d87cc973f17e437b4b9387fa3f0c1f14b918e261bec18b870495471c6c2fa870a951b20cc2fc87ce94cf01044d9c49109b9241e3fa85f90f9523a603983c2917f029c54648a9828a05f244bc0291f4921f629d849909ad21ee1c2885b85d20d8242bc091020e03aa426c2a31efd212e21480ee906b024c06443d787ae0bac2c540bf822e02fa418c63b0a19209e31d8696903718943214775853a2a8a253c6430c9a181c36b84a70b751c5e38b8775112e029c4834775814602a445f4717915223a405289b28ddf010401f87070de61bbc38b86ff17ae1b9a399c6e30e0202a437547298eea1ca405387328eeb029405187748f8b00fc067801700ed1d960388013038601043b287a710fa206c4268bd70f8920562e2829d0bb1203617a83eb0d061a1c313864d095e159c11f47bb85ea1ee624684aa8ac315842b189788f67112c24347a38062019a0eec4930d92077428b4799855e14ac03081f08f2b00d403546dd809e013436e4793891a12b43c0ca670d6105c6024804d0a5205c40f941678092013410f816703d51dee33e868907f91b1602780490036001c36283968eef02841f24759809e013428d806f00da013c02686e088ab) (q (ReplayFast.packedGroup 6 0x3bc18683ed081216d42d885950afa01cc1f9840b077a0c3c25b84b5097216fc27183f10f3a01c40088013049e301c16982a505560a7c15681c101ee29bc2a383610a321bbc3b285bb0da2195c3af84b306562f4c72944b3808200f467d84d11a1903be0618453064200fc00a8011000a1ef41f984b3062202ec12687d5097e16fc20f80ef0b0215dc20440ef864203bc3de47d58afe03ba3dec79d0f7a1f54403882d065a3a2c1c680791bb120b601e882c900f1ef43ea803d100e20b6683838d090a335c03d8cf8900f1ef40d38079100e0e345fc48078106373a3eac7bd0f3a0c843ea832d181201cc60747d5807a23a468347bd8f3a00f419583291a1600f404588468f572164205883e8f3b1eac3ce8e7f007a0214682479d807a116c19088068ebf1d7c3ea87bd10d61e740d78f70904700fc2c2857908111eae01e845b06422fac3d5880787e630823d5c4850f5639423f3c0111fa61f7e15180f88f5700f40408d048f4f1a1c32682428f0f01cc0388015188624fc023474387f220fc27b88428e1f004400282ab055e02d2375c15b04861dac258438b80e60e2c1df411f80220014125811f016914e6224830c88ef0a8407b447586e20d3a1fdc005178909561618d9283f707446b84195802a00142c8858f0621030e23a81fb064200f400a8005032a030c23c84850ade36bc6a683fb1b7e0c9412a43fb807a021c0d38d8a81df0fcc29c40c3832a07ec190803d002a001406180ef0ade36e4191825598323692077c1fb08ea065406180ef064211ec23b825506460fea29cc4b318210fee01e83fb096602246a244b387e630ca1fdc03d07f612cc15d43fb896600f45cd83fb1b4d12ce04581a70965016e039803d002a310c02d845c896700f41a68d83170a0fee1f98bcb0bb10b3e67781a700fa362212ac0c3032a00f40fd847501de36ec23d8c0d1a9505ee3f3880705e6208a077c321007a00540028329064a368c29c8c18818706540fd8321007a0054002845b1b5a030c1978c191b3d030e01e81951b5e07ec00a8011018605ec07783ef08060f7a0bdc0c3032a00f46d78073202503be0ca803d1b6216fc23a8daf08ee07ec5c7845b0642004400280ef1086102c2028bcb017620a42ec82451866162c6cf84b305ea219a077c0c3032a00f423a8daf03f601046b3803f1a3e01cc07782550b761b4410c85e708de102c4168fcb10a103be01e807300e2004400280ef1b2611bc20580bb04da09d416440ef856201cc020803f00220014237840b080a02ec12282690bce1eaa061c195007a36c42df84751b5e118426f803d032a00fc68f80411ace11d46d7847b1a8e36c42df8c13084a01c406180c507f61e9c13787df02661cfc0d381a31b0a356416781451b2605ec163862f04fe03d431080ef1a650fee01e8195007e347c0fd84751b5e11ec6a38db10b7e118460980c50642107c2cd85bb0da21b3c3228689151a179c11e87ab0f0e02cc135874302661f8a0cac47503f60c8401f8c2906620ccc193870f0b22102c20b844707de06547b28ebd08f6305477b4195832a00fc23c84851d7e3be406c871f0e0a166c2dd86d10d9e19143448a8d07f60f2c3838435185e1764125823d0dd530be039837f077d1c3e1938331032a0c84039803f185e11e4242847f1d7e3be465880d917961c042ec82f5077e149c3874c2f9eca11ec0408ef6985307ec23a8c2908f211ec0408c2e8def17cc37b4c3580e2001400985270a52148437f871b00ce1b9c0e183af1c363cc40e88f0e9867005400283110a4e0c32617c195064200540028c19185b3bb41958eee985306541908015000a0204614832b183230ae7ad84851de130a600a80051ea630661f98c18984300540028c1986220c342938c1090bb036460c447588ea04ec35cc85d0bde21620fdc47503f61ae473f8c211852202e40583af10b130a661081fb007a341435c8e7f066a3a0c2df8b9317ba00fc71882d108ea0c84211870b07e2036472881a7180e39b403e85d907263752610c1fb007a341435c8e7f066a00f4682803f1c623a0423d8e5101b23a0c3cbc5bf18251ae60fd8e81064201cc35c41fb864201cc0fd832b065a1e5c74586b91d191e5e0fd847506423084474832b008200fc71a8e610e160364729814305ae09bc73982530f2d30860fd832b007e308423c85bf08f6394c5e98c12984b00540028c2389fe0c42610ce89090a020472a4c1f80e60efa0fdc03d1a1200f460f803d17d6341c01e8089011633e40fd8cfe983f11ec67c84790112341a423c1a719fd137e42185e7108d11d61908073007a11c40c084df08ea0f0c6834a2990c221ca23ac47109be060423a803d08e20c84351c8e91b5918761928da288eb137c0c0813b145211d4351861d01c62012514c4df064201cc1e18a28983b124425f486189de13d44304c118022001405d80b70b262eaa514c03d03020c8409d8a291b460c946dd8c0d810e069c6c444df83020c8426f8c0d18220c9c040813b1452307260cceef028605041708c18983b01cc1e18eef034e050460cc11d1e7a01f470d4c1180e630441e18ef7034e050408e8f3f00fa3872608c13b00e600fc1e18c111d79305e2f5888c982b0364609c7230e3d303626f8181064230346098333027628a44748f5098270c844748f66982303644024c0d8302) (ReplayFast.packedGroup 6 0xb842428d85011636b2077c015000a111c29c40b7807a03bc6d680b7008a00fc68f8b8f08b60c840398015000a04e406a8d47090204842ec86770a5614a4292830f06c6367c6d5836d0766205a33bc071007a022c6c282e10441048601e8120854b00f46d68481171e116c19085bf082e1d9461981210bb104e601e80ef1b5a02dc1fb82a51826105c09c812185ba04fc09086ee854b00f40778dad0112351a09cc03d171e116c190841f054a16fc224876518661762077c0b7007a00fc68f8045090a351c06a80ef007a36c409c871f0b7a1c6c27684f317650a963808321007a005400286ff061a0bc46cf4139807a0a946d840ef807a02dc2428d47008a00f401f8d1f01aa1e5a063c58507e902de05b80448187068c26140b787ee00f401f8d1f0642108409d88e91b5a02dc6008d46816f0354239870a808b01cc05b83210786031c0228765016e030c01e85bf01de1e7409c8dad08e61ae209cc0c7008a19dc3b285bf0642030c229803f016e108421183ef081216c43d580ef0f3a010401e8139064611cc6b28da909a2215209cc041007a35ac6de84d110aa04e438947ab80e601c42a3479d807a1de66a28d4b0646351a3b2c03d0ebe367c6d6832f1b611d7e30e8da7064636ea077c045007a031c33b80b70286050408e82e101de04942cac07d059f33bc1918ce8824b360c1918d8881df00f46c2807d19d502de02280c7018600f405b85950ebe0b3c22d8d471a0a12140778dad024a1bbe03f8cea859f1d7c2ca803d0b6a0b3c6818d45090a03bc6d1812500fe33a2167c03d064a0b3c2428d4f0dde069c6a046ef807a0b3c2428cf90b6a1d7c2ca83210eb617643778b7a8eb700f41fd8b7a859f0c9419185b50ebe165401e86771a9636ec07782cf024b24f44b881df024902de02280c701860c8401e85950ebe02dc682803d0eb601ec675475b807a116c09884530dde121c122c3fb0bb102de06380450ebe030c098847108a60c843ad8487016e105c20583fb048a092c1fc8843096b13dc3d5424586420114063875f01861d6c2298131090e09141fdc073071e0efa122c245008a00f403d8cf2848b02dc20580c308a604c406380450ebe1d6c243832100e601c401e80130346069c1df852b0a460e3c0e1824b00f60fe46728ce319be07343a940b78186114c09880c7008a1d7c3ad8487007a02dc3b2838f00f6335a05bc4b5018e030c22983210022001405d824d016e138c2668279083e208c2608a29023f01042d884dc816f01140618321007e00f405b83f707f2107c2df8d26816f0c8406380450186047c1fd841f0022001405d8245016e114c098875f0eb6121c03880130eca14ac291838f06fe070c095895b1fa60a4c47c8131007a2dec03d8ce48ecb0c8460f475f8022001423f8447089602dc33b475b818616d40638045023e16542ec474f807e00f468e870f8646348a30ec3290c3905ee190817a8cef00f45c98d068b6b114c039803f007a005400885810aee170c16c8c431faa10241fc8677105d165601e8011000a164c2c880bb16dd0fee01e8011000a16342df8411082e342c6d382bb103e02dc17a82f1089620dc0938808849700fc01e81fb80f6336208fc03f007a0fec0fd8cf51a4e092c08f8123034e336403e8d1887f700f41928d030496047c091807b19d107ee1fc8071007a004c0fd824907f6068c6858cf3023e2f2c0ce870f0546102c6c681c10ea6073c6be43fb807a079c1fd81a31a1507ee1fc84530b2a07ec0d385b50ddf092c091811e8b6b00f40438cfe8b2b175401e8d0b1b4e357c262824b17961c3c20585950ef2056c41b41fb810e069c2ea8071007a004c67f8d831aaa3394125811f0e1e0a8c2ca81c103f516563a988230816130c3a782f50eb512d602280c7008200f46b38d6506460c946b58d6d090a34f401e8041034e021c6b1411f8022001405a40ef823e1762022c0ef06660cc40228321096a3d9c16880811df512d602281a7096a020c0408ee6896b03bc198804506420b44259c0831e7d0b4624288e881df011406380ef010a3d42077c32111d2031c0228e79007e3acc0088005090a3bb406c80ef054a1c7c20b8bfc854b13dc38d40ef818e011401f8eb3090a3bb406c87971ea9011602280ee84a30fe416840ef81860c84063832706560cb412883f900e60b441e18e7b018e0c9c195832d00e60c84061825107f20b441e18f5d08a61c1441182a501dd0b46382841118250a9641180410b621e5c26e4251807e1e5c75c40ef8b7e0cac193803f1d6e0c8428381a30986217461a40c781860c84039803f002a00143ce80ef061a0fcc15280c706560cb471b8e8b07f20ef455284850e0a036472b40c7807a0c8400a8005061a0fcc16883f1061e06540398041007e33d467d82511a160fe468384cd07160ef45528417107617645338491018e16cc25f816d04f90a962df8321002a0014077830d07e6030c3ce8073007e0a94259832b077e38d41fc84de89670c841528005002a03bc01e830d07e61e74061803f19ea0fe4404832100e600f41df883f075e341a152c00506420054077830f096e16fc01e830d07e60b441f883ed0f3a0654061845300e601c401f840b08120ef42d885b5054a09f44788547096a341c67f8d0d0966154c43744b586562fe2152c0c308a600fc1908015000a))) (q (q (ReplayFast.packedGroup 6 0x16c16880ef0b7e000c05b803d002a001408a847b1b720fe426f840b184504560ca82d1007a16fc00a80050846301c1f885d9034e12dc6c4807d061e0e4c67740ef8cee016c2df8321032a045408f80ef0846301c1f885d9096e141a077c00305de016c271804501ae0cdc31886d500820c84168803d1ad616fc05b847b1b720fe4077840b1076210c26985ba81df0c84077800305de016c271804501ae0cdc31886d500820654168803d1ad616fc05b8015000a0c3461985b50bb2134c16e85bb027e20a415680a70f05047e1908677032a045402d85bf016e1c7c5c883f703ca03bc25a8c3306d9045602d85bf09c6000c17780b7008a0c8400a8005011a1c7c5c8871307ee16642dd86d10daa0864318833703ca12d455286a30e020df44ad870701930f241f1408d8cee0c8401e80d71a960e340d38b7b1a81016e0018321016e01140508073008200f40f1838301ae12cc08f847100b6023469e8d4b099a21cc4308303077a102c23c883b07f22ffa046c321008200f41688d6b099a21cc27b886e80b7035c190811f08e212cc047803d098e016c1c5808d1a9636d417380c9081611ec3a18db88193010401e8d6b0842050c1fb82d7063e365c33282531f42032202dc0d70642047c23883f10cee0654020803d002a004400285d900b60c3c2488a67097e16cc12482d304fa0b74154829d1a7a350c03280f704a618b4396405b8642065406b811f07e219dc2ec8471011e02840398041007a194c26e849900b6102c60386f680b70c840ca80d7023e0fc433b85d908e20fb401e8421022a352c1c6847919ba016c03e8d40822b01cc00a82d108f60b7409f8473022a3e4c21b8a6a8ca7131c33b81950b6216cc21082d30ca60b7409f8bab04f9194e020803d1a7a352c6a1837d08f2094c6a4897d17fd047e33b8195002a0014188830d1866194c2488a67023e16f420f4677807a1e1c19d4653808200f425985b5099a35ac1688d3c8b6b209405380a50e7511c62de8321082e103409d83f908e220dc25984f3107d12ce01e8dbb05a2353a238c073008200f41818a67077a20ec6dd84cd1ad50e0e05b8c130706105c20683b3896604ea1c1cc130b7a0c8405b8015000a0c445338b9108222a8a0f2c8050e15078e0f1804501aa20140f18471008a03540988321032a0bbc05b803f002a00142de813b08a616d41fc8705081a208c2048311061a30cc38084bf078a0f541f187cf0d0e19340f285d9048a020433b41e582b2011412487330546194a0f1c04501aa02dc1908015000a1c2c0f185bd0822105c5dd8b9083c70114012c0d51825000e04480b706520cac190803d00fe000c0128bf1034e022c6a04025832a00f400a80050f0e050c0a08c07004a0c3418783f10bb212dc294806719e500961708787032a00f422885d907260092001c07f016e0ca41958321032a011401e80ef00061e1c1c181e319e607941c983b283c7065401e81e30726069c01241e38f0e00f40f14383864203bc05b83290656065401e8015000a0c3c34f838319e51a7e3c3800503ca019c09e852908e50e0e1908015000a0c3c3c380b70656065401e84b703c717640d382dd08e600960458ce480070c84077832b032a00f400a800506762fc466e8003061e019c03284b71f09000e195803d17e2000c01281e2800700f41958cdd070a352417380411a7a0c845f885bf075a023c10a8fb1083e0fdc0014215807a010469e8507098e068c10a8d3a811b01cc00a800507063014187400386420054002830d06d6023c0398071007a35245f882e70d3e34ec0128145000619a40468b49063e0d446a884c70a12152210ac14504291bde1e18d4a88ef069c23b447f88fe17620f1c1a31a75016e02d8071007a004447885d904420abc0f182a101ee18b439f87370e7a0fe427b8dbe8ddf00f46a28325034e353a373c47f07850e360ca838c8d470cac1968efd034e020c7744677814200f431681110dc512d62058704871b0e2c0398005071a0ef45c080ef0bb1091600a800507220912259c3f90e090796002813f0282018c032848107263e9a090c393061d02de05b8085008a02dc090832105a20794259436d8bb20b7437b41e5896a07940d3836c896b0b8419081a705a212d429cc53906620ccc7b345399ea20cd47aa44b580e2005400282210a5614a41874477833a12fa0f2c1a705c2050c24081e505c200f422d8071007e004c0a1813f090a176415182af0382067425a83351d7a3c4470e84771e6512d601f8ec11e263cd470f847781ae074437341e585c200f422d81e5034e0db423941e580e20792239c143027e0ece240893086db0c840ca8cb5054b0ccc6534121816e0a941d98ee708e612d40f1836d08ee309c01e845b064201cc19a8ef702420ef225ac00500ce0db61b68477834e3bea239c0791c050ece04180b686db0cd41998ef7071a3bb2152c081016d04e62388138848b0fc4186418182721ce208cc011000a046423b8062824311fc12240b7807a116c1908071171e02dc0908d47030202246d6847f00f6021c6758d85048a0fec4788880830300f405b81211a8e0c8447480891b5904e62398180824300f419081210d46050c01e82e101163612090c03d064211c42428dad054a0484421841f011636140d384b51b610486090813d165d048601e813f0282) (ReplayFast.packedGroup 6 0x17a42f38b0c8c632c3c2f78b108c5b17ac30e85e90bce2d0a30ec5eb168a17bc5a345eb8bd617d42f88b6a8c23007c00680ba8c1f087c0fa460b8c7e1aba2dac6d10c8a086411e856907c90f5e1eb8a6a89f713ec24885b48c0305a426245bf843e05a40fa45958b2a2c1a2dac5ab09ad165629a8afe8acf1aec32382428a8314cc29b8ac08a7f14cc29b8b0089bf02a4053889c89ab0f2421883d99f8e0f8a065c3d90196296a269c6470d2912de2b685d8896b3e6c17144b389662a1c2f48a82896717b42fb8b0e890314c45824473862e1352238c2b514ad0e2e23885f70bf20e2a238c4710bd617a454a4471955217d454b44218c22108208ac115158d108633f8aa087f70c1c0b984c281fb03f42f485e716c903f607e8b6887e30fc42f485ef11190fc644485e711090fb61f685e90bee268a1f6c9db0bda26821e6c5e70bde276a1d9c9dd0bd227621d8c36d0bd217bc4ee438d860e0e7a1c5cb450bda2a521c4c7a707d50e0e27987ba86fb0cfc26d436d93b6179c4ec433782622fb216bc4e50e510b4e5f78be682f7161c0bd411f875a047a061c04901850b46196861c859f112436241dd8baa0772155c4e716e9079622281e4830311040c0425f88a20ec2128c4490e5d092e2728a988493111440742458a42291a0b8c2ab02e108560ff8600842700cc0bb41fb86ca0d8c1e782e907e9079607a843883c703d421b85891f51065609e87b2830303d405b417d8ace08ea0bdc29505360a8430741518b0e137209cc4930a4212fa092c2f70fed048627984ed09ee2d3208fc32b0a71046608a8ac50a622b2a08ac5350a662afa089cac505e62b82084c4e509e613c456140ef95762ae455b40c3807a1b2a05bc3cf086d023e24e802280e70b2c164829d1f5101160a8860a8083027412f40278a7e01d42a0402589a205f2001c03f007a000c16c80b7064200540028027008201140398b731a220b440a180251a460b846018d191f320fc42ec807d096e048466c4073807e00f416c832100e60054002832706560cb4061808f077a0094762830d061e0fc452e408f864201cc1e18321064e0cac084808f01dd042601f8451021205047504109807e0b441c48e9a81df0c8403983c3065a0cac01f8ec51bd6069c03e8eb0808b0204022408f818600fc01e82d90d260092022c1310082009c00180b7008a02841908073007e00f400a8005011e336408480ef077a0094691830d03020fc409740ef808a000c01f803d011e336408481310082009c0508321012206044748d2281231144097408f807a000c01f8b730082009c16c80b706422fac0128d23048a04e4349880a8083009c00180b7064201cc02082ef064e0f0c3a74041804e301c01f803d00060b6405b83210082344468e80891a460e340fd4041980e00fc1958beb0081009e00180b7004e024404740c3807e06545fa4091864e121401f803d05b20c840408e9b071a01e46ef408f804e11e4242803f007a000c16c80b7008a0c845b98d111a4a023c23f809101863362048c03f007a0b64002838d1702046468e836b0702343c1728d210122040c214834f12a603aa061c03f007a000c013848500f63442047c485007e00f4688832107f6092a013c03f007a000c0138d231806069c0458d18804f02dc001803f06560cb40138ec4808302047504027807e069c0418eb0804b00fc3a7832706563ada001c0b700060094193832b004e023c0618c2d08f6010461540c381020092047c0b7004a0c9c195832d0006009c7ae85bf008a035c0f2402786420b44013408d8b221634211405b889a0fd2013c025016e0cb419380030102009a020c045004a035c12880b6804f3bcc0d380831dc900960018045011e02dc0508321007a009406a808d00b603bc02083ad090a11e46a286ef10460b9401383251a8212cc3ad80c30429010602280a1016e000c01280d500b603bc01f879d08f60104038c5730ada1022020c045016e000c012804101aa016c3ce84810cee01c43b2803d0bb2069c16e812508e61652038c0b7008a009406a80030eca016c05080ef081600f40d381250b2a00f400280670a5205ec0458da28083028406a805b01de1e7423d882309021d940468677064201cc0388041022a149c29185070b62151427040ef811a19dc190803d083e164422383f5079e03bc3ce847b03c60c8c6d283f9023e20bc1918073007a0054002880906c236841b78429059e34c4089806483c711ec039803d002a00446dc8da307f220bc08f880906c236d421483711a6e0b3c08980f8823f1d9401e8115034e14ac41f812504261d4a08ac5d91f1e0b7423940ef8cee0c84039803d002a121423c8d4d0dde0fe46a0882f0eb617643f38d29085235241b0838116f5016e046832100b61082046c321007a16fc3af83ad05a212cc1928d4480b702841908073011a108c1e683f5089e11340a083bd0f39009600180b7008a0c84012805b01de023421140ef814200f40088005079a0fd4227844d0882050437180f900ca18b2046c321007a16fc474875e80b70ecc2104025800602dc01e87230e3e16fc208875f0e0a11e41fc8da5064a36fa001c04500b616fc012805b0b7e000c02280ef011a304a077c0ef00b616fc0018321016e0114168811501ae30940f280d708f612d41fc8083034e3d0a08ac3210cee)) (q (ReplayFast.packedGroup 6 0x231c2c985eb027a0a8c41d83f108060edc1f18a0888070f242f582a3032a114c2018405081e28a4072842d0d2a187c06482f512272b442f48acc918f1ddc59e460b8c16032225ac4110bd50f8e15f84b50525054e4a6895114c22522092c5eb08960a8c0a98aa3154e04f448988c7024a2c8c5728b69166a0f1c17b845907c619f4348842d01ca1c4c518860911b10496151872704ea22340728a1707be0bdc4b78b15024a270a50bcadb15ae26bc3678459085a1a5430f88bf11791c9e3938b3c911b17ac22582a3111a1f9a463c5eb02a62a8c55382a3089603d4463491382a62a8c5538aef16222c24569891301ca03d457986cf08b20d2c7bc86970c7627840d687751551244e2f5844b0546231e3f38275111904961e3815b0249054e0a980fd154e004c13b88c70d9e244c2f48b24922712342f5813d08960a8c2d084590ca617a44c48a170762056c5238a350eea1c4c15e81ad01ca0b8c216820d12261a5a523ca47044a1a542b5842d0c7e03945464a178bd604f422582a304d623743048a34918f004c3bbc5e916711a2e22981950776107a13bc5eb027a112c1518b2916222cf45b583c70e422b441dd819508a623843048a3904d61c4c4ee80e504ee22fa304c3c70b52031430483fd01ca1a2c09482190eed21ce2d085a31421054e13d815287b30f2c304415382a6108213bcfc70859054e13b85eb09660f240a985ab08360b041ec85ed14fa2a8454e43d9959e2a845b0415389660f2421285eb054616340a980e508360b0443985ed151229f422c82f507b210b2439c48d13162b3c17a83e30d06189c13c84af0b5f056c4ed42c18bee17a43908a7e84ef0b0400982710bd609dc59b85e9166509de2d78873142e2c4c463827715062702439c5e9162e0f1c390841b156916be57885e915e9004e15180f5052a0afc00942c190e616bc160801303c921ce43981e583ca2a3e2f685f71675079654985e9151d004e151883b0bd603d43f3801300ee0d4c23181e490e70a8c07a88729553282c30488c2954b0bd45574aa38bd60a8c22585c50a5a1b02542ca850bee2c32550c2f509d21e0a367c3c907962bba057c0af0d9d28261db8076904f209c7bc470794120fd22b1c15b0e0e1fda24dc5630959023e24d808e894f16742534a97893a060c26e4a959ee62a4617c83f48cf706b45e34155854620ec07a867b0fce3ea402281548ceb0114134416b82be05ac01144678592082410284da837b08942d1867482ab0a8c07a8fa902aa092423381bc8e4f0f7c57646cf82d6093a253c2250c0e1c9c25386cf047612a42dd46ab844a1aaa304c5a90c1122be4578642951b1ddc0944a83844a1cb2535c68f047927a606d8d208c17182c3fb46af93d20dd2092c6af024929a629685d8901b029c4064a6187921c862798720904b0a8c00e882480bf017c0484a5d85ea1c9a52bc225014e08f2523c2250b5219d251fc0e5025128a62e28b830fcd0d561aa8236943b0e1c0954a09860a0be411b49a389e608944d0c15b0f2525f6322861a92f310c44b8c8270a191cf622780f5177913561a5837487130bd4053838887bf0d2c17b80c909aa1a0c072863b0e7a3ea21c4c15b0711054e2e287e71f52007401083df02a52236005801d1119256e11283c912f1254e094812b127f00c405d493d814e0e22498c5a5078e1c9a3bdc3c70ef523e61d3836491d30e841b248af8d2210b2446c0bb10b1222642c8035025922060c684dc90e73ea453482948e5b029c396486f874e0d8a435c4910981219e112825890c316cc26e485d8da216ea42cc067025921561e48f7890a3002c010830c909b00bc0d548478b1e124459648438a0a12f21c6c4510a4e017c1c6430788a2149c006805f060e1a4a37dc0030df51dc60018770907f012c0078828837b004c0ab81bd00ed20ee02580190fcd20de2cb859d0b3228b2417c4dd09ae061c2a2482d833a0b8a414c295052e013411b482581e21f9a11bc235046e008a411c04b009204b2349c6930739207e0fb81c2902f0bb4011480180062002407c5b30312124427f84d88c3b03947bc45eb8716187413d85ea8c3b0e2c407827b0c39203e2f485e704f62d0a402c58f0a4e1d6a2d7c5af045e0a8c1498295008a03c4402480b84762026322868a8f030ba41b345638ac61e02403c76b1531201606782688fd716cc24e858a8fcf3ea414a820103851f5611280a31f8204323e7c0a10e111ef624b8161097d1eee39787f68f5711041e7803b0f3b00dc1fa47978afa13723c3c22f05351e0e35787b88e430bd43dd86af8e421aba3b2c3c716291d7e05383e48eb71714426475385ee29823a7c059021d1d0e05288ae8e7f15b42b884d68e7b06b44f046178c2e199a39dc2250b4e181a39cc48f0a6e11ca39bc4c5097e0c1c51f473380061faa397c76b04851c162d987048e5b2efc45f4729844a056c11d4723806601aa38fc2250475078e22282a303c51bfe11e86ff0c951c6e24785370a19075e0ad805903ad1c4e14e822f057a0a52383c76b04811c160c484dc8e0305a40f646ff8c7e0faa37bc0a905ee0faa377c0e514dd1b8e1d083628d8b0bdc7d746bb8b62135a351c5c514111a7e2d884e08c1f0a9c307469394d60e841cf4305889a0c1450e467f812e02d233bc6770bda179c5484677952617cc59e46538c62) (ReplayFast.packedGroup 6 0x292a340c43f0d35088e22282228733025406743978732174c1cb402589a21a0401247659f9e18a407d47298092013c1ce47278096013c21d426184c2162a390c2a3009601340368763107d1aae22286aa8e0f036c06a8d188d9f17b43f046c1855204f44b946ab92d201da1e9c3cf07a63f4a353c12f0256025c598469d807202ea119c2331fa507560d781d48d371184537450f9036143a346c31716511a2e32686d70b7519f617e83d107e919e6025804d1f5115ae027856a844703cc11141f783ee07f428c467783ee070233ac1af050919760a581c684ef2c5413b8b228c171a9c095456b85d2008a27ec367092a0ba426144b59886011a176c5890b0e0bb2253c585087511ee104854888e7362479e83271e7d08de22283dd01e608dc1b1c86f087508de2228237086e0d8c0798f9e885b1b3c3b28af2884316cc1f1858a88070ad44ef43e384620f8a1fdc0350d350f8e1198022876b0184376439f856e219a1b2ca3d057227ca04dc0990136162a1abc5250b821762182c59710e508de222843484470f7421b41f18bce29da00ac2af092614940dd8519002a07c407a829704121d8a0f8c805092614940dd85190a3a0ea41b082e902d2130a08dc58f0a4a0abc2e0844b0bb10056292811b002a163c12481bb0926149428e85190752088c2be804f055e018422883fb0f320d5c0f982371f16299c27e84b907860e7a08dc58f088a205200ac1bb0926149428e85190752013c2c78361002a06ec157852505820a5c03b85c1043607c408d85d885830afc03b42498a4a17042258fa68447013c1578299052603d415f8077002a20141b040af815e17dc2f688de815f22dc2f488b8812316c426c40138bd6112c15185c5012216442ec852d06ca09bc2f5844b01220d9409e85c50b220a8c2ec82230816004c05783cd0b7203f424685e710a63f4412485ef146d09260ad859d0d5617bc1e58b2684470f3c16040138b8a17ac22580910b220a8c1b285d9076a004c296416b9d6e34741958eb2802709bc2f584170816105422588010026088c182816b0142092459a8a3116d22c8c46c85a302a6202411e424987c6100c43989130bd2262424689a1047a13cc32182491649100e2018ad0802717ac20b840b002610844c28b3514622da459188d902b6168c112880b02a5108620a841707c6123420b840b082a244c20188730bd228d459288dd044a054c1e5869c880726345b589a314710f8e59c896f1432268c55943b5812202bc1da43df8b520f2c1a584590d1a054a1dac5eb06ab105c1d843058b120c1407a83548713165c2cd8b26870f165c2ce8a368707139c27889cc862b17ac15183cf01ea1f9c010844b03020c5421d43558b121cd41aa843a86cb02442f58417154d0bb61768236849f1234286416b8b120a8c4118706815f09d4057415f89d22d7a057c09102d608b415180b3049e209441d85eb0b22112c2e285d90a5a02bc0af8415000617cc3e5427786962b5a0b5c091054617ac2c8844b0b8a176429682a3045a02cc1278825107617ac2258415082e02bc400815f82be2a540b5409184ee02442dc80fc82a711640a94277812217bc2f3827706ca09bc51b4365812216e432985ef0bce17ac13b813d08960a8c2e283830b1215d411685d913b614b41b282c107922cea1c1c0910b72194c2f785e704ee0e1c1c489db07062cea1c3c0910b72194c2f785e70bd609dc22582a30b8a293c296801316760f241da840f070e2b3a1dac8df027a112c593868b0c110e2607a801311190e1e17a84f50f050e0e1e48365891a129a13bca410121054e1e58fb881930bdc55240918192054c2ba85eb08960a8c2e28a69045a024432980fd0bd605542078277118e0f2448982f50e42182c0ad898884ef27544ec89c314c226a2048c22f0aea088c2c485eb08960a8c2e28aa7027a176432982c101fa17ac09e844b0546123413b88730eee1b3c303856b0cfa19741f280a1012204a41c780e5176e0652160c2a301ea287421d4153954617ac208827b084209ec2f5822f045a088c259838706ca0f2420d83830712054c16085ed13150e261e4815b0c160bd41608acf06eb17b453e436586ca106c1ba8a8f02a50dd60ad838905ea1fdc358864d0e520dd21c4cab50bda29ea1b2c41b06c90e1e151844b0b8a1b042c480f5148610ec1c3847b02550e0e1e4848d070626f44d389930b5229721c1c5f70e4226721bac9ff11620bd4053856286cb12344dd89c1131e26941e385a9076a0e0a124c3cb0c0d049629884728193049425a80fd0492049406484b505460d941ba838907be258455782f50c16056c13a89ae87130a8c12480c9024a12d42f581550eee1c9a1bac5eb081e04921b2c5eb02aa0a8c393867707be17b45404249824a032425a85eb02aa25945848ad315e60d2c12483ad150a103c55882f306ea19e433587f702b609d44db424995a62c240aa8af306962a140ca8465081e0d941858ab105e63d3c7ab832b065236840d48f5882ab118412440c9824a12d407e83e3154e05542f5848d0ca603241dd88c70792244c17a87210c1606f64c4815b13b103262f58155027a209422582a3032a114c202840f129e254c20180e5019225bc4e188c907122aca064c3c9085a1a5430f80c905ea2b4450081bd1351100e3ba82bd0ce90f8e55381550ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xef40a08d37011234a2007c0e90e6a01bc00d84b5001e013c003804b01d603fc23685d70886104c41483bd06260b443d840eb8e6a013c00d8007009a012c20d843f062210ec23c858905a20a6c3d840e980de3ef4235409389c609cc47f862f098e012400b804d0096024c6788d391af60a040758661202218840a380e91aba040408389971a1103ae0278db705ce01bc00d800706360c8419283291b4a36e418884170785024e2d584c7009e006c003804d00960fe40498d351aee0a04075831f063a0b941908da106221cd420b840d08a903ae027804d1aee012467686612022051c03e8d5b033a361a049c4c70092012c80186610c42072c0758cdb0502024c42541cba006199430a8fa107f201340258d2b012610a441a81cb0572117a075c4c700de01b402580eb00fa34b40c882cc8c5f131c02780490096339c6ca8d2f0c5e346c0758d988c5f013c6ca804919ce006c003862f0836105c188847905a236441cb86cf86e21fa2317c04f1b2a0124673806f003612d4003804b01fe11ac23684430e6a104c1de83131b2e116e168836f0fd103ae04982e70852400c33086210cda03ac02a834e88af223c21c86ce8783013402583c088730134025826f03360f0614e8296853f1f842fb888684ab0134025829f14c5072e026804b1a56345c6bd9003202a212a0a4c04f009610e4037801b000e10fc39a844307820c4c1a340cf89c6033c0a481cb0ba609520e5c6e90c5e1c9c427804b1a6601346ba806f08ae11bc2d881cb0f8e1c441408d928397012402681cb0b0e08b426e818d032235640f588b883972e3c22d804d0096162c7d484990baa072a317c06d009a012c2bd85850b12137438e804b1a6601346ba8d93053618ba3a4c06d009a012c38ec25d00e51c4603687c7058e039c37887408dd3012c699804f0ff918be14087c684ab1b740e5c87f009a35d40278dab0a1636cc037806d0dc105262d5804d1aea0124271827b04f209cc0a48191031a1c446c281eb1ab207343744149898e012c699804d1aea01b400380191ace13740a486050b0e18bc808871d1ab205dc0e582990db2095238ec04d1aea05240258d33009233ac03681d1028e1b6413f82548e23005c13980cd1a3e09e40268d75009206440c68d8503d635640e687490eba031425487551b3e104438e81431a8d033e067871110791c7600b800701aa3f7c6824711802e218c388801709ca1ffc13980cd0e3a1e9468f80c508262102388c7f9082609cc38880cd1072217c3cd486389d213b4432485f818a347a41ec869103b13944434457911e21a422d806f009e006c003804b10be115c07f846b08861cd440e831310560bdc6cf4457809634cc0278daf10ce115c427884507aa10f23fec43910ce213a38acdb30996359a067c87510c6033c3fe84f310e1033e00b84130e2a033c41e8d1f018a09cc3cf47378a4e1cda34dc5270979031e2268303018e1a6a4efc35308c610d24eac04d009e1b22032c1bb054201940f94497892e058c34d49c59736271466449bb937626da4b3c58d0b22164c4ec8967161927362f389da938b0cac65a43838706271427589c69387138428349bb85ee26ba429c085010632221c0c38110a526962c6862c9347163c2c685911325267627588ce91db242c05388ec93272bec58684e5160525be2c7859112de263e27584f115ed25be2c7859112d32be42738b0092cf029c46e496182d214a425f412589da04924afc083010e022c6a5495d8ba6175409549598b22170c22085d8805300a403349578066019a1e3cfaf078e3f12142c2b904520a124a8c3cb174125361d58b509297149c26247a387021e8a4a4c44f07e925160268203186d24b62e885cf0251210e2908842924b2a7c52282b913ed0e7e0e88371073d236617984aa88e32a242388b26919323247938f6109a23daa464c8c91e46132479448c9899a132c7b148c7918e3752363c5450d8e151a463ce51020a390a45cc8690ece056c3c248b7803a02d2458c5e711a520ee2f3883a9143179c2f78920911b026c05a4873855204aa433cdaf085236aa429c3a1077d03de00e80f6907f23842f488dc907717bc46f4799925203ec4a247078f321c1c67f48339c4a036467b48258076008c17e880a904709bc0694821813a033a40dc02b0175186626588a90c6e186427c477d8a421df23fbc4910fed157e1ac89868937157c24d439f873e25842f7895e901700ec0bb439f84f6252c1cf89590822206a1cfc80b124a20844ab8273114224b405385a9073e258a410c821082e25721cfc22504f622844a580c514d60e7a410c27b0bf2252a405c80b04f2258240dc5f912b9202e13a85f312950bae2c2843708760bac43748098aca0ffa3fbc4ff097d1fd601d856a8fa7012c7f8431985ce0c623e5c51514e11e6606d80d91c551e0e2928505092605a425f477d8926146205bc441016d1c2e0ac81aa826f00442f8813717ed1ae606b80db1d4504de00881370022115c4b3414581ca0382012c14500490f9e1938f5c8277113c7db41378276305a008c0110d7100fe06b80d51a9d00461f3801100061fd42098833018a1c2a008c70b002209e43be40118472004400184190fe900463be8011000a208405d80a7007e09ec3e98143026e389a3bbc2a113e11dd629289f48b7f0a9c2df469b8a4e) (q (ReplayFast.packedGroup 6 0x136026804b020204cc051813f1c7239241408e4c80af0cb4076400f80de1cd420b840d08d1000600782730002024c03f89d510fe1d9c07f87e1028203a403988750002275443f8093001e01bc026804b0f0e11ec447853700ae0844443414181fe1f84000809300fe1d9c039887513aa21fc037806d009201342a188870a6208447968e171b1e07440c78f0c81ff0004049807f0ece01cc43a89d510fe003c037806d009a012c38987c7035e03fc6ba84c90a8635fa07fc001012601fc3b389d510fe003c02587130f8e06bc039887500de01b4024804d01fe063c2a188870a623cb470981d31e1103fe000809300fe1d9c4ea887f001e012c38980e98f8e06bc03988750002275443f806f00da01342a188870a6203a479b409380e6003c00089d500de01b4026804b012609c4389821f10fe21d43e38543110e1d9c0d785311afe3cdc0c980e9899a3c6a049c073001e024c00040bd899a36ca049c4e304e621d44ea887f00de01b40248017000e013402585430442221c0b8852912c2024c0b484ed0a621e143e381f3098a200c2eb82af05fe0c041758741017a20ac42780a901ce391a049c04d009608bc14c4073801e000427184910e09003e00084e30126003c248896101fe03a424889d500de01b4026804b00e60f0207fc19b09222584074c06d0441003e036800f0126088404981a501d1003e0008529012606944ea806d0092013402584e30b7e25842c382990586003c07f87d68127024c0a0827b028f221c2f4888e828301b416440ed973e231a074c00f04f621d2039c07301a315f441740938002012427180d101d203b43d487e10282024c3e382b319ce01f46c0409393aa01340258297012617540c68c1c8283003c43a40ed800203a4068814101da003c3eb4141800203a44ea80ed01fe003e036800113aa01bc2a480190316003c38a40ff80da01bc2a4887110f21e7c4368533056e3672076c9d500de01b42a284fa801f133400740e988ae03a407685ed0f5a03fc03f876881ff0acc4ea8883009201340d78f711c223cac32c81d30c8e3c1c38f816d0f1103b603f80e909c603b43a587c3042203b43c588ff0092001c02681a11f4a104c37a87b5018a3aac75681d11bc903a627180ed01a203a43d740ed809a012c14d82970b0e17540d084be81d303444ea87d90f1e01fc3a681af0fba2ebc07440eb832e1372074c04d0aae3caa068c3c1033501fe024804d0e55015e78e84cd1e810006000807f00ae21a4068881d10e903460d2805709c603444438049009a03a40d081ea81d31ea4024804d0ece03a43e3819b0fc20acc1088f2b03420b4a074c255078209f2068c06d009a012c03981970181033e036819b058503062be81508127136c026804b053605ec3cb40899b9212a46e940578b7a138c13d806f00da012400b8007009a012c0d281a104f2065c0f58fa501d61b1c20d841906820cf40a1881b02221c0c044805710f102260278049072e013427188c901122db472d8e691bae0e7c73d407f84e601fa044c81109ca206203fc4e310d2221c27288750b660624075400180fe0004044827310790226139887480ff0004067800f099a21e426685e910e1015e2f687d6801f01b4037854700da00640c5804f1ad20124670804d001e35bc264886d0a361494291876100ae204a007cd610a1635ba000c06d009a012c000800f0afa16cc039400f800201b4026804b09c603ac00784d70b0e01fa007c4e301d6024c044800f01820004067806f00da013c003804d00321b845a8852501a21624132840908ce03a416540d180da013406840eb80de01b416640e984aa09ec45c8177108a0fe46ae40d1809601fa049c001009e012c2718093087a15ec2c285890e921372049c0010126138c2e1806f00da013c026804b01fe11b42e985b10dc2136c26b85870e91024e036804f009a012c271843f087615ec2c2858909ba01fe0c48072801f000426380cf00de013c024801b000e012c271800f00fe33646908089084a1cd4049846d087e10ec2bd858509ae034468e831304a22532068c2e7064a0dc436d831a81271cd4212804f1a420b9c0248cd90036001c02583f707aa0c7c4c38661062619b423a8d1c8113033c037801b000e11ac23780e90816103c23c831105a2200a03fc00109c6101c037804f002e012c068846d08de099c21f84a710c1003e0078001002e0334037806d09c616cc13382cc801f131c067804f0092006c003804b09c6343c66c8d251a4210a4173800f069e19bc33886630c460c6c42b8321064a33d468e805387e60c42007cd25009e34840258d0f0852012466c801b000e0dac1b88d1d001e0c3c0a4884e801f013c690804919b2006c003836b06e23474187841906250006067804f0092006c003804d0096115c13988ff0c5e003c0498d0f19b2345c6928d2108520b9c03f8d2300020d3c1b583711a3a0ce4187400188520a0433986710c7a188c42580ed00a6000436c400f84e623fc317806f003612d40278049000e013402580e90e6a003c0448ce31aee03ac07f846d0886104c1de831308b635e2075c04d009e35dc0248ce30036001c20d831108f203ac6b9408981d21cd402780490036001c025828119b634d4044841b062211e469880eb872e0b4436740898096013c074806f01fe11b422184450826) (ReplayFast.packedGroup 6 0xa0a14dc30f053514e62a4853911f9127e2c886b286bf127c1af851e8c030c0444c80a9115516fe49185e9123d16f659285e9165116ae79c8e21039e3d121f1cb6316d613945ab426187c609821e0c97f131213944bb43bd87820ef22d4c3a71faa007c62141fb861a07ea274c4e9091623622d0c68b01f5165e09f8a4c82f70ea41b04147828e05ec48680a31371005e00b80b48afb14f44bd45498f6e14e629c8901057223ca2a2c62b1f9d150e5d18fca8a370a9c28d8aa6814b150c47680a5014626da2a1c8c3113602a445642eb85d6237229cc2b5056623da28dc411054e0e2a27dce57007e3a9227cc0e52015137e0cb8268897f16742cb8a12894f0c142d48a3882030ca40804237803a08da009c4a50025104e295841288f711345484475887e277a236c493108511ae4b789a288d30ea43e544678882285222fc5211165116e2e085770afe13740134237801208da22bc5cb0c15054e2d08152846308c43f54455853a20a2222c2030a2a279221ec0b1015a023a1fec56507f9109e11488fa884b028451f441385fe141430043718a0a0dc2203c9d30bd2275a201c52b0d450fe617b86c5176a1a0a1f2c529054e087c38043c39676039c49043c187822d7c29b8b64878314cc29a8b5a877b2d8c5b5853116d10d3e355835d00ed014e28e85170406151a01cc03900a506261a781891bc50ed601c83f31f5a02ea120c2270481092e397824a831708140c5439f8696209c28643798a461d6a0c9c521032506c615c894682fb056c354864502fa12b2002c00503610b1e2dc862c84db02c41f98816800b001413d83f0800b08241bc839f07561a9416382a301ea03c4097846f179e06c4002840b04da02ea1cfc12b10e61fea1bcc44508962f3a0d8c20907561b2c0d8804b0ec621cc3788445179d0dc617f894a86d71d4475a434f80a2062475481d31d590ce600e802110a21cdc188431f85660ae453f431d825600c4094415f806e00cc09640f9812e03e206ec0a301ba25f438441218a3a07cc1d4887a81df03bc090815f09ea13bc5a5415f82422d4c252812102bd0c6e50d84c0862714940dd82a103e50c3e3ef8292861b007c00680b486030c0405280a711d50c0648480a313690bae48f80a313b108ce1dd8f8e845f08bc11942cf8b1e1dfa166c4990926141a164c52b077d085e2e0894d042d0b0e1a586af12a10ab60548ba307d50aae15689f8850b06bc142429f86b2232a138c2a30b8a164449942678a560ed2132c52902d21fda12cc3850f01042615482e281df03bc155810915990956013854707521472044c3bf0dce302a016c02d0112335a0c9c493098502260408dc70326373c044893b1bad09460fe8c3681130214044419f86461b4a0c9c083011300b466b403d888e0fd2016c1971baa372c0d48dd9099a17f46e9832505ca0c6c33384270c0a373401681a5007a373a016c5fd1bb6064c6e981a91bb2372c0168089064a3752016c1a91bb200b47cb8dd704a237520c9cdd3035237646e584cb0a9e373c0cf8dc9115218dc3348dd5064a0b940c940899b92022430c403d807a25140458dd683270c6c2668192813b02744a741938326372a128c5fd1ba60b946ed808b0a9a373c0cf84c91ba602241928b2b0c2e13e2108ca4901c101b6246806c8397249453682b31459063e49282b7056a279a0c4c18903a207346f241899bc2073c755417b828e23120b8c17102f6239405388e282f7028c052892682e3228c44880a9113d05b66698167996a1344630415182a2132c2668cb882a331942648c5482931214211414789be1d0c477414187922884215413f856e100a09aca0d14aa0acc5434133949e0aa405c410186560c8c6d340ff891e2f62074c52701d1033e1e480a507c9000600085ef019d03a622683030e51033e00085e7111501fe29485be80db0d2c4b8842a809b0a7433c401b86ee0cbc1bc400f8a563e1a000c00f04f20004007826d04aa006c0b3829e80371ea43e3806d0092066c3b380cf0fc20acc4438221042201e470a400f8002051c13d800f04e601fc02680e900360a8c49740e9802e03340248007009602d409f80e90dca03b419686fd083610643868703026a38e2074c04301fe035c06d8e90809b01fc00b8273019a003c13d806d000e012c1618101016a04fc099804d01d23a545c680d70dc901360038017016a1e243e48725009a1d12099c049009601e46e2410180da09ec13982c300fe005c066800f0092001c025801b022202ec20685ed0f921eb442487250566031474a407f802e09cc066800f04f6010c02480070096040400d892f02220a8c050807f0175040637c876f002e001c02580b5027e1cc405180ff906638e2074c2b5056e1e2a007c27b0092005c003804b001e006c49781110546028405d8273081a01fc2f687ad0f121c9442487c904520acc07d80938b5203145cc407f8ede1be43c787af0fca089c07d868f0b460ae412c840d018a1f4200dc27b003501ce1e5873a8037006c00381430e42104420b8ffb08360b3c18680570dfa1ec43b987ed174a1fc202bc4e3065a14e2007c27b027e001c00b80b500de01b403f8703001e10343e2400f8e6a01240258419001e01cc37280570df901ce02780d701b61ae474f8e9d085201ca03fc007002e02d4040804900f2371a039c32d0fe5))) (q (q (ReplayFast.packedGroup 6 0x2f2092c12508991bfe37c84da8dfb015c18f444d889a35aa37cc209059511366b283231acd0496092833106563c7a092c1251e4904666c183231b09040608c844c80af015c08046e79ae636a42858da08d4b0cc41938ebc8d3717a45764659964a2ce422c8b6a8a83149c24f44978bd228e2226c541159d045608a8aca818f170c32c4063818e03a4181844d0a4e19f434980330006125c03142e9879e0d8c174843a8cdf124427f869a8cb314a42c78ba88c03170c5d445c9860600421b1c3cf06c602da2cdc0b1015a19ba133c25f0ad6099a180c60106022302253c40f1555078e3ab81e286f311441bc44958b36129a19cc019067104ce2e5813288f70bec32c4237803e08da22bc5c908ad0bee24a82fa83f30f4423d41f38b96171c0fa81f903e509b61f7826c8243048428c433980160ce2032c52500c9047e2d2811e8d0313fc37a45f19ebe3da41938dbe89ef0ae421340eb8a0203ac1a34183827a112c360809710e5055e0c1815689df03cc34041e183c2019a257cb1b09ce2c7a00dca4104ea0f34163801b082a12ba0dccb2707962cea0abc1b902ad12be2f7801b058e103c35183c38bce28dc5878b271506237a18dca2315f2233c5418b1a862b1a8c51184e714550aae35284e716a908fe2cd859d141d072e11289ea831f063c0e5422d81461d920fdc3c9174105962b284ae828b02a437f401b955613bc27b86a500362aaa068c0e50219006e00d82650be102ce295849e8037290437382c7088e164400086f9028a0a7440a852d003604f4068822d01660aac33e812901e20592068c6a30dce13dc16386f9028a006c37d8591088e2054296840b0922138c0fd8407135a22ac4ed89bd01a20f7c4e041fb8dce0b1c0a286f90b22111c40a852d0816006c09e8491053a1a8c27b83870b72138c11285e701fa237c5758b2701a2031459d834b079607ec33e8129025e0d9c4b688971d3e27a471941fb814207ec321864b0d1218341ff832d01bd03460c0831508c603420fdc0a1016208fc0ac831a80371be437382c704ea13dc35185b90df6179c1d880fd1242237c575898b0e32016432487d50c6603940fd801b1675051613a84f70bce276c27186e709ee0b1c37c83c309ea1efc37e840b0bce04f4154844714ee237c5938145056220b44358b8707e61b02380c2cb0a751bf627b86a30df7179c51b43c384ea1b9c27b82c70df21a8c2dc85e7076228dc490898b15d6016446f87d501ca07ec1e18a768df3138c37385f10deb124437145f189ee13d43df432f8be2179c5a242d1880e24a44cc828513b5015e02b82d11b3e0cbc6d6401b8696006a0fdc447079e02dc21d846303f51b9e36c8a4104ea1b9a374c0b900591b9e55586e902b21b9c24885b909c613dc1d885e70dea24f446f46f585de0bc434d8aea8dd32aac37384f709c621ac17786a30b720ec42f38a37044a1bfc05388de8dcf179c3738abd09ee2d52373c4f109ea2b3a18dc00109c60fcc056831a845f08bc13442fb85f61a6a372c033006e04ba12ec25d03551b8e181869a8dc316e420a862c8db70d2438d46d98b72194a369c44b1f6d1b3e2948fa68d9705bc0b0802285bf0b7c24344a38946026a362c43f0bb11ae600480668d67029c4e546af863a019c43946ab91d2011a01dc03b10991a962f38b608d4709bc52046838d0603ea23ac5ef0f7d0d6e231843508ea06541ad835d0dc5165e21386510cae402a114c10b00f604320a2c229018a23ec5ce86510142051229ec2af00c21144095453b827a042218fcaab12250ace29d853d00ed04fe09f89ef027e0c7c51d413f8b2e0acc09f8a0283f707ec437468f80b2039c3ea413b8b2204ea341c0e7115d082e105851e8cf33f4c43945f9855e17e2305c02f1f49000e001860a87b7000c1ed445580061152130c00304c110f6001843c869f000c1a7426d800609b218dc00306350ce60018338811f000c047467380063fca338c0030fe9094600182508843000c210466f8006286a32dc0030cb519a600188248ccf000c61b466580061f4a176c00305d915ae001856a8583000c16046638006282232cc0030e6d191e00186ca82cb000c0b24077800601da31ec0031ee9008e00180228c6f000c7b9437988060de4009462f8ea621720a2c657028a04a2311c15b01521e9c7e5462180a20e5a2fcc52b00c207ca1fac06b0f2a00c41fa45f380d61e540198192883707dc11043f182b60b5a064cab101922aea105c003041504ce2ea813283c7000c0f18a4303720f6a172c01d03723f4a092c3271e41047e2478124804b0b940124107864e3bda082c05903b1000e1f8827b000500462208a5e8007000c082811f08361bec400827304f21e443b88225020e1ccc39685f90fde1044008441b823e04142fb85f90022106c44243e78d521ee209bc68309ca122c5da411f8be60412083c417081a04da082c7db0bd21f8a080c1011b760f9c7b34101823e04046d841038206041c0828e52820700b40818e048c330164016429b845e0a6c7e946178c2e17a43a388868c2f1d1c44746159246244422c890e897f166c25f460b9ee60fd2302cb570bd22d4a1eec5e70bde2baa1edc3dd07b6008a1b5c75106d637a41b98ec28afb17b459345499e023bec2688ee280a7124c2be8052842f085c023430f87e602e2141c2a10376) (ReplayFast.packedGroup 6 0x91415f86f10b720b0414580f1052200ec0ca83ab074e179c28f8499106e0c6a01dc3a50ce6082c28f800b0162161424c82cd031600ec01e42d185a20d7e20a824485a30c4c37885b905a208741af807705ba0d7420f4433879e1ce21afc6f1069e0b7616e828a85a30c4c378853b03de0f0c165824504020824145861d08660b441af80f30a3e02c42508022878707bc1df8194865f1aa43228be514661c7c2034313948209e42dc84a7062613c427a801b065e2aac31682a70a46170422486af0776176405c830117be087c0458bd4865f0f0c18984f1065d0f0e18984f50d6a0c4c27885e712420f0c4ed898b1676188c58743c3803613c42538a650786276a24dc15b0935129e13c83dd0b7218b42b086bd096213c411f81590b72179c51b871f0c9618fc37b84a70ca51af625884f10e9512c62588a408cf300dc35e80b48963179c1e684b1058d072e11381ca89631d0c11f81590b7212c22b0c5e70ac213c449045618cf2158238ec68b0e3d19e611f81590cf208942ce868b047519e62f788f48ac317bc47543e985ee0fa2210c499084108fe11f8a4089d31a8c38e423f858e09bc11f431b89d2217211fc279047e0c6c2b084a789ea1ad218dc4a7018e1d2433c85ef06351d2611f84a70baf13c41e184f11399129e2538561818e11d2253c23f09ea129a11fc0c70ac2102c13c87490bde08fc34585d68e9315843a1c5ef04f21d0c357874b070e16ec36886a90c8a1d343dc8751082a1d223a8c8bb140a1c64481474d91ae246c38c8a2e8e9709e44e64743870e273442e864502fa1d0a3a4c2f315551d1e13c83cc8baf233c48a89c70e32288a2b0c0c704f209142b044419f4a17f4015801082bb10e403b415782ba055a174c44105d10d8e220836280a71484029449587ee1252099c5d7026509b6056826c80a701d402944e98d5213a239ec6a90bce13a6274817d0e7913a64d889d109d226aa39ec98112aa13a44b145618bce158457e46b18f722f0c5ae46798bde271a258c65304720bdc25886b10c9a19e239cc6f108960d6c03b46fb93222572122c5ef070e0912357c5910d5d1be629281bb0eea0acc12a46af8b8214942644679828e090a2b0c9170ac2272a30ec28b05820b722dac20905c5166e56a8aeb15c62ab439c8ade86bb118c1ae8466818f031c52044fd8b0a166c4a4422f9fd608ba16ecfd30d72060a145c13d08960aa43574183827a112c0c1867885130b742ec41b985521802063c26f018e17bc37d411b81e22222063c5b90c5a1d14225858f037214a4063811b148213f47d38815008e1be40f8c21f02fd046e0dc811b0e89031e06381b98bde0a2c3a281f10e96290409e82a90bea16742dd86d104f216d42f382890c8a112c5b38b3b15d61c24050840b025206e430e45b5938226b44ed840711560f7c20589bc851707c43a585f50b3a16ec36885ef0e8a08dc52080cd081616d409e86570c8a09e414587cf05a30f3c4a48b870d810a2e22582d1115626f420a80f517ae1cf406289a712ba0ba43d18029022907c63a2874b148204f42fa859d0b761b441448219089607c42f78a41055216e436c85e701fa0f743a38b3a83e317d413c859d0b761d2c3a28a41055204f43a4844b0da217bc32b82d10cae191438480a1025203940f8900b05162d9c0d7898a8e9714843a2858f0b821b4c52040c78e8a0abc06347498bd604f422582a9046e03d44a9474790aa10947e545b5827a163c369857f09862e1c22b4561815215842da85ba8e8b17d4189c2790bde0e1c2dc85e70762248451b85bb0da2191438c883a82430a840dd812080cb019401a83128e8724a447389350e322292317c33f03290a4e40f82d5052509162f382448beb138c09c801a848b17bc587862f07b907063be8245038201d442d41e18886049a0afc15f10b100ce01981e08b9317d459f40638b92018a3a0c4470cf91c364b5805915ad07761ac81dc88e7138c22f801a83ab153c0ea411988e61c3408c468d8d1a2b42064c2b701911afe35f8ae88e6f2594569805912151cd65e98bf28e67105407747078e0e392c6a080d71d311cc634c86928e570eac243471d944613ac50f46b5882a2aaa2cac5230e3903e607c87e6820f1de46168331020d12765648aaf06962aca0abc49d02ad11fe23f847906fe10d227dcb2911c2031451c403f89f600fc685453f92da1ad405b427984ea09e2240c4810a7e16521b9ce191e9a0dcc7a3427984f22a9a240cb0f09022c2a1f1cd9b1e9a0cac7a54365961a14cc58842b787c61cac57d42b592d22c3209ac13506ca0ad415b89e28e5f148c465844d0a2d1cae17882f515b90f8e17982f515a50aae15583e28e530eec2918f8e8e4f139446e47258bee17b45674721818a2c920e2c5c103891b162e186c48e3b170424f42ab855613ac2788b4e8e370acc26d46bf85ee2c3220cc4190c591036206862c811f16c404784e0869b171429d834d0df21afa38ac89505722272388cefd06563bea27dc4fb01b6036471b470f8696123c4bc470d86620cac79d4311803e0c42352cef31b4e036475c403f807e349a0b5c497146904560b586a502291c0e56b8aed08b22b6a265ccb7131904563878d1e8203040408a44c9888e3e9a05ec0bd1ace13246b7420b877e0e94339806f0415095612a8518889b080c0e040bd8996)) (q (ReplayFast.packedGroup 6 0x9e413e43b5844a0fc21adc43f06b50e6e224847e85270b6c149439182d2013c063438d8bd2048202ac0e701f6192c315805502190d8603a83608717089c0ad8b410c92190c31d85ff1772177c33a4093844a024c38443838e1a243a1bdccb5064e32a21abc8a71256029c4b2435394b222d406289ec84db09b449b4317854e0d5a180c41508310b961378a34838311340e042c9879e10dc00887ab0cfd0b162248402855b035468f42a1865a0ccc7a742878c2a132c02c870284db0f0c512426784f20ec212fc77b117d03a6371830301d213f209cc0a50dd104ae095831d0271096644b839a846b0f8c1da8f49065a365a03dc07b00fa3baa00ac169002908ae2c786ce836f0a740db82bf052d00860188097022e02d2006c021001a05da0c7c38304d905d62cc8440827f2dc42524139871e0b240334127855e0d5a015c0950056049a09ac135133a234209ac4e70e4d049e13c80ba823f2f8c5f085d882030bec365847a809f008c00f85290b1e09e41328169082608ac09c896112960dec24482ef024e08d428d82a10172013c1398027058a04040908301023e39c473a832d065234040ba8e72823f063c23881350b4a0c5c1e389311d0a072c2f189da82030b1413c80b904b2047c080818f09da04fa080ce771ce2153c080832d1cd6069468042598172047c1628e8f04b239d429a8531090214e420382ad14e50966162818f1ce9013e1bd804e846b163c294802302d208ac4a5812706560e2a093c2a7043e049a115c4130046140c11a82a7065608aa11ac503154d08ae2a0842283e70f1421d842c824f17641c881f4809f146c20f40238a5216042e085770afe160c2e185cb04ca05a44b080270942008c0238259034e07d2011c1f10455007e2c78061003e115c007401f88a20abc2c781c50bd6008c010801f001a1214133402384f217ac03082af0a52163c01183b709060a1c25a402382d2008c00e80610b1e0abc0f981268047018429486ed0bd60e34228804f094e0d4c12f8303055e008c7cf82350bf20b9409644a7855e14a42c7860113050c4e2c78312894b2d8c2f48b5e8943163c26185c70b15126e38b805b0149116636e82b28883169c2cf8a38887b0fcc34e426d84da27221bac00b116d09462dc86a3007609f2061c43d01860cb41948d4a81873bdc19a8d46800b030c0024039946a00e451141bb84a21caa090c375063d01961e58459123100562948493002a06ec0c98121053e01921bacacf04f60dd210cc645043208f42b4875e82e706bc28780fa82c7001c7d2402382e6058c011443d8e22353a218c5e713360ae44ca41b1836224da04fc58b1f3a027c33844258e2a224a1cdc12f0256025c40d404f8092013c1cd4421829609e40bb44098a6628e21f3c48d1ef20e7c34a86970cd618cc255854d09a9014e364805316ed090605480e70482134c21843c382b60f0a1eec15b0f810cae2c7832a878709e44ca43b5866a0ca46c9431180120c42195c5271ef5040e7298d4b01ae3a82076c78d02060cac07643a7874a151a1bdc30312950be629082f886f322842df435f8562011a197c58f024d040e0818ed502062e5c722431b8d362ba2189c5c10a421b4a17cc49304a90ba60bb880b0f39049e228812685a315ac1cd42cd8c52043a070c0e701c10a3e53c85e914e909c62078b2483f30c340fc426d93b213944e742458d1a2d8a0bec5c10841047e2f481468163051c2f483008157191432b811280b7290401dc27900730b1c01c84f51556103c20a85d680730c4c01d811f0b2200e4030852b058e04f422b84c880730c4c01c813d058d00e608f8591062600ec22882a9094a0b1c20a805b05de0be42058039097e1b0409485bb0726039436886d307ce02aa02dc11f0626164401d83790552016c08f82c7081612fc08f83130b2200ec1bc80a1055216542dd86d10d5219140be8be50bde1e642f385ae80bf02c402f405b88a204a41e9805a82fb101c0be85a1128508d6308869d0d2508062bb84b6823f16e408f862c82af02544a9411f862600ec228811f00c214ac09e82a90d4e183a08fc3cd023e1b440be8fdc823f179c2dd859d093624e2089c0fb084a038201dc5b90c5a0d7c189803b043e14ec378813d08960aa412286af040209c415f831b086623e4089895d0252077c7d48587046a09b2089c6af0626087c29d82bf086623e42f38aab0de20a3c20584bf0b761b4436a86a90cbe18d4089815705d20b4416682ef0f722d9c1d78ae682271ac408982f30b362b6408f8ae6863700ec12286af0626087c1008181032a23a413886f1027a112c154831b063a257409481df076a0bb47d4431b8626102c25f85bb0da2197c354821f0a761abc0ca818111d20eb4555828f0bce0ba435882f307b90ba635786f102ae0b4436082cd00a20bbc3dc837b15cd0b4621e826c859b1bc4225800300ba1b02100c6af15560c4c09e853b056207bc1e185e7059608041df840b097e11bc2dd84410da21aa432b832f02b207ac16682e912be0462166c0e5022e004417787b9080e0384539404191b60104094420b8b6210242c286bb03321a7a01dc35f094a00ec29683130de20aa4122813b04e2256410588f9008e07bc30e420b832a0f0c355403b86be0c4c01d82450de2069c0c8840b097e16ec368871b0e7900ee16883130a76) (ReplayFast.packedGroup 6 0x7dc2e7856d0ba216442c98269012a053c4a9411d8eb215c40fb858f0ada15d42c68591023a01dc0a6819104d20e6401581a7081e03bc03ccb9b00f22f02096c5250eb215d43bb857103ee173c2e88077029a09540ed812d0322053e2b6857504d208bc1a78820829b15b40d3887c826f0e3409b872514fd04de13d831e825f225c813897282571a24327822500e6031412d84cf07fd048e09b8fae82432844592896b076a2c7208bc059059900762dd86d10c8a17bc2dc801c822707f42da4109821210e432d401d803a0f3205ec45501da1092018c0bd00610406247839e806700cc5c384c48187040c01f80c3066a0ca41568d0481f30f4410740e98c8a03ec05084510cae0aa419586c1027a0e141af81128047008c11540cb8ae2163c4e140bf807611d205dc5e901672cec05985ef167902ce547827b1525029605382188137026c0e881d318d1026e61c81cf187902662e882e30d5902264a980b880f71c8401c405f814a1a8c24d40319ada36c42688dc0803b072c11d4009801229d413a836d00f6060459c840b164a20fc5b5801d05620af451a822502a6190447d401d801229d40ca827506da01ec0c0840b027a1bc432c8b39164a20fc22581090cb60edc018887301ca02ca004c00900f6104a004c13d0552112c00e809901420024094401d881604f4084805f0012087c1454009882a102c13f819500be00241e98088801309fc0c180bf1fa60074004819504fe060c32c8b3916d62c941d686f10896017c57482dd01361abc0018b6505de0b0a018cb25107e04f4154844b006204a45eb80e516721964059c3d905c900c65748b25107e00c408b80670e26078c51a8b6b16720f7c04d86af16c9026e0ca86f1027a107c1dc809b14ea0b0432d81088137107c0ca83b9164a20fc09e82a9089601ec1b6809b04d604a451a80e50572165a04dc6f1027a0284018809900ce042410d807681130d6c1df405f96d6065409e82a908960eec13a841f06da017c7d28089025e21cc05080e504de084415c8a3481130e041c78467027619642b7407b961a01ec053883e80f72c3411c813d055201ec53a826f01f6150c51a8643167217fc04484f916d501ee586807b164a08e409e82a901362ce47e5861f12b61a5451a87130cb203947df409b81ea022204cc09904ea0db204cc2b100f62c9409e82a9089609bc51a80ab107d0226111844b12a501ee225840b161a09d41b6807b0562022453a854304221bbc59c408984ea0db41378a3508162c340aa895b167101ee2058b0d00f629d40aa8b391f961a1c326826f04ea0db43848a3480f704f4084827506da102c5868543167208741ea873880c3247c48e85331245015e03086c0809f07540b9400d853a1f9a003c00d0346093405c800707e6117a003c24d017210540d186f5031a001c26d83a5077d001e12680b9082a068c0d080070036244c1878056800f0034126830f08be02e420584150806111c01b80b5012e0dd400386370d0a091c186815901421bd4423849106c609f425e8367045606740c685d50d32026402781c70dfe20b4098848501f20dac1b9835309f60ae40d88a3514020ebc2d54019851209f2006c24d0172111c0b48375000e00dc31b800d07ea105405a8097061a06840d1815901420c3c205845f06c60d9c00c807b094a0224276898916ca2ce4574891f069601641508cec811302840ac824d001a0c3c05c840b0346117c01b80b5012e0c341b1816900f6111c00384150342006402b847906ea18dc1fa85f1004e0ef41438e2280f711cc027c5ef06da0e243458242803304842f784a5159212744d48531091e159c286400d849a02e420a81a103460c0c37e824d006e11e41dd9027076e11240d1818d0576003400c80b903f20dd4003830f059216441f7868105d202240f4852b04fa05f43494019801a0eec81381a3031a0aec1268479090a0edc2248019024601841c7832b009e084a00cc18d0346067403d8523003101ee0d1824d009e01ec24f86a680f7093401b85d105520abc13e81770b6603a4248809b1661013e0d1824d006e00740a780bb093e1c143e64019849a00dc2e685d50a4e14ac353817707de08c426d827d16a20b8a006c3bb204e068c0c682bb049a00dc24283b70892013c195807b02ee003433c8421003200740a6814f0176164420583ef093e0e6c2c5812b0b6e098414d407b816602e403086a6809f0eec8138485033a068c126818d0576013c0f3840d00f6381a027c4790776112400080ef009e040419580e90266107c065827c857717042bb857f0576116c00d84d9077a176a074c3030a4e131422f80e905f60b2439843938baa0e4c4ae812f012e10f220cc01b0b75104e13c836c802f1a8c01d4007800e005a081c7350205103604080871b19100e0d082ba847708ec1b6417b8a3205ec28e43058816103207cc0f9120908b61828495165107ae24b80388157109c0558650822307d437d81ea819b25b40e480cd0d72044207cc8bd135e2b6c1168a5081330074056809901f10fc675d8da901b23bd20c9c19307c7068c22f42b5826a09e40c780a701de0c0415a431587e213c41f1831487e30fc427480c516310fc627384eb09d20f8e06284ae856b0ad44c78992826b04d446a88cd078f13c425243c39d36351406b8e4e83cf079c091869884fb)))) (q (q (q (ReplayFast.packedGroup 6 0x66a040c0bf1481015e00286d3027a0e4a007c005027a015c0078b590a79002e00581e480fb14cc203407989da04da038c2a302c2113c31b867d0006241c08d86ca8093124c290817b16ee0d84029404582f607040df8b7680870ebc09b402f85ea04da015c0050589002e05d800a802f0bdc0b283e8801709ec59c85e70165001601780050e7e01142c68197010a04fa002c00b008a0d1400b8341000a163c2c68571067a15b407582b5191e01e44b3855b1991001601780450016005c1a08005191e022c66440058ae201e42b6804500160d0419e80eb005e010c2c98591017200ac2c6883f0b1e11ac0c78049083a01c403e8004809315c403c856d008a002c1a0833d01d600bc02185930b1e16340c7846b0b2200ac05c883f009201f603e80a50c35012600287b2808701140cb800b00f2173c2b8856d0ba216342e6811f06820cf4075814f094900be0d48044801704dc03c80450086005c2e7858f0ba216342c885cd0b2606848138fa502c6225c005802f035207d404183570102080c0e18515073a116433382b701de012465340838b9a005c2e881f50b9e163c2c6811f179a2f545ed802d0952074c4bb407980f204c42f38591008a010c2c785930d46094457e88d31396289c05380e30c36191452b407d808a17f402281310086163c2b8856d0b1a0d0407582b501c604d203cc5910b9e17442c9808700f202842f381470252027400240798106011400b85cf0ba216442c9889704b201e403e4083810e01142c8859306820d142f380830172206c04a80048107005c2e685cf0b1e17442c98bd517be047c2ac8082800b011400b856d0aea001426f8098810f011400b858d0b220224046841d00e200ac5ea808717910236044808d008a005c2c785710ada16341a0833d068a03ac15a8c8f010e30c2044c591008a005c2e785d10b9a164c2438341204e068444b812f0bfa07d411f839d08d202040b8807d97aa01f4016408384a22d5203cc5910b2602e2022c017008a214c00b8b85008a022c5ca405f89ca0f1a022c079008a04dc02f804500f2138c04180170356163c2c8830b0b1a03bc0c380010cc6108a022c089008a081c1d28079000201da040c01701362ec45d381cd17590116065808900f200042718083002e15c42b685d10b1a16442e6857309ae020402281ed0bc2098c52d863d0839011604180790112138c2b6857109ae020400b85750ba2173402285190a2e178410a825d0cca0a52022c0170b1e163400d804507820ef408e40818b1a163c00b85710ba217340ff818503da146400d83c1010204766498c49039a31ea065c4791349022603c84e30106005c0d5407980f20cfc0444079828604dc08e8083002e163c2c685910196141c12e81ab03160ce403c40cb8292032c39f4149823a0e9435b85cd0412401436e887702a1032e2b6858d0332032a0a1c14316f2005c0438b84828716342c88148823b16342c8811d17360cfc0a1411d802e053419f811c82a316342c88423083e11e4038414d8b1a16440a1c423090a005c2e882e3029904b61b28b08811304b45cd408582a205b2041c08509c615c42b6858d01062e3c0c684dd16fe050c26684a48107138c044818d0286020a0a7cbdd099a2f420a1c5930b1e094423a4083802e16342528083190613346274085802e02140d1811c825b005c08ec083191d02262b8856d110102160d18b9a810315c42c685cd0bc214641de407980860dec02fc05f054a2e3a02fc325065a2e2a024c1370b9e163c2c885cd19922e6c1918ca906160c4419c802f05a1005e00b8001009206940d38078802f069c2c7858d0b22164c04281a5002e02e402f8bc901022dba00bc085034a04740448191002e050c0968821029d04b60d281910286021408e8089002e24b4096814f96e62dfc2c785710ada16340a78b8e828702140d2811d0112064400b858f0ae215b42c680811836050c0968be9184e053e26e84cd062a12920a1c5cf0ba22f2409480d710422fa2096c5cf0ba216442c9882102ad022600b85cf0ba216442e6859318622e6c09680db17f6047c4108088823b163441f85930b1e09444584089812a0222042c5710ada16342e682e104fa1e840a1808503ee0472042c1910ae215b426e858d02a612940c881a5029e12140aa808516fe13345c7415598b6133465641538b1a0b84351827c823b01dc43e822104aa1be4631811c825b03640d28b9a802f064400b85710ada406200bc1a7041a163c2c685910b9a164c00b84a5029a04b4077818f043e0ad41e081550486192431381b503b201440a984e507ba0bbc35f82330c59054e096801702a505562c9858f0b1a04b40c78017029a087c1e0815b02a716342c78b5301de103c2e4412d829a005c2e7858f0ba216342c885cd0b260b541708ca11862087c137812d032206941368c61173620fc12980db17f6047c04a896d0111053e2c68027077a334a0a6c58d154d005e5b8858f08ea15c40a685cd03ee095428483f709ce053c66983a70a8e0ea46648cb519820b9c0a986610cda0d441b78bc103b6005a0a9ccb519920c640cf8321138a182c654414f89ce06440b340178ae2173400b841a829b006c0138cd316e2163c0a685370a622d5402dc6a300b505362c680fc825b0674622411d8a4a1d64096811d032215d43bb85710a4a) (ReplayFast.packedGroup 6 0x6600180188233000c0b5411580060f02004c00300110446001873680c3000c0304107800620fa03dc00300f503ee001822c81e7000c1c140ed80060d5a075c003027103a6001831a8197000c0f940c980060912063c003051d030e00181bc817f000c4dd40bd80061afa05dc00309f502de00182ea816b000c1de40b380062c92056c003137d02ae0018ad28153000c50340a5800626ba04fc00315d102660018a0a812b000c4c4408f80062632046c00316d5022e0018aec810b000c5944081800628e203ec00314e901de00189ec80eb000c529406d80062772035c00314690196001892280c7000c00988050c0901760018a31081228d200dc00304f2006c10f8063025a18b402e860502b620fc053880d013604dc324864b01fa189c31f8be5117e152c138405d8006017441f4063800626244c285331319017600183bd0a5e203c24884ff025a09e400d805b0d76014a02dc003150605aa029c0030b79006e00189dd00fa0db2001c0031481001e1e7800a8007001c00d826f0005006e3708007800e0e4402d4007858e179c003801b0e8e16e42f78aa704de021451b838702b21c72003c0070db2016c3a385b90a4217bc5538053009209bc054843f146e256c00540538b7217bc55383131241001e2f786a3010a05643a38387146e1c7c32686d70832016c53b898b0d4602140b781590db21d1c2e0852100a60d245208313124202a4120800b000e0234575806b0266186202dc05b08e90116224804880770aa42288088807310d40054023816e002a007c2f1026d0016002844b00450016002841504f609bc0408005060a09e40078095007601d4219800b00ba114c07e831b01021814246822d026e0d2c0228b6b00720db4592822500c901161d7804480bb001401d80750866002c225821f0a7604f413781ef009209ec04083050c0a0254007813704f21bc41548195001223a434d805d01ca21cc094831d03be02b421e82ed0531017617980fd0bd20f9c1e58b28808b0bcc2f482c3165100ee09b827b027a09bc04086050552112c0078279043e14ec1588005060a20fc37882c1009a0bcc0978041012a2d441df819508de00ec022404d95ae294450380ab135d00ee0078095046e09e421e827b027a09bc040883f000a0c14154844b043e14ec020803a808b1c1c04581028077020409b83f102320454083807b01b2154c6d140058552112c09e821f0a76010413d826f04f2003c04a86f1000a04dc040830b04b220fc0648369009a0114088805d03be00ec5a883bf00ee0fc40ca8205077a107c2028125098e1a7c0478119022a041c2c380d909de018c04c403b8552112c13c813d04b20c2c13d80c90c0a20fc09b841f08ca065400483a509e6082c28386a4800b09bc05f813d04de0aa42258279043e00141a680450a76044401d8095008209ec007883f00da08dc49f870708f2257a036c27b0c0a20fc09e826f089609e401d8453012a003c005840f085a01b404f80a7076501b65848ad3025a01b204fc00b0552050413b860903d500ee225813d04f209bc10f8005069a011429d86f1032a003631781ab040a18f2002c00506820652002c197034206a4154844b027a087c29d804104f609bc0078095129a07c42fe8279064204f420784db0b6e001401d883f0c0a12941de800d00be0ad403d86bf1c5d0036006854901aa3b2201dc01b0bce00ec0068afd0d66234a002c0051035027629584490099026e0ad8242808b0abc02286a6813335cc37381b31aad025e54485e91515001600284a2812b0014124408d800a1b12044c0050389021e00286d280e3001416f4063800a0f5a027c00511e101360028fa68093001440a4045800a07a201bc0050bb100964ee822714f1007e002831680232dac53c89dd16ae26340088b68803b056c1254019824226fa008c48d01f619240da822702b6013c4d0400d9cfa398c7418e5d004a3a3a003c005092627540f0829f03ba0a340a583db0abd000e00181a10109000e002801f010a09e404085b9000e170424982c702de000c446840b07e616dc27f845e800700142dc8081010a003400382c7088e09e400f8011148205a4290881500a605bc391849313aa170409b840b000612e400e83cf06ba14fc00c877d006e027c15985b6806f102c05b847916fa179c06180ed113900660028723102a04dc0a58215088a180c26d80190b6e0efc061809f017a08d200ec52109260112008c30d0e81000e0018011029605ea003c5b90c5a111c042808102c205bc520801f0b720074003803d00061624026401d8816001404280811482111c25d881504f2006c0ac84bf0039003600f808504f202040248063006e0dd412380b5012e2904181847302b205a4340800d106e0072024c30307c5007e04080870a42007c042827901120234154809509721ef418482fd13aa113c33480ad00e2057c0798048812b020404383e3010902362dc827c81130014043844f024d021e13c8085003605642dc85e70bde0ec41c3871d146d007e0028085010216e4293801f0bce17bc402808714822d9c32e813b03723f5c53b81af060e3e941a140878606064a042ca410102021413c82a9018e114429385f50b72179c2f783b10c5a201419782011f023e0c1c38a770b0612842dd80e90da102163a280808107110c005404d809a)) (q (ReplayFast.packedGroup 6 0xb8421c802f0ba600c2019c48706fa0efa018c65b00de136a017c031034a09ec0c881a705760b6c137821f005e041c13c8087006e01a4223802901d603cc02d811080630b5421c81a70322000410f827904f600642d8865b13662a5c060887d0526009a017c449043a09ec30b802f0cc60b84243402f800209ec30b865b075606440d384da804f046c00883b101fa3f5c1c580c6803b0f2c0954001843e09ec00e8027006200bc01480011fad00be271813f089200bc03c837105fe08cc3508654800309ec074821f004e138c018801d006609ec13c8001006a171404380eb00b20de201ac21f004e138c018801d04f61ef409f821d003219dc17c80fd016a123c0b980c6806309ec10f8fd704f604fc1378175004e09e400e80010a4e148407e848f00620ec409f826f02ea00f409f852101fa123c05a85270ba6006438482250c92190c303863b078a14341a4803500720f2407f80aa806b14842e3803e806309e413d810700320db4329806b0e12089454186430c0e02cc01883c90281000600084e3027e09e400c8447082a01e41b6808d0b3e00bc290852701fa02d404f848f04de01ac38482250c92190c303863b078a143407f83490072050c32d402f843e025413c836d027e087400c80490f7a01f433b82f901fa02d42478172804f007413d821d005e111c0138047006a02d2023c27b020e00640d382e1034a3a3c6e08f0101b2102c1cc8ec8806b1704290804e804f009c54d83a70b821484038402f803a00bc290849308ed00be00e802f0b8e15fc23b402f84f602d4013821f01fa04fc00e8029005e00d47eb803f827e03f424780b5003205cc063813f01fa123c05a8019053a09bc195817501d2046438482250c92190c303863b0a1a03fc1a481390282050c065804b0cb500f62f48080806b123c014821f041a09e413d80190d863f5c0b980c7053a0cac01885e90aba022c1d68043032a141405c8e8e8063087c13d8fd704f2002404f837900d20164075402f8c8a00bc00c85e90e1209bc035402f80321c241378080805309ec133401d84f604fc10f820d04f2046c01483b1043e09e413d8019003a00bc324809b1fad00be3138a990bd2030a014c733023604fc00c8029005e04540c782ab00be056c04d80f7017a192417783bb036a18ec0ec80510e520e5c36d80fc805f00641d8811b1fae056c403809a803b023c00e808c8053046c0778029005e194a014c11b07621bac7eb4019806a09e400c80b0803704d401c401981421b04002844b027a006424383fb055204a407280350062021c00d838f081e104401483bf1282002408383a504de0334105813f00f200fc0d385070e020c4c07a80fd016a17a424783f1011618c41f0839e806317ec023401b84de0284360844b027a00642438005010e0e3c4ab8029006a006c006c44b027a121c37882d504f6003420f401b8896028400286c1005204f4154812916420064243895707f600d4171827b0322069c083841f007e006c2bc84c1023600c401e80d51a8a12a469d403d9a2612a468e40318142036c06b83c309523a5a00dc44b027a006424383b9020e028401f821d0d8200141fd80350d8e0df409f82b5006211b406d80d700363a9a00cc0a1027a112c1548129000a1b0401a827904de0064171810904f606940d383a308ca107c01e834700ae2e1a00cc2b104f2028409e844b055204a400286c1006a184c4b6827b020e01940148479020600642078067014e194a033c36d0086029200cc0a10c2609ec08380050d820ac40328479006a107c0148279170e0d1c2828501023604fc32980a7015a0db405f8122800700a415882790596000c03382050dca06ac27185050a02046c09f801909160fe43294065814209ec0838279000a00d4076813d08960aa409480e500760cac031811b0762056c053863900e900f62e0899f0b52085c1a1845d0a1603f201ac035082e041c13c813d00c900d6205826f01a6028c20b80a1020e105413c803500ca00f422384870af616040038585078a105c08386c105520014004813b0252225c1c78957077e0f4c1d280b7007e135c26080ee816f03940d381990a761384148813f0a0e1df42f480fd016a040404540a38816208c0508417020e11e420a80350146040c05b83c3029a04dc6a340b781b6035468e81371a3d028e20a80a1006a00f42c28417020e11e413c81a1112e1b0405b81a90982028c08d80d502923ae476281371d81028e260811b02923bf477981371df500d60508417020e105413c8035112e1b0403240358142105c083827901461b0401a833b01aa0b6201ac035000a111c02b806680cb019405b40a3882e041c0aa80a3082e0de20aac27906a901962f4806d01460192012c5e900da009416b415382b63f5a07bc09b0ed60f72023c975008d020e0a380830e5e03dc0054151800e00e209bc323026d053e1938136829b0cc409b414b866604da0a4c4f3026d002e21d800a828f0d64005414388c6002a0a0c461001503d607a800a827310fc005413587aa002a099c5c3001504b61268678824f001414540f985fa03e2037c06f03750496180813709c613cc371811a82430d241bb40998c62026415c8074823f0bcc09b4077844e089403b404d891a19ea001c00300990476001812c8237000c302401180060042012c0030049) (ReplayFast.packedGroup 6 0x1401d80010a76065413786f104f2006400682bf0c7a05242f4806d011e022c08f86ea801b002408d853b032a0aa409e844b03de1c041df8113040a18bc1a080330e16009409f40038002001c0ca826f055204f4002827904f60064004800300c60eec097834d065e17a40084003800e09ec00480fd000214ec0ca82a9027a112c02086f100060afc802863d024e039407a800d083e082c09f80b50bd2022c3878630801b000c000853b001a049c14880f101ea001c0ca83a104f60014007800901fa09bc154813d0896010437882790032102c07c86cb01d20d2c2f4808f017606240108e32801b000c3788001058214ea001c27b000e0004137853b032a0aa409e844b000a041c13c81ef077e10541a0840f001a000c353400f84de14ec08d852d0026021c0f78b5102fd002e13d8378800b002c13d800506f1002e13c827b0762006400587090069002e00a827b001e1abc07e844704f20ec415380070002041c00c86490c86192c31d864f0c56002c06385c5059e046c015834b003e093c15882bd00ba102c11280368057001c00c802301ca08a2005c64b0c56190c2ff800b0046039410883370215005613d82790762000400a827904f60ec400c802a801f09e413d83b100020064007802f00571c2411e803f005609bc054403f84f20ec41378076805f09e41d880158c9618ac32185ff054e0064074809d005604cc00580c6801f09bc13d8279076200640078643007d003e13d8107000209e41d882a7003200fc32580150c7e04cc09c82cf023600bc32985690e5a003c2078052807f1c2408c40158c4a17fc153864b0c56002c06380150236017c017401587ca005413281ad01fa02d4288402f8c9618fc1f48652803f0a9c1718131021e042c02880e500fe0a0c14b811b009a03f2005c0e1066e3f3a003c27b04f20ec413d802f01d209ec13c8107000209bc0038119044a00141538019003e03f401f81330272050c0a082cf01f6046c24687090c92190c325863b0c9e181c31583c5006e0de415882e302ba04c408580e5001606dc1a480c70502278201fc27b04de046400c870904f6041c003827904de046400f80fd0696001411282a708a6006432486430c761a4432781fb085e10ac0728565178e14340d68061023a015406382970562102c01b401f80321abc00f81390e12192c31f86530792003c1f487830235005e0ad876d0135001e13d8279076209ec017803f01d20de413d8017007e041c000826f005e046400c87090c861b7c00380430de60ac47eb864f044a23ec3488059009e09ec13c85210be6012422380ea809f0ac422980fd129a015c03340438e12192c315813101d23f5c3a78378806f00dc47d8084800f006438486490c66190c13780e91fae0de406380590d1e1f5409c814101ca013c046808500b6194c20a800700860484005403f802e00bc137800104f6041c01f8119044a14ec189894d01fa0ac422980190e12190c36f86910c9e015c0458067810a05040fd80658816194a02bc5a30bca17a412b80b5016605e424884ff012100fe29d82b10032024c08c401784f209ec1d8803f056209e413d811b005e09bc083801901d23f5c0ad809b0c92192c313863f002e194c20a811f0dd60524046806b081600da01fc03f04f209ec08d802f0002006429d86f302620ec40748fd706f2045c04d403f84f6046c017826f000209e400c8057007e0194218806c80cb011c324864b01d23f5c1bc80c7036a18ac02c81d70502043201fc27b04f20004137802f00ae066c08d80190762011c01f86490c9603a47eb8379018e06d4315805903ae056c073810f020a0504032813100d22e2433c82d280cb3f5c1bc80e900b2041c0348647005a072433c8de11c16154403d4057803214ec158812701ca0ec401fc211018d00be000827904f6006401782a9000a00ec031853b12ea0cbc013402f84f609bc08c802f04f609bc00082790032015c153802b076200fc02382e30c9604c41bc8545018d015e13c827b005e09bc229801900ae01141d880470c8617fc00c8379018e1a0c07383c90796402c329840b0109015e13c827b076209ec29180fd0a4e046c24682790baa00bc00081070032089438481530c861e4c018808d0b46015c303840b00bf0f243294031829215542ab8301077602e4737402f84f609bc229800104f2041c0998141013a03ec01785d50a4e148c08d80fd006201b4047808d010202ec042822504be26843188301029100c607e8133013a05041d8803100af123400c803705620b8c098847d0e12015c32485df069220c202bc70902a6192c1bc87bb0c56043c1778620806f17a41d88093016500be137814102660274229827904f6006402280370762046408380470c86015c027802e80af041c02386430d1203ec05d808504be194c18080070106100424c80c8809f193c27b804b8bd202ca01bc04b008a09ec13c8133089200dc04e8141003211e40278395083e0bfc013404f808a09e400c8fb1004d012e13d826f0266011404e814108a600641a4814704ce03f407d80470c92190c31d85ff0d123f5c06381af0096144c05d83fd0109012e07e85e91fae0a14035404780ee08f201fc449013a007c4a6817e807b3f5c02c80e8806b09bc08c400f801e0faa018c5e900d500be2f4807c800300040c881a705aa))) (q (q (ReplayFast.packedGroup 4 0x74293811b091a054c00b824f006202342ee8f15025a3a1a008c00504f6000c00680fd000e09e400c826f02321c247eb800b0892004c321822500020d2400e85270236123400b8031011a168c30383c500720f2c008401d81fa09e400c81190e123f5c32185ff044a006e0228027018e1a04337867501320bbc0a2401380321c2432180fd027e123c39d83c50c9218ec05a850d069200e4039801187920194029400d84f209ec1d8801104de1124044829d0006002c002827b000e041c00c804700ee1924321864b0c4e193c344860d0232003407d8013027e1264029872d018a23ec04c83010d02046c06f81531fae031c15c808d024a16b4256814f1011004e0098052801b00642248089053a102c00681470035004e0ba864f00ee1cb447d8099003a051c0a8401184de09ec008811904f6001400180690052002c00c87090c9618ac074803d021e09e413d81070006006438486490c660eb400580070faa03ac016837701ca102c20a86cd0046409c2148cf101b237b2008c27b04f20ec4003801304de102c13d81070006002c00881310232005608380dd017603140254013800a000c13d800b00d209e401e80ea802309bc13c8487088e04e41d88009001f1c6408c400d808e0026329864b0c7e033a001c00704f6000c00483130236) (ReplayFast.packedGroup 3 0x2002c4b3000709ec000c62d154e00a413d800d000203f4001800b000a001c083826f0012003c13d80010006002c13c8005000e0064325862b007a03440084009801e03a41a5864b0c5619243198019007a0ddc08783ad0262121c22380088023008c03480ea800309ec13c83b1000e112413d800d01fa000c0058279000a006413781190e12089432185ff00263f5c00d8001000a09ec0838003001a03f4003801904de04643848fd700161124325860d044a149c1bf811b090e123400b856302620054071840f02950006008800504f6000c00680fd000e09e400c826f02321c24324863b1fae002c22480130002)) (q (ReplayFast.packedGroup 2 0x3a008c5ed001b001c00880010019004600385f7000228da003c225000e0024002872d0021001e00480050e12192c31f88bf000e17dc2be4009801217aa008c011000f001c2f5400f8bd2003a001c003015d000613980008023000c04b400f800627ea006c00313f9002e00183ec8013105c00040078822) (ReplayFast.packedGroup 0 0xc13c80090016000405380048003000413c800a800300040068011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26525 : (runProg 6 (evenMask 217) (s26525,get4 s26525 0) p26525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h64 h76 h79 h84 h92 h99 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s26525 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),Z5452,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2214 u44 44),Z6240,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3324,Z6937,Z3324,Z3324⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4718 u127 127),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1461,Z5606,Z1461,Z1461⟩,⟨(R u108 Z2493 108),Z6504,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3710,(R Z7155 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z652,(R Z4990 u127 127),Z652,Z652⟩,⟨Z1752,(R Z5780 u120 120),Z1752,Z1752⟩,⟨(R u84 Z2702 84),Z6739,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R Z4010 u76 76),Z7488,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5306 u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1954,Z5980,Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6830,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5495,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6308,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3443,Z7029,Z3443,Z3443⟩⟩,⟨⟨Z440,(R Z4773 u76 76),Z440,Z440⟩,⟨(R u126 Z1535 126),(R Z5647 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2551 121),Z6594,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3757,Z7197,Z3757,Z3757⟩⟩,⟨⟨Z692,(R (R Z5055 u120 120) u127 127),Z692,Z692⟩,⟨Z1818,(R Z5810 u127 127),Z1818,Z1818⟩,⟨(R u126 Z2803 126),Z6758,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4044 u76 76),Z7607,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5349 u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2007 71),Z6036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6857,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4354⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4612 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5513,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6368,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z7059,Z3545,Z3545⟩⟩,⟨⟨Z493,(R (R Z4865 u76 76) u120 120),Z493,Z493⟩,⟨Z1590,(R Z5699 u120 120),Z1590,Z1590⟩,⟨Z2610,Z6666,Z2610,Z2610⟩,⟨Z3823,(R Z7276 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5227,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u108 Z1862 108),(R Z5849 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6782,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z4116,(R Z7717 u99 99),Z4116,Z4116⟩⟩,⟨⟨Z1070,(R Z5394 u120 120),Z1070,Z1070⟩,⟨(R (R Z2080 u72 72) u120 120),Z6094,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6883,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4408⟩⟩,⟨⟨⟨Z293,Z4674,Z293,Z293⟩,⟨(R u92 Z1374 92),Z5562,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2428,Z6442,Z2428,Z2428⟩,⟨Z3644,Z7102,Z3644,Z3644⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4903 u76 76) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1649 92),(R Z5746 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2665 u99 99),Z6718,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3881,Z7418,Z3881,Z3881⟩⟩,⟨⟨(R u84 Z894 84),Z5266,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1919,(R (R Z5867 u120 120) u127 127),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6806,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4236,(R Z7821 u99 99),Z4236,Z4236⟩⟩,⟨⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z2145,Z6162,Z2145,Z2145⟩,⟨(R u64 Z3221 64),Z6903,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4518,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R Z5463 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u99 99),Z6260,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3331,Z6950,Z3331,Z3331⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z4726 u120 120) u127 127),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5622 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,Z6514,Z2507,Z2507⟩,⟨Z3716,Z7164,Z3716,Z3716⟩⟩,⟨⟨Z663,(R Z5018 u120 120),Z663,Z663⟩,⟨Z1758,Z5784,Z1758,Z1758⟩,⟨Z2719,Z6745,Z2719,Z2719⟩,⟨(R Z4020 u76 76),Z7511,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5310 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z6834,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),Z5499,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6324 u99 99),Z2310,Z2310⟩,⟨Z3454,Z7041,Z3454,Z3454⟩⟩,⟨⟨Z459,(R Z4793 u76 76),Z459,Z459⟩,⟨(R u126 Z1542 126),(R (R Z5651 u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,⟨Z3776,Z7203,Z3776,Z3776⟩⟩,⟨⟨Z701,(R Z5205 u120 120),Z701,Z701⟩,⟨Z1824,(R Z5816 u127 127),Z1824,Z1824⟩,⟨(R u126 Z2816 126),Z6764,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4058,Z7622,Z4058,Z4058⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5361,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u71 Z2019 71),Z6048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6862,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4620 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 Z1325 92),(R Z5518 u120 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,Z7070,Z3568,Z3568⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4881 u76 76),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5703,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2619,Z6682,Z2619,Z2619⟩,⟨Z3837,Z7292,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z823 1),Z5235,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R Z2877 u127 127),Z6787,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4196,(R Z7777 u99 99),Z4196,Z4196⟩⟩,⟨⟨Z1075,Z5406,Z1075,Z1075⟩,⟨(R u57 Z2089 57),Z6110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4688,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨(R Z2449 u79 79),Z6450,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3651,Z7113,Z3651,Z3651⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4946,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5750 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6723,Z2669,Z2669⟩,⟨(R Z3984 u76 76),Z7439,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u84 Z903 84),Z5281,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1923,(R Z5871 u127 127),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z6812,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4252 u127 127),(R Z7830 u99 99),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨Z1121,Z5427,Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),Z6174,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6911,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4532,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,Z5479,Z1197,Z1197⟩,⟨(R u108 Z2274 108),Z6276,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,Z6973,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R Z4734 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z5630,Z1487,Z1487⟩,⟨(R u121 Z2535 121),Z6528,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,Z7173,Z3733,Z3733⟩⟩,⟨⟨Z679,Z5034,Z679,Z679⟩,⟨Z1762,(R Z5788 u127 127),Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),Z6749,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4028 u76 76),(R Z7547 u99 99),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z5323,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1968,(R Z6004 u99 99),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6848,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4592,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),Z5504,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6342,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7046 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z484,(R Z4805 u76 76),Z484,Z484⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6642 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3783,Z7243,Z3783,Z3783⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨Z1831,(R Z5831 u127 127),Z1831,Z1831⟩,⟨Z2826,Z6771,Z2826,Z2826⟩,⟨Z4072,Z7662,Z4072,Z4072⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5372 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨(R u121 Z3058 121),(R Z6867 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4376⟩⟩,⟨⟨⟨Z247,(R Z4646 u127 127),Z247,Z247⟩,⟨Z1341,Z5540,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R Z7075 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z543 u76 76),(R Z4892 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u64 Z1615 64),(R Z5707 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,⟨Z3859,Z7298,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z849 65),(R Z5244 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5859 u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u64 Z2887 64),Z6792,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z4216,(R Z7798 u99 99),Z4216,Z4216⟩⟩,⟨⟨Z1082,(R Z5411 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6892,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4436⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4700 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1427 92),Z5582,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2454,(R Z6468 u99 99),Z2454,Z2454⟩,⟨Z3666,(R Z7138 u99 99),Z3666,Z3666⟩⟩,⟨⟨Z631,Z4952,Z631,Z631⟩,⟨Z1723,(R Z5765 u120 120),Z1723,Z1723⟩,⟨Z2677,Z6728,Z2677,Z2677⟩,⟨(R Z3992 u76 76),Z7465,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z908,(R Z5291 u127 127),Z908,Z908⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6818,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4266⟩,⟨⟨Z1126,Z5432,Z1126,Z1126⟩,⟨(R u108 Z2173 108),Z6192,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6918,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4544 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1209 84),Z5486,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2282 108),Z6296,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3432,Z7007,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4748 u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,Z5639,Z1498,Z1498⟩,⟨(R u121 Z2544 121),(R Z6576 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3739,Z7191,Z3739,Z3739⟩⟩,⟨⟨Z686,(R Z5048 u120 120),Z686,Z686⟩,⟨(R (R Z1787 u3 3) u39 39),Z5802,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2767,Z6753,Z2767,Z2767⟩,⟨(R Z4036 u76 76),Z7572,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5337 u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6853,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4600,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1288,(R Z5508 u127 127),Z1288,Z1288⟩,⟨Z2345,Z6354,Z2345,Z2345⟩,⟨Z3519,Z7053,Z3519,Z3519⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4837 u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1566,(R Z5695 u120 120),Z1566,Z1566⟩,⟨Z2602,(R Z6650 u99 99),Z2602,Z2602⟩,⟨Z3801,Z7270,Z3801,Z3801⟩⟩,⟨⟨(R u8 Z776 8),(R Z5221 u127 127),(R u8 Z776 8),(R u8 Z776 8)⟩,⟨(R u108 Z1855 108),(R Z5835 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2848 u23 23) u39 39),Z6776,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4094,Z7680,Z4094,Z4094⟩⟩,⟨⟨Z1054,(R Z5381 u127 127),Z1054,Z1054⟩,⟨Z2061,(R Z6076 u99 99),Z2061,Z2061⟩,⟨Z3071,Z6875,Z3071,Z3071⟩,Z4392⟩⟩,⟨⟨⟨Z267,(R Z4662 u120 120),Z267,Z267⟩,⟨(R Z1364 u28 28),Z5557,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z6428,Z2413,Z2413⟩,⟨Z3593,Z7083,Z3593,Z3593⟩⟩,⟨⟨Z551,(R Z4899 u76 76),Z551,Z551⟩,⟨Z1640,(R Z5724 u127 127),Z1640,Z1640⟩,⟨Z2661,Z6714,Z2661,Z2661⟩,⟨Z3866,Z7309,Z3866,Z3866⟩⟩,⟨⟨Z864,Z5259,Z864,Z864⟩,⟨Z1905,(R Z5863 u120 120),Z1905,Z1905⟩,⟨Z2897,(R Z6799 u99 99),Z2897,Z2897⟩,⟨Z4228,Z7806,Z4228,Z4228⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5415 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6136,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6899,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4456⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4708 u127 127),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5586 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 Z2485 108),Z6488,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3674,(R Z7145 u99 99),Z3674,Z3674⟩⟩,⟨⟨(R Z647 u79 79),Z4966,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1743,(R Z5776 u120 120),Z1743,Z1743⟩,⟨(R Z2689 u20 20),Z6733,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4000 u76 76),(R Z7471 u99 99),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z917,(R Z5302 u127 127),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z5970,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6824,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4278⟩,⟨⟨(R u71 Z1161 71),Z5439,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6923,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4508,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1171 71),(R Z5453 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2216 108),Z6244,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3325,(R Z6939 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4720 u127 127),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1464,(R Z5614 u120 120),Z1464,Z1464⟩,⟨Z2495,(R Z6506 u99 99),Z2495,Z2495⟩,⟨Z3712,(R Z7156 u99 99),Z3712,Z3712⟩⟩,⟨⟨Z653,(R Z5009 u120 120),Z653,Z653⟩,⟨Z1755,Z5781,Z1755,Z1755⟩,⟨(R u84 Z2707 84),Z6740,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4012 u76 76),Z7489,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5307 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,Z5984,Z1956,Z1956⟩,⟨(R u121 Z2960 121),Z6831,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R Z5496 u120 120),Z1235,Z1235⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6316,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3446,Z7036,Z3446,Z3446⟩⟩,⟨⟨Z452,(R Z4774 u76 76),Z452,Z452⟩,⟨(R u126 Z1536 126),Z5648,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2556,Z6596,Z2556,Z2556⟩,⟨Z3760,Z7199,Z3760,Z3760⟩⟩,⟨⟨Z695,(R Z5056 u127 127),Z695,Z695⟩,⟨Z1819,Z5812,Z1819,Z1819⟩,⟨(R u126 Z2806 126),Z6759,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7612 u99 99),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R Z5351 u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u71 Z2012 71),Z6040,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z6858,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4356⟩⟩,⟨⟨⟨Z141,Z4614,Z141,Z141⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5514,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z6380,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3563,(R Z7061 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z497,(R Z4866 u76 76),Z497,Z497⟩,⟨(R Z1600 u79 79),Z5700,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2611,Z6668,Z2611,Z2611⟩,⟨Z3827,Z7278,Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5231,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1863,(R Z5850 u120 120),Z1863,Z1863⟩,⟨(R Z2874 u120 120),Z6784,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4118 u127 127),Z7724,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨Z1072,Z5395,Z1072,Z1072⟩,⟨(R (R Z2081 u72 72) u120 120),Z6096,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4676,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u92 Z1375 92),(R Z5565 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2429,Z6444,Z2429,Z2429⟩,⟨Z3645,Z7105,Z3645,Z3645⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4921,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1656 u128 128),(R Z5747 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,⟨(R Z3974 u76 76),Z7421,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z897,(R Z5267 u127 127),Z897,Z897⟩,⟨Z1920,(R Z5868 u127 127),Z1920,Z1920⟩,⟨(R u57 Z2941 57),Z6807,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4240,(R Z7822 u99 99),Z4240,Z4240⟩⟩,⟨⟨Z1116,Z5421,Z1116,Z1116⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6164,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6905,Z3231,Z3231⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1177,Z5471,Z1177,Z1177⟩,⟨(R u108 Z2269 108),Z6264,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3333,Z6958,Z3333,Z3333⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z4728 u120 120) u127 127),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6516,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,Z7165,Z3718,Z3718⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5019,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1759,(R Z5785 u127 127),Z1759,Z1759⟩,⟨Z2735,Z6746,Z2735,Z2735⟩,⟨(R Z4022 u76 76),Z7513,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z969,(R (R Z5311 u120 120) u127 127),Z969,Z969⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨(R u121 Z2964 121),Z6836,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1254 57),(R Z5500 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6328,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩,⟨⟨Z461,(R (R Z4796 u76 76) u120 120),Z461,Z461⟩,⟨(R u126 Z1544 126),(R Z5652 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6632 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3778,Z7204,Z3778,Z3778⟩⟩,⟨⟨Z702,Z5206,Z702,Z702⟩,⟨Z1825,(R Z5822 u127 127),Z1825,Z1825⟩,⟨(R u126 Z2818 126),Z6767,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4060,Z7634,Z4060,Z4060⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5362 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2023 71),Z6052,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z6863 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4624,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1326 92),(R Z5520 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u126 Z2390 126),Z6400,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,Z7071,Z3569,Z3569⟩⟩,⟨⟨Z535,(R (R Z4882 u76 76) u127 127),Z535,Z535⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5704 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2620,Z6684,Z2620,Z2620⟩,⟨Z3840,Z7293,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z843 65),Z5236,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5854 u120 120),Z1879,Z1879⟩,⟨(R u64 Z2883 64),Z6788,(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z4200,(R Z7780 u99 99),Z4200,Z4200⟩⟩,⟨⟨Z1076,(R Z5407 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4422⟩⟩,⟨⟨⟨Z298,Z4694,Z298,Z298⟩,⟨(R u92 Z1421 92),(R Z5578 u120 120),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6452,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3656,Z7119,Z3656,Z3656⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4949 u120 120),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1704 65),(R (R Z5751 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z6724 u99 99),Z2671,Z2671⟩,⟨(R Z3986 u76 76),Z7442,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨(R u84 Z904 84),Z5283,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R (R Z5872 u120 120) u127 127),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4256,Z7842,Z4256,Z4256⟩⟩,⟨⟨Z1123,(R Z5428 u120 120),Z1123,Z1123⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6176,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6912,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1198 8),(R Z5480 u127 127),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u108 Z2276 108),Z6284,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3422,Z6981,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R Z4736 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z5631 u127 127),Z1495,Z1495⟩,⟨(R u121 Z2538 121),Z6530,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3735,Z7176,Z3735,Z3735⟩⟩,⟨⟨Z680,(R Z5035 u127 127),Z680,Z680⟩,⟨Z1763,(R Z5793 u120 120),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z6750,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4030 u76 76),(R Z7550 u99 99),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5324 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5505 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6344,Z2336,Z2336⟩,⟨Z3503,Z7047,Z3503,Z3503⟩⟩,⟨⟨Z485,(R Z4818 u76 76),Z485,Z485⟩,⟨Z1554,Z5685,Z1554,Z1554⟩,⟨Z2587,(R Z6644 u99 99),Z2587,Z2587⟩,⟨Z3789,(R Z7265 u99 99),Z3789,Z3789⟩⟩,⟨⟨Z770,Z5218,Z770,Z770⟩,⟨Z1834,(R Z5832 u120 120),Z1834,Z1834⟩,⟨Z2827,(R Z6772 u99 99),Z2827,Z2827⟩,⟨Z4082,(R Z7668 u99 99),Z4082,Z4082⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5376,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u8 Z2049 8),Z6060,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u121 Z3059 121),(R Z6868 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4384⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4648 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3578,Z7077,Z3578,Z3578⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4893 u76 76) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u92 Z1633 92),Z5715,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2633,Z6710,Z2633,Z2633⟩,⟨Z3861,(R Z7300 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R Z5246 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5860 u120 120),Z1899,Z1899⟩,⟨Z2888,Z6794,Z2888,Z2888⟩,⟨Z4218,(R Z7800 u99 99),Z4218,Z4218⟩⟩,⟨⟨Z1088,(R Z5412 u120 120),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6122,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6893,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5583 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3668,Z7140,Z3668,Z3668⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨Z1724,Z5766,Z1724,Z1724⟩,⟨Z2678,Z6729,Z2678,Z2678⟩,⟨(R Z3994 u76 76),Z7466,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩,⟨⟨Z909,Z5299,Z909,Z909⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u121 Z2952 121),Z6821,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4268⟩,⟨⟨Z1127,Z5433,Z1127,Z1127⟩,⟨(R u108 Z2177 108),Z6200,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6919,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1210,(R Z5487 u127 127),Z1210,Z1210⟩,⟨(R u108 Z2285 108),Z6298,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3433,Z7011,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z422 65),(R Z4749 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,Z5643,Z1499,Z1499⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7194,Z3754,Z3754⟩⟩,⟨⟨Z687,(R Z5051 u120 120),Z687,Z687⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5804 u120 120),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2769,Z6755,Z2769,Z2769⟩,⟨(R (R Z4038 u76 76) u120 120),Z7577,(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨(R u84 Z1006 84),Z5338,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨(R u57 Z3021 57),Z6854,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5509,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2346,Z6356,Z2346,Z2346⟩,⟨Z3521,Z7054,Z3521,Z3521⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4856 u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5696,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2605,(R Z6652 u99 99),Z2605,Z2605⟩,⟨Z3805,Z7271,Z3805,Z3805⟩⟩,⟨⟨Z777,Z5222,Z777,Z777⟩,⟨Z1857,(R (R Z5836 u120 120) u127 127),Z1857,Z1857⟩,⟨Z2863,Z6779,Z2863,Z2863⟩,⟨Z4102,(R Z7705 u99 99),Z4102,Z4102⟩⟩,⟨⟨Z1058,Z5382,Z1058,Z1058⟩,⟨Z2067,Z6080,Z2067,Z2067⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),Z6876,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩,Z4396⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4664 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1365 u28 28),Z5559,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6430,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3609,Z7090,Z3609,Z3609⟩⟩,⟨⟨Z557,(R (R Z4900 u76 76) u127 127),Z557,Z557⟩,⟨(R u92 Z1643 92),Z5730,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2662 u99 99),Z6715,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3868,Z7320,Z3868,Z3868⟩⟩,⟨⟨Z882,Z5260,Z882,Z882⟩,⟨Z1908,Z5864,Z1908,Z1908⟩,⟨(R u64 Z2898 64),Z6800,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z4230,Z7809,Z4230,Z4230⟩⟩,⟨⟨Z1105,(R (R Z5416 u120 120) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3217 64),Z6900,(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4712 u120 120),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5590,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2487 108),Z6490,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3675,Z7147,Z3675,Z3675⟩⟩,⟨⟨(R Z649 u79 79),Z4971,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2694,Z6735,Z2694,Z2694⟩,⟨(R Z4002 u76 76),(R Z7472 u99 99),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5303,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5972,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6826,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4284⟩,⟨⟨(R u71 Z1163 71),(R Z5440 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z6226,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z6925 u99 99),Z3318,Z3318⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4510 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),(R Z5461 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2221 108),Z6248,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z6941,Z3326,Z3326⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4722 u120 120),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5615,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),(R Z6508 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3713,(R Z7157 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨Z1756,(R Z5782 u127 127),Z1756,Z1756⟩,⟨(R u84 Z2708 84),(R Z6741 u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R Z4014 u76 76),Z7501,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R u84 Z948 84),Z5308,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z6832 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1239 57),Z5497,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6320,Z2295,Z2295⟩,⟨Z3447,Z7037,Z3447,Z3447⟩⟩,⟨⟨Z453,(R (R Z4781 u76 76) u120 120),Z453,Z453⟩,⟨(R u126 Z1539 126),(R Z5649 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,⟨Z3763,Z7200,Z3763,Z3763⟩⟩,⟨⟨Z699,Z5197,Z699,Z699⟩,⟨Z1821,(R Z5814 u120 120),Z1821,Z1821⟩,⟨(R u126 Z2807 126),Z6761,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4048 u76 76) u127 127),(R Z7613 u99 99),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z5355,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2013 71),Z6044,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z6860,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4616,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u92 Z1317 92),Z5516,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2384 126),Z6394,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3564,Z7063,Z3564,Z3564⟩⟩,⟨⟨Z503,(R (R Z4867 u76 76) u127 127),Z503,Z503⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5701 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2612,Z6672,Z2612,Z2612⟩,⟨Z3830,Z7285,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),(R Z5232 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1864 108),(R (R Z5851 u120 120) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6785,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R Z4120 u127 127),Z7725,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z1073,Z5403,Z1073,Z1073⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4414⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4684 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1378,Z5568,Z1378,Z1378⟩,⟨Z2432,Z6446,Z2432,Z2432⟩,⟨Z3647,Z7107,Z3647,Z3647⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6720,Z2667,Z2667⟩,⟨(R Z3976 u76 76),Z7436,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z899,Z5275,Z899,Z899⟩,⟨Z1921,(R Z5869 u120 120),Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4246,(R Z7824 u99 99),Z4246,Z4246⟩⟩,⟨⟨Z1118,Z5423,Z1118,Z1118⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6168,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z6906,(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z5472 u127 127),Z1182,Z1182⟩,⟨(R u108 Z2271 108),(R Z6268 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z4730 u127 127),Z387,Z387⟩,⟨Z1481,Z5625,Z1481,Z1481⟩,⟨(R u57 Z2512 57),Z6524,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z7170,Z3719,Z3719⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5020 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1760,(R Z5786 u120 120),Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),Z6747,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4024 u76 76),Z7521,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5312 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1963,Z6000,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6837,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4586 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),(R Z5502 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6332,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,Z7044,Z3498,Z3498⟩⟩,⟨⟨Z473,(R Z4797 u76 76),Z473,Z473⟩,⟨(R u126 Z1545 126),(R Z5660 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6634 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3780,Z7227,Z3780,Z3780⟩⟩,⟨⟨Z703,Z5211,Z703,Z703⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R Z2821 u120 120),Z6768,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z4062,Z7642,Z4062,Z4062⟩⟩,⟨⟨Z1023,(R Z5370 u120 120),Z1023,Z1023⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R Z6864 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4642,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1328 92),(R Z5531 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u126 Z2391 126),Z6404,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,Z7073,Z3570,Z3570⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4889 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1606,(R Z5705 u120 120),Z1606,Z1606⟩,⟨Z2623,Z6688,Z2623,Z2623⟩,⟨Z3854,Z7295,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z845 65),Z5239,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5855,Z1888,Z1888⟩,⟨Z2884,Z6790,Z2884,Z2884⟩,⟨Z4204,Z7789,Z4204,Z4204⟩⟩,⟨⟨Z1077,(R Z5409 u120 120),Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z6114,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6889,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4696,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5580 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6460,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3663,(R Z7121 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4950,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R Z1706 u99 99),(R Z5752 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2672,Z6725,Z2672,Z2672⟩,⟨(R Z3988 u76 76),(R Z7461 u99 99),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u84 Z905 84),Z5286,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6816,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4260,Z7852,Z4260,Z4260⟩⟩,⟨⟨Z1124,Z5429,Z1124,Z1124⟩,⟨(R u108 Z2164 108),Z6180,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6914,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1202 8),Z5484,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u108 Z2279 108),Z6288,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3427,Z6983,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R Z4737 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,(R Z5635 u120 120),Z1496,Z1496⟩,⟨(R u121 Z2541 121),Z6532,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,Z7179,Z3737,Z3737⟩⟩,⟨⟨Z681,(R Z5044 u120 120),Z681,Z681⟩,⟨Z1764,Z5794,Z1764,Z1764⟩,⟨Z2761,Z6751,Z2761,Z2761⟩,⟨(R Z4032 u76 76),Z7554,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u84 Z1003 84),Z5325,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z3018,Z6850,Z3018,Z3018⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1279 121),(R Z5506 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3505,Z7048,Z3505,Z3505⟩⟩,⟨⟨(R Z487 u76 76),(R Z4824 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1557,(R Z5686 u127 127),Z1557,Z1557⟩,⟨Z2589,(R Z6646 u99 99),Z2589,Z2589⟩,⟨Z3799,Z7266,Z3799,Z3799⟩⟩,⟨⟨Z774,(R Z5219 u120 120),Z774,Z774⟩,⟨Z1837,Z5833,Z1837,Z1837⟩,⟨Z2830,Z6773,Z2830,Z2830⟩,⟨Z4084,(R Z7671 u99 99),Z4084,Z4084⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5379 u120 120),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2057,Z6068,Z2057,Z2057⟩,⟨(R u121 Z3060 121),Z6869,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4388⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4654,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1361,(R Z5550 u127 127),Z1361,Z1361⟩,⟨Z2404,(R Z6422 u99 99),Z2404,Z2404⟩,⟨Z3589,Z7079,Z3589,Z3589⟩⟩,⟨⟨Z547,(R (R Z4895 u76 76) u120 120),Z547,Z547⟩,⟨(R u92 Z1637 92),(R Z5722 u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2634,Z6712,Z2634,Z2634⟩,⟨Z3862,Z7302,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R Z5257 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R (R Z5861 u120 120) u127 127),Z1902,Z1902⟩,⟨(R u64 Z2895 64),Z6795,(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨Z4220,(R Z7801 u99 99),Z4220,Z4220⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5413,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6126,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R Z6894 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4450⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5584 u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6476,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3670,Z7143,Z3670,Z3670⟩⟩,⟨⟨Z635,(R Z4963 u120 120),Z635,Z635⟩,⟨Z1726,(R Z5767 u127 127),Z1726,Z1726⟩,⟨Z2680,Z6731,Z2680,Z2680⟩,⟨(R Z3996 u76 76),Z7467,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z910,(R Z5300 u120 120),Z910,Z910⟩,⟨(R (R Z1945 u46 46) u54 54),Z5964,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6822 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4274⟩,⟨⟨Z1128,Z5435,Z1128,Z1128⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6920,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1213 84),Z5490,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6300,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3434,(R Z7017 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4750 u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R Z5644 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),Z6584,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3755,(R Z7195 u99 99),Z3755,Z3755⟩⟩,⟨⟨Z689,Z5052,Z689,Z689⟩,⟨(R (R Z1790 u3 3) u39 39),Z5805,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2770,Z6756,Z2770,Z2770⟩,⟨(R (R Z4040 u76 76) u120 120),Z7587,(R (R Z4040 u76 76) u120 120),(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z5340,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6855,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4604,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5511,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2347,Z6358,Z2347,Z2347⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨Z491,(R Z4857 u76 76),Z491,Z491⟩,⟨Z1580,(R Z5697 u127 127),Z1580,Z1580⟩,⟨Z2607,Z6656,Z2607,Z2607⟩,⟨Z3806,(R Z7273 u99 99),Z3806,Z3806⟩⟩,⟨⟨Z800,Z5224,Z800,Z800⟩,⟨(R u108 Z1859 108),(R Z5837 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2864,Z6780,Z2864,Z2864⟩,⟨(R Z4110 u120 120),Z7707,(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩,⟨⟨Z1060,(R Z5387 u120 120),Z1060,Z1060⟩,⟨(R Z2078 u72 72),Z6084,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6877,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,Z4402⟩⟩,⟨⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R u92 Z1372 92),Z5560,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6432,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3613,Z7093,Z3613,Z3613⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4901 u76 76) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1644 92),Z5741,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2663 u99 99),Z6716,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3875,Z7332,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z891 84),Z5261,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1911,(R Z5865 u127 127),Z1911,Z1911⟩,⟨(R Z2901 u54 54),Z6803,(R Z2901 u54 54),(R Z2901 u54 54)⟩,⟨Z4232,Z7810,Z4232,Z4232⟩⟩,⟨⟨Z1107,(R Z5417 u127 127),Z1107,Z1107⟩,⟨(R u121 Z2128 121),(R Z6142 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3219 64),Z6901,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4714,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5595 u120 120),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2489,Z6492,Z2489,Z2489⟩,⟨Z3707,Z7150,Z3707,Z3707⟩⟩,⟨⟨Z650,(R Z4978 u127 127),Z650,Z650⟩,⟨Z1746,(R Z5778 u127 127),Z1746,Z1746⟩,⟨Z2695,Z6736,Z2695,Z2695⟩,⟨(R Z4004 u76 76),Z7481,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5304 u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1951,Z5976,Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6827,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4286⟩,⟨⟨(R u71 Z1165 71),(R Z5442 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z6232,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,Z6927,Z3320,Z3320⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1174 71),Z5462,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2222 108),Z6252,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z6944,Z3327,Z3327⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z4724 u120 120),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5616 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2504 u128 128),Z6512,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3715,Z7160,Z3715,Z3715⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨Z1757,(R Z5783 u120 120),Z1757,Z1757⟩,⟨(R Z2713 u120 120),Z6743,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4018 u76 76),Z7503,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R u84 Z950 84),(R Z5309 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1960,Z5988,Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6833,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4580 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),(R Z5498 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,(R Z6322 u99 99),Z2308,Z2308⟩,⟨Z3449,Z7038,Z3449,Z3449⟩⟩,⟨⟨Z456,(R Z4782 u76 76),Z456,Z456⟩,⟨(R u126 Z1541 126),(R Z5650 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2563,(R Z6602 u99 99),Z2563,Z2563⟩,⟨Z3775,Z7201,Z3775,Z3775⟩⟩,⟨⟨Z700,Z5198,Z700,Z700⟩,⟨Z1822,(R (R Z5815 u120 120) u127 127),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6762,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4056,Z7621,Z4056,Z4056⟩⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z5360 u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6861,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4618 u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1322,Z5517,Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6396,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,Z7067,Z3566,Z3566⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4880 u76 76) u120 120),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5702 u120 120),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3833,Z7290,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u99 99),(R Z5852 u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6786 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4192,Z7774,Z4192,Z4192⟩⟩,⟨⟨Z1074,(R Z5405 u120 120),Z1074,Z1074⟩,⟨(R u57 Z2086 57),Z6108,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6886,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4416⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4686,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨Z2438,Z6448,Z2438,Z2438⟩,⟨Z3649,Z7109,Z3649,Z3649⟩⟩,⟨⟨Z609,(R Z4934 u120 120),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5749 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6722,Z2668,Z2668⟩,⟨(R Z3982 u76 76),(R Z7437 u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u84 Z901 84),Z5278,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1922,(R (R Z5870 u120 120) u127 127),Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R Z6811 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4248,(R Z7825 u99 99),Z4248,Z4248⟩⟩,⟨⟨Z1119,Z5426,Z1119,Z1119⟩,⟨(R (R Z2160 u44 44) u58 58),Z6172,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6909,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1196 8),Z5475,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 Z2273 108),Z6272,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3378,Z6971,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R Z4732 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z5629 u120 120),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6526,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,Z7172,Z3722,Z3722⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5027,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1761,(R (R Z5787 u120 120) u127 127),Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),Z6748,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4026 u76 76),Z7541,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R u84 Z999 84),Z5319,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1966,(R Z6002 u99 99),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6838,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4590,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1274 121),(R Z5503 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6340,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z7045,Z3500,Z3500⟩⟩,⟨⟨Z483,(R (R Z4798 u76 76) u127 127),Z483,Z483⟩,⟨(R u126 Z1546 126),Z5661,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6636 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,Z7232,Z3782,Z3782⟩⟩,⟨⟨Z704,Z5214,Z704,Z704⟩,⟨Z1830,(R Z5829 u120 120),Z1830,Z1830⟩,⟨Z2825,Z6770,Z2825,Z2825⟩,⟨Z4068,Z7654,Z4068,Z4068⟩⟩,⟨⟨Z1032,Z5371,Z1032,Z1032⟩,⟨Z2042,Z6056,Z2042,Z2042⟩,⟨(R u121 Z3048 121),(R Z6866 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4372⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1339,Z5534,Z1339,Z1339⟩,⟨(R u126 Z2393 126),Z6406,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,Z7074,Z3572,Z3572⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4891 u76 76) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1614,(R (R Z5706 u120 120) u127 127),Z1614,Z1614⟩,⟨Z2629,Z6704,Z2629,Z2629⟩,⟨Z3858,Z7296,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z847 65),Z5243,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5856 u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2885,Z6791,Z2885,Z2885⟩,⟨Z4214,(R Z7797 u99 99),Z4214,Z4214⟩⟩,⟨⟨Z1079,Z5410,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6116,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6890,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4698 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5581 u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6464,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3665,Z7123,Z3665,Z3665⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4951 u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨Z2674,Z6726,Z2674,Z2674⟩,⟨(R Z3990 u76 76),Z7463,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R u84 Z906 84),Z5290,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z6817,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4264⟩,⟨⟨Z1125,Z5431,Z1125,Z1125⟩,⟨(R u108 Z2166 108),Z6188,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6917,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4542 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5485 u120 120),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 Z2280 108),Z6292,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3428,Z6991,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,(R Z5637 u127 127),Z1497,Z1497⟩,⟨(R u121 Z2542 121),Z6572,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,Z7188,Z3738,Z3738⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨Z1773,(R Z5795 u127 127),Z1773,Z1773⟩,⟨Z2766,Z6752,Z2766,Z2766⟩,⟨(R Z4034 u76 76),Z7567,(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5336,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z6851,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1280 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3506,Z7051,Z3506,Z3506⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4835 u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1560,Z5693,Z1560,Z1560⟩,⟨Z2598,(R Z6648 u99 99),Z2598,Z2598⟩,⟨Z3800,Z7267,Z3800,Z3800⟩⟩,⟨⟨(R u8 Z775 8),Z5220,(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R Z1844 u44 44),(R Z5834 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2836,Z6774,Z2836,Z2836⟩,⟨Z4086,(R Z7672 u99 99),Z4086,Z4086⟩⟩,⟨⟨Z1051,Z5380,Z1051,Z1051⟩,⟨Z2058,Z6072,Z2058,Z2058⟩,⟨(R Z3069 u127 127),Z6871,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4390⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4660,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1363 u28 28),(R Z5556 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z6424 u99 99),Z2407,Z2407⟩,⟨Z3591,Z7080,Z3591,Z3591⟩⟩,⟨⟨Z548,(R (R Z4898 u76 76) u120 120),Z548,Z548⟩,⟨(R u92 Z1638 92),Z5723,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2660 u99 99),Z6713,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3864,Z7308,Z3864,Z3864⟩⟩,⟨⟨Z859,Z5258,Z859,Z859⟩,⟨Z1903,(R Z5862 u127 127),Z1903,Z1903⟩,⟨(R u64 Z2896 64),Z6798,(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨Z4224,Z7803,Z4224,Z4224⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5414 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),Z6896,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4452⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4706 u127 127),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u92 Z1433 92),(R (R Z5585 u120 120) u127 127),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u108 Z2481 108),Z6484,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3672,Z7144,Z3672,Z3672⟩⟩,⟨⟨(R Z646 u79 79),(R Z4965 u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1729,Z5774,Z1729,Z1729⟩,⟨Z2683,Z6732,Z2683,Z2683⟩,⟨(R Z3998 u76 76),(R Z7469 u99 99),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨Z915,Z5301,Z915,Z915⟩,⟨(R (R Z1948 u46 46) u54 54),Z5968,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6823,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4276⟩,⟨⟨(R u71 Z1158 71),Z5438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6921,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4554,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1219 84),Z5494,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6304,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3437,(R Z7020 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z430 65),(R Z4768 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1533 126),(R Z5646 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2550 121),Z6592,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,Z7196,Z3756,Z3756⟩⟩,⟨⟨Z690,(R Z5054 u120 120),Z690,Z690⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5808 u120 120),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2771,(R Z6757 u99 99),Z2771,Z2771⟩,⟨(R Z4042 u76 76),(R Z7605 u99 99),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u84 Z1008 84),Z5348,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1976,Z6028,Z1976,Z1976⟩,⟨(R u57 Z3029 57),(R Z6856 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4610 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5512,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,Z7057,Z3531,Z3531⟩⟩,⟨⟨(R Z492 u76 76),(R Z4862 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1581,Z5698,Z1581,Z1581⟩,⟨Z2608,Z6664,Z2608,Z2608⟩,⟨Z3821,(R Z7275 u99 99),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5226,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u108 Z1861 108),Z5841,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6781,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4114,(R Z7713 u99 99),Z4114,Z4114⟩⟩,⟨⟨Z1062,Z5388,Z1062,Z1062⟩,⟨(R (R Z2079 u72 72) u120 120),Z6092,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6881,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩,Z4406⟩⟩,⟨⟨⟨Z291,Z4668,Z291,Z291⟩,⟨(R u92 Z1373 92),Z5561,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2427 u15 15) u39 39),Z6440,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3620,Z7095,Z3620,Z3620⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4902 u76 76) u120 120) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1646,(R Z5744 u120 120),Z1646,Z1646⟩,⟨(R Z2664 u99 99),Z6717,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3880,Z7334,Z3880,Z3880⟩⟩,⟨⟨(R u84 Z892 84),(R Z5265 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1914,(R Z5866 u120 120),Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6804,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4234,Z7815,Z4234,Z4234⟩⟩,⟨⟨Z1112,Z5419,Z1112,Z1112⟩,⟨Z2131,Z6150,Z2131,Z2131⟩,⟨(R u64 Z3220 64),Z6902,(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z4716,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1447,(R Z5597 u127 127),Z1447,Z1447⟩,⟨(R u108 Z2491 108),Z6500,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3708,(R Z7153 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z651 u79 79),Z4983,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1750,Z5779,Z1750,Z1750⟩,⟨(R u84 Z2696 84),Z6737,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z4006 u76 76),Z7486,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5305,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1953,Z5978,Z1953,Z1953⟩,⟨(R u121 Z2958 121),Z6828,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4294⟩,⟨⟨(R u71 Z1167 71),Z5446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),Z6236,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,Z6934,Z3322,Z3322⟩,(R Z4504 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26525 ok26525)
