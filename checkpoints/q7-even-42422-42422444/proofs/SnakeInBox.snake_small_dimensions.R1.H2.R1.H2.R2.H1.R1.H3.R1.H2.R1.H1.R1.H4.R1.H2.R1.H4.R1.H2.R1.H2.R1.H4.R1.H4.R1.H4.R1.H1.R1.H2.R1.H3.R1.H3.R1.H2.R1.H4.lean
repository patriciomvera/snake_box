import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s18038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412724196293774934056) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 7305577262904345001996) (lf 2751782949) (lf 2751782949)) (lf 14698602707) (lf 3211543)) (node (node (lf 1140957193) (lf 8264961099116549947444) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 8781505945485701529622) (lf 62125695672361) (lf 62125695672361)) (lf 15101305037) (lf 3440993)) (node (node (lf 1677910025) (lf 8412679167994082541622) (lf 1677910025) (lf 1677910025)) (node (lf 12685107357) (lf 8781623053369664536624) (lf 12685107357) (lf 12685107357)) (lf 57731273498665) (lf 8855211858086892765208)) (node (node (lf 1827007) (lf 8412724223781565628506) (lf 1827007) (lf 1827007)) (lf 126458200121538) (lf 1728691) (lf 7822194192156302082076))) (node (node (node (lf 1597603) (lf 7822230229749414133804) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 7453178237092054122508) (lf 97318121824421) (lf 97318121824421)) (lf 990909030104334484) (lf 3309863)) (node (node (lf 12013707411) (lf 9371900851529957670964) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 7453205266386399789082) (lf 12282388643) (lf 12282388643)) (lf 14967070935) (lf 3252619)) (node (node (lf 720660063086346376) (lf 9371972910223507357750) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 401441) (lf 8781623065464292442182) (lf 401441) (lf 401441)) (lf 876621) (lf 7822239225953552613400)) (node (node (lf 11476983971) (lf 5460866824533992112136) (lf 11476983971) (lf 11476983971)) (lf 1663051) (lf 17249001689) (lf 8634085118581622439964))) (node (node (node (lf 13221666949) (lf 7822338316140471222316) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508770) (lf 7010483405318030360596) (lf 102266125508770) (lf 102266125508770)) (lf 48934106603545) (lf 3178821)) (node (node (lf 117110136283283) (lf 8855446060660679245876) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691307031) (lf 7231979448788838760480) (lf 3691307031) (lf 3691307031)) (lf 6913040483) (lf 6641530511643681980440)) (node (node (lf 120409073885339) (lf 8412679180088710447180) (lf 120409073885339) (lf 120409073885339)) (lf 1613893) (lf 110621361578709332299202606) (lf 8634031073187070640152)) (node (node (lf 125905692598437) (lf 675614717875765256) (lf 125905692598437) (lf 125905692598437)) (lf 114912724082885) (lf 2089087) (lf 8855247895680004816936))) (node (node (node (lf 221195) (lf 8855419034664868462636) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 7305631311597431685142) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224275530) (lf 3424597)) (node (node (lf 47832447000599) (lf 8412553067204515938358) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405152774043533336) (lf 7969849215037097885734) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 15369781412) (lf 8264898033328603856920)) (node (node (lf 121506840682645) (lf 8412697198885266473044) (lf 121506840682645) (lf 121506840682645)) (lf 15369543813) (lf 141303419363505) (lf 8486529178191163850776)) (node (node (lf 56628540203047) (lf 855758702970912776) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3252619) (lf 9371783751342576058408)))) (node (node (node (node (lf 155659) (lf 9371954888128416448552) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 8191020978444014092300) (lf 57727649128487) (lf 57727649128487)) (lf 8043744303020015894674) (lf 3326231)) (node (node (lf 2214731785) (lf 8855256909476329340980) (lf 2214731785) (lf 2214731785)) (node (lf 11879678120) (lf 8191246163922941165590) (lf 11879678120) (lf 11879678120)) (lf 14832738461) (lf 3178857)) (node (node (lf 1677893641) (lf 8265123229802647207990) (lf 1677893641) (lf 1677893641)) (node (lf 851282596235411612) (lf 7969885257028256448574) (lf 851282596235411612) (lf 851282596235411612)) (lf 1621353597059760168) (lf 7527082313574408159256)) (node (node (lf 53328528777241) (lf 8634103167064992415834) (lf 53328528777241) (lf 53328528777241)) (lf 14564335815) (lf 8523800663) (lf 8633886960198017777692))) (node (node (node (lf 4630585349) (lf 8855247897879028072492) (lf 4630585349) (lf 4630585349)) (node (lf 96768366002340) (lf 8191075021639542636556) (lf 96768366002340) (lf 96768366002340)) (lf 52232775720983) (lf 3178801)) (node (node (lf 14161207443) (lf 8486466143189543338036) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7010510430214329516058) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3416479)) (node (node (lf 972865490711134344) (lf 9372026953419035902006) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033730115) (lf 1071975465952804952) (lf 5033730115) (lf 5033730115)) (lf 925741) (lf 8412535036313332006936)) (node (node (lf 15235113123) (lf 7453115184498247565320) (lf 15235113123) (lf 15235113123)) (lf 129207314784459) (lf 2015448) (lf 6641602578033813061672))) (node (node (node (lf 319495) (lf 8412634126500250615852) (lf 319495) (lf 319495)) (node (lf 128655344099490) (lf 8781370836397368541204) (lf 128655344099490) (lf 128655344099490)) (lf 1777879) (lf 3211591)) (node (node (lf 117110136316053) (lf 8855464075059188760628) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 8191210140623480274976) (lf 855784546461073558) (lf 855784546461073558)) (lf 15772459235) (lf 8264843990133075312664)) (node (node (lf 981886983818403986) (lf 8634085144969901506636) (lf 981886983818403986) (lf 981886983818403986)) (lf 11953940561512599404548) (lf 131957436268774) (lf 8265105198911463276568)) (node (node (lf 99517413499013) (lf 8191047997842755108872) (lf 99517413499013) (lf 99517413499013)) (lf 990906280989769924) (lf 1720444884563509310) (lf 7822239234749645635624))) (node (node (node (lf 80999653353768227677749252) (lf 8855446056262632734764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 7305658333195195957270) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610245066955) (lf 3490135)) (node (node (lf 10256777044238822162438) (lf 8043699250522946633782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 7969885243834116915238) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029942616135) (lf 8855193843688383250456)) (node (node (lf 8117414157133615939724) (lf 8855464092651374805076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 125908377182341) (lf 132507124760752) (lf 8855473066865280729112)) (node (node (lf 88859811120685952419553286) (lf 7674755336560062316552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12396716473473078771728) (lf 3260681) (lf 8412670153098246389800)))) (node (node (node (node (lf 548883) (lf 9371972902526925963304) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 6493929530858903093260) (lf 57727649128485) (lf 57727649128485)) (lf 1531272257522401300) (lf 3391773)) (node (node (lf 5436088337) (lf 8412634130898297126964) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 8191264178321450680342) (lf 1466419) (lf 1466419)) (lf 69825498701915) (lf 3342697)) (node (node (lf 5972893705) (lf 9371927874227233570870) (lf 5972893705) (lf 5972893705)) (node (lf 8523341879) (lf 8191291221909447508030) (lf 8523341879) (lf 8523341879)) (lf 131407411962059) (lf 8264952076524132401176)) (node (node (lf 10805813401) (lf 8855491117547673960538) (lf 10805813401) (lf 10805813401)) (lf 14027366537) (lf 7986667575) (lf 8412535038512355262492))) (node (node (node (lf 9463472261) (lf 8043600165833586163756) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 855760901994168332) (lf 1400875) (lf 1400875)) (lf 103367511432038939215151126) (lf 3277113)) (node (node (lf 29139004497941) (lf 8265123228703135580212) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241173668) (lf 7969885237237047148570) (lf 103366241173668) (lf 103366241173668)) (lf 1585320401457315920) (lf 3441023)) (node (node (lf 10404224881745549475850) (lf 9371954898024021098554) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 14161584323) (lf 1957999) (lf 9371765728147973521432)) (node (node (lf 95119098552483) (lf 5903624711100845686792) (lf 95119098552483) (lf 95119098552483)) (lf 128657491853515) (lf 2056411) (lf 8855211866882985787432))) (node (node (node (lf 9740061023700435124228) (lf 9371864818334892130348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251173) (lf 8781505944386189901844) (lf 3020251173) (lf 3020251173)) (lf 1777877) (lf 3342663)) (node (node (lf 117110136283269) (lf 8855491096656953032756) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 8781623044573571514400) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15504007363) (lf 9371648634557661675544)) (node (node (lf 15944730714125) (lf 8855464088253328293964) (lf 15944730714125) (lf 15944730714125)) (lf 117111747289283) (lf 1974385) (lf 8265123213309972791320)) (node (node (lf 6641602578041397330052) (lf 8191075019440519381000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465223) (lf 2105599) (lf 8412535045109425029160))) (node (node (node (lf 94568470126724) (lf 8855491092258906521644) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 8781397859094644441110) (lf 7449485359) (lf 7449485359)) (lf 9224371956933029609626) (lf 3391835)) (node (node (lf 14429642899) (lf 9371864823832450269238) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 999890383721447462) (lf 102816351084699) (lf 102816351084699)) (lf 108203214782563847118798886) (lf 6862963498122637312024)) (node (node (lf 1319063) (lf 8486484176279750525014) (lf 1319063) (lf 1319063)) (lf 12027664488512300269574) (lf 1666396739890462770) (lf 6715371533333206204444)) (node (node (lf 127005875314855) (lf 5682263784414951669772) (lf 127005875314855) (lf 127005875314855)) (lf 131956429430988) (lf 3244301) (lf 8265105207707556298792)))) (node (node (node (node (lf 1335429) (lf 9371999924124690235432) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 5903651734897633214476) (lf 3288670217) (lf 3288670217)) (lf 119311307415701) (lf 3309861)) (node (node (lf 1812127763) (lf 8043735278220454035508) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 6125039693076896153626) (lf 12550840499) (lf 12550840499)) (lf 12913288357932668993614) (lf 3309935)) (node (node (lf 119307280507017) (lf 9371954895824997842998) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551866551) (lf 999903577860980798) (lf 140200551866551) (lf 140200551866551)) (lf 1126030764498763946) (lf 8855247886883911794712)) (node (node (lf 2886000675) (lf 9371981940512506298464) (lf 2886000675) (lf 2886000675)) (lf 114362498449544) (lf 2023607) (lf 8412634117704157593628))) (node (node (node (lf 10000375941) (lf 9371765739143089799212) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 6125012668180596998164) (lf 102815948431523) (lf 102815948431523)) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 86321931657363) (lf 9371927873127721943092) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366241058964) (lf 7969741125347505913888) (lf 103366241058964) (lf 103366241058964)) (lf 8302034753247350751392) (lf 810731499300257799)) (node (node (lf 12550643867) (lf 8486457149184428113996) (lf 12550643867) (lf 12550643867)) (lf 15235342531) (lf 69826572574799) (lf 8633995044390051610648)) (node (node (lf 125905692565667) (lf 7010438362724686807048) (lf 125905692565667) (lf 125905692565667)) (lf 44535388921869) (lf 2105565) (lf 8264952085320225423400))) (node (node (node (lf 11342520453) (lf 8855401020266358947884) (lf 11342520453) (lf 11342520453)) (node (lf 97318390292621) (lf 7969687076654419230742) (lf 97318390292621) (lf 97318390292621)) (lf 15101272217) (lf 3244369)) (node (node (lf 7822230218758660702340) (lf 7822257256844736544822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450585) (lf 855774096133701668) (lf 450585) (lf 450585)) (lf 8634112179769926238370) (lf 6862945483724127797272)) (node (node (lf 88521223397525) (lf 9372026965513663807564) (lf 88521223397525) (lf 88521223397525)) (lf 15369609413) (lf 62129856716849) (lf 8486511163792654336024)) (node (node (lf 8412526040113556504708) (lf 8781397851398063046664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989323) (lf 17248952545) (lf 9371765736944066543656))) (node (node (node (lf 385041) (lf 7527091336166825705524) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 7674701301061115166742) (lf 4228243495) (lf 4228243495)) (lf 14832853205) (lf 3277151)) (node (node (lf 1677910037) (lf 8412670160794827784246) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 7969849220534656024624) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1108016365720846534) (lf 8043555118842196099096)) (node (node (lf 1564827) (lf 8855446079352376918102) (lf 1564827) (lf 1564827)) (lf 98531217821735768159698950) (lf 2023603) (lf 8412471988117571960860)) (node (node (lf 126456052383911) (lf 6272559594774731063308) (lf 126456052383911) (lf 126456052383911)) (lf 6107619411) (lf 3260687) (lf 9371909852132142661672))))) (node (node (node (node (node (lf 155653) (lf 8486511172588747358248) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 7453151215494289850380) (lf 22542605918217) (lf 22542605918217)) (lf 14430134467) (lf 3227927)) (node (node (lf 2214731789) (lf 8412535051706494795828) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 7453367393773962166294) (lf 7583703081) (lf 7583703081)) (lf 15101304989) (lf 3490145)) (node (node (lf 48929945346057) (lf 8486466144289054965814) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 999895881279586352) (lf 12685058221) (lf 12685058221)) (lf 62129454243881) (lf 9371720692151699734552)) (node (node (lf 999903581619568790) (lf 8486511200076538052698) (lf 999903581619568790) (lf 999903581619568790)) (lf 14027382981) (lf 1126035161941164210) (lf 8412490002516081475612))) (node (node (node (lf 106663500726404) (lf 8264952087519248678956) (lf 106663500726404) (lf 106663500726404)) (node (lf 92919941079177) (lf 6125039685380314759180) (lf 92919941079177) (lf 92919941079177)) (lf 990910679573102740) (lf 3326247)) (node (node (lf 14161191059) (lf 8043744285419708792884) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 7969714100451206758426) (lf 12282388627) (lf 12282388627)) (lf 17114587355) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 8855473083357955145782) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926021586976) (lf 999907975907491910) (lf 175926021586976) (lf 175926021586976)) (lf 876589) (lf 7896026202248525037592)) (node (node (lf 12013854883) (lf 5682227753418909384712) (lf 12013854883) (lf 12013854883)) (lf 99740291179273090748661770) (lf 17181884632) (lf 9371954881531346681884))) (node (node (node (lf 13221798021) (lf 7896125292435443646508) (lf 13221798021) (lf 13221798021)) (node (lf 128654404575394) (lf 7305631310497920057364) (lf 128654404575394) (lf 128654404575394)) (lf 53332287348761) (lf 3195205)) (node (node (lf 99516339658901) (lf 9371954894725486215220) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 7305766425083811184672) (lf 34638307581975) (lf 34638307581975)) (lf 6778806307) (lf 6715317487938654404632)) (node (node (lf 14698111123) (lf 9371909871923351961676) (lf 14698111123) (lf 14698111123)) (lf 55531042021443) (lf 132507192090855) (lf 8855392002071987912728)) (node (node (lf 99517145063557) (lf 5903651732698609958920) (lf 99517145063557) (lf 99517145063557)) (lf 121510062301387) (lf 69826438225983) (lf 9371756729744811786280))) (node (node (node (lf 352267) (lf 9371927868729675431980) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 7969714098252183502870) (lf 846773498580123812) (lf 846773498580123812)) (lf 1558297154224275482) (lf 3490133)) (node (node (lf 10256632912558071889926) (lf 8486340043499488362550) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 8191210143922015158310) (lf 1531963) (lf 1531963)) (lf 125909249589412) (lf 8412471985918548705304)) (node (node (lf 6936696433977169445004) (lf 8412724220483030745172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125908377247941) (lf 132507191877809) (lf 8634103130781108699160)) (node (node (lf 88858040197222780681601030) (lf 7453367386077380771848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 62128917192781) (lf 3318163) (lf 8043699242826365239336)))) (node (node (node (node (lf 286731) (lf 8486529186987256873000) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 666609717644263436) (lf 2751782921) (lf 2751782921)) (lf 1744981) (lf 3162395)) (node (node (lf 3288473609) (lf 9371765743541136310324) (lf 3288473609) (lf 3288473609)) (node (lf 16107577516) (lf 891795196571336726) (lf 16107577516) (lf 16107577516)) (lf 8265136760400524181660) (lf 3211625)) (node (node (lf 2214797321) (lf 8412697182392592056374) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 8191246185913173721150) (lf 1564735) (lf 1564735)) (lf 1621357445551800360) (lf 7822230218754297856024)) (node (node (lf 6509830173) (lf 8855464095949909688410) (lf 6509830173) (lf 6509830173)) (lf 14027382921) (lf 8523800631) (lf 8855247889082935050268))) (node (node (node (lf 4630618117) (lf 6863008545114027376684) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 7969786150348663422988) (lf 92919873962120) (lf 92919873962120)) (lf 48934106488855) (lf 3244337)) (node (node (lf 14161240211) (lf 8634040095779488186420) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 7969786158045244817434) (lf 3557187605) (lf 3557187605)) (lf 53332690018385) (lf 3359103)) (node (node (lf 972865490711117960) (lf 8855355991966666555450) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 1071978764487688286) (lf 5033746499) (lf 5033746499)) (lf 827469) (lf 8486322012608304431128)) (node (node (lf 1351717) (lf 7674476113383164837896) (lf 1351717) (lf 1351717)) (lf 129207314768067) (lf 2097368) (lf 6715389554328785485864))) (node (node (node (lf 581639) (lf 8486421102795223040044) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 7010510426915794632724) (lf 1417261) (lf 1417261)) (lf 14564384921) (lf 3227975)) (node (node (lf 99516339626117) (lf 9371972909123995729972) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 855771897110446112) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15369789635) (lf 8412417942723020161048)) (node (node (lf 1286173) (lf 9371954907919625748556) (lf 1286173) (lf 1286173)) (lf 13758931139) (lf 139654084813034) (lf 8412679151501408124952)) (node (node (lf 125906229502117) (lf 693629116385280008) (lf 125906229502117) (lf 125906229502117)) (lf 990906280989769868) (lf 9445881521099733975230) (lf 7896026211044618059816))) (node (node (node (lf 81000833945388945089052676) (lf 9371954890327439704108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580074636) (lf 7969741119849947774998) (lf 846773498580074636) (lf 846773498580074636)) (lf 122610245001371) (lf 3277145)) (node (node (lf 10268893331) (lf 8412634131997808754742) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 8191246172719034187814) (lf 105016045559979) (lf 105016045559979)) (lf 61029942616103) (lf 9371702677753190219800)) (node (node (lf 8117414155484147122316) (lf 8634112170965712289876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8412670172895966150788) (lf 140753663295664) (lf 8855491081263790243864)) (node (node (lf 88859811120685952352403462) (lf 972852293282758664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15101206733) (lf 3293449) (lf 8486457129393218813992)))) (node (node (node (node (lf 548899) (lf 8634112146776456478760) (lf 548899) (lf 548899)) (node (lf 2751766537) (lf 7231799293808627335180) (lf 2751766537) (lf 2751766537)) (lf 119311307530437) (lf 3440925)) (node (node (lf 5436219409) (lf 8633995059783214399540) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 972859989864153110) (lf 3959873587) (lf 3959873587)) (lf 69825498701911) (lf 3162479)) (node (node (lf 84122774184073) (lf 8412724203990356328502) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 936853183077679166) (lf 69823216705591) (lf 69823216705591)) (lf 131407411962027) (lf 8412526029114077249560)) (node (node (lf 123156108116120) (lf 9372026973210245202010) (lf 123156108116120) (lf 123156108116120)) (lf 14564237449) (lf 2089207) (lf 8855256896282189807644))) (node (node (node (lf 10000343173) (lf 8412535047308448284716) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 972854492306014220) (lf 58827831877675) (lf 58827831877675)) (lf 9076798002144061571270) (lf 3391803)) (node (node (lf 46731190542357) (lf 8412697181293080428596) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366241173652) (lf 8191327230915257237530) (lf 103366241173652) (lf 103366241173652)) (lf 1585320401457315872) (lf 3473791)) (node (node (lf 10404368996933625331722) (lf 8855464078357723643962) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 15235326147) (lf 69826572574827) (lf 9371783742546483036184)) (node (node (lf 99517145063587) (lf 7010429355525432049672) (lf 99517145063587) (lf 99517145063587)) (lf 128657491845314) (lf 2056379) (lf 6715425583125804515368))) (node (node (node (lf 9740061028098481635332) (lf 8412670155297269645356) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020251149) (lf 7674755343157132083220) (lf 3020251149) (lf 3020251149)) (lf 14564368537) (lf 3195211)) (node (node (lf 6641530511650192507012) (lf 9371999930721760002100) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 450613) (lf 999887085186564128) (lf 450613) (lf 450613)) (lf 15504007331) (lf 6346436649659320827928)) (node (node (lf 18143888187405) (lf 9371972922318135263308) (lf 18143888187405) (lf 18143888187405)) (lf 125907840311491) (lf 7584211025) (lf 8412697165899917639704)) (node (node (lf 8412526040113757855906) (lf 720650714149552136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6376005711) (lf 17249067249) (lf 8486322021404397453352))) (node (node (node (lf 112160656171140) (lf 9371999926323713490988) (lf 112160656171140) (lf 112160656171140)) (node (lf 3154468903) (lf 7969786155846221561878) (lf 3154468903) (lf 3154468903)) (lf 9224362949183415074970) (lf 3440987)) (node (node (lf 963870386017198226) (lf 7896161326730020814902) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150620029098) (lf 8781650069469870669862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 127008828350631) (lf 7527046284777389129752)) (node (node (lf 1564833) (lf 8855419057754612645974) (lf 1564833) (lf 1564833)) (lf 12027736546106338197510) (lf 2056439) (lf 7822176177757792567324)) (node (node (lf 127005875298467) (lf 5903624713299868942348) (lf 127005875298467) (lf 127005875298467)) (lf 1728595) (lf 3162383) (lf 8412679160297501147176)))) (node (node (node (node (lf 1597573) (lf 9372026945722454507560) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 6125012663782550487052) (lf 7046832169) (lf 7046832169)) (lf 990910679573217476) (lf 3162407)) (node (node (lf 5570224147) (lf 8265096207105371308084) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 6493974574551758274586) (lf 12148170915) (lf 12148170915)) (lf 15101321435) (lf 3482023)) (node (node (lf 88520954912905) (lf 8486529194683838267446) (lf 88520954912905) (lf 88520954912905)) (node (lf 139650796044470) (lf 8781650082664010203198) (lf 139650796044470) (lf 139650796044470)) (lf 1126029114627145898) (lf 9371756720948718764056)) (node (node (lf 11208532131) (lf 9372026976508780085344) (lf 11208532131) (lf 11208532131)) (lf 118760544960648) (lf 17114783959) (lf 8412670146501176623132))) (node (node (node (lf 11074117765) (lf 8412553061706957799468) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 7010456383720266088468) (lf 129204227498147) (lf 129204227498147)) (lf 9076798002144061472918) (lf 3408193)) (node (node (lf 99516071190675) (lf 8412724202890844700724) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7010528447911373914144) (lf 1499191) (lf 1499191)) (lf 9445746397716005126304) (lf 810731499300257803)) (node (node (lf 14698127515) (lf 8634031101774372962380) (lf 14698127515) (lf 14698127515)) (lf 14161633475) (lf 69826572574767) (lf 8855355973274968883224)) (node (node (lf 125906229436579) (lf 7305586267904576503816) (lf 125906229436579) (lf 125906229436579)) (lf 42336231399437) (lf 2105533) (lf 8412526037910170271784))) (node (node (node (lf 11342651529) (lf 9371909854331165917228) (lf 11342651529) (lf 11342651529)) (node (lf 103915460059301) (lf 6125039690877872898070) (lf 103915460059301) (lf 103915460059301)) (lf 1777817) (lf 3342673)) (node (node (lf 7822230220957683957892) (lf 7896044233139708969014) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434217) (lf 8781623046772594769956) (lf 434217) (lf 434217)) (lf 1876069) (lf 7527028270378879615000)) (node (node (lf 86322065875085) (lf 8043744303011894837332) (lf 86322065875085) (lf 86322065875085)) (lf 13758931077) (lf 7583965233) (lf 8634085116382599184408)) (node (node (lf 8412526040113757855876) (lf 7969786148149640167432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6375989319) (lf 3187075) (lf 7896044225443127574568))) (node (node (node (lf 647185) (lf 7822239241346715402292) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 7969849206241004863510) (lf 7449468967) (lf 7449468967)) (lf 14832853197) (lf 3318163)) (node (node (lf 18143619768329) (lf 8855392018564662329398) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227823600260169882) (lf 8191210149419573297200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1108016365720846502) (lf 8264916047727113371672)) (node (node (lf 1826971) (lf 9371972927815693402198) (lf 1826971) (lf 1826971)) (lf 14430036163) (lf 2056419) (lf 8855193845887406506012)) (node (node (lf 126456052375714) (lf 6493920523659648335884) (lf 126456052375714) (lf 126456052375714)) (lf 14698586323) (lf 3293455) (lf 8412697174696010661928))))) (node (node (node (node (node (lf 286725) (lf 8634085125178692206632) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 7674512144379207122956) (lf 57727112241189) (lf 57727112241189)) (lf 14698569923) (lf 3277079)) (node (node (lf 3288473613) (lf 8486322028001467220020) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 7674728322658879438870) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832804045) (lf 3514795)) (node (node (lf 5972893719) (lf 8855401025763917086774) (lf 5972893719) (lf 5972893719)) (node (lf 12685058205) (lf 8191237178713918963774) (lf 12685058205) (lf 12685058205)) (lf 62129454227497) (lf 6715425574329711493144)) (node (node (lf 1318945) (lf 8855446081551400173658) (lf 1318945) (lf 1318945)) (lf 14564253893) (lf 2023543) (lf 8855211860285916020764))) (node (node (node (lf 872488965) (lf 8412526040109193527340) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 7010483400919983849484) (lf 97318121824393) (lf 97318121824393)) (lf 1761367) (lf 3162411)) (node (node (lf 10403111059) (lf 8265105214304626065460) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8191075029336124031002) (lf 12550824099) (lf 12550824099)) (lf 17114587351) (lf 3187075)) (node (node (lf 972865490711134356) (lf 9371981917422762115126) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 8781650087062056714310) (lf 1597507) (lf 1597507)) (lf 925797) (lf 8043600154838469885976)) (node (node (lf 15235080355) (lf 5903588682303826657288) (lf 15235080355) (lf 15235080355)) (lf 120410282221763) (lf 2097398) (lf 8855464061865049227292))) (node (node (node (lf 73735) (lf 8043699245025388494892) (lf 73735) (lf 73735)) (node (lf 128655344107691) (lf 8191075026037589147668) (lf 128655344107691) (lf 128655344107691)) (lf 53332287332377) (lf 3227973)) (node (node (lf 117108525703317) (lf 8486529193584326639668) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 7674701306558673305632) (lf 105015642742935) (lf 105015642742935)) (lf 7181492323) (lf 7822122132363240767512)) (node (node (lf 14698373275) (lf 8634058123372137234508) (lf 14698373275) (lf 14698373275)) (lf 55531042086981) (lf 140203907735787) (lf 9371900836136794882072)) (node (node (lf 125906229469349) (lf 7305604282303086018568) (lf 125906229469349) (lf 125906229469349)) (lf 112713566560397) (lf 1720444884563640414) (lf 6863008542915004121128))) (node (node (node (lf 614411) (lf 8412724198492798189612) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 8191075027137100775446) (lf 792728653582860428) (lf 792728653582860428)) (lf 122610379350219) (lf 3359063)) (node (node (lf 10256777027746147745798) (lf 8855274924974350483510) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 855775195645329446) (lf 34638576050203) (lf 34638576050203)) (lf 15369535652) (lf 8486258962213521129496)) (node (node (lf 8117288054694580748428) (lf 8486529211176512684116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 117111747289221) (lf 140753663541456) (lf 8855464059666025971736)) (node (node (lf 88859811084653856798556166) (lf 7674728314962298044424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12396644407632502292496) (lf 3178761) (lf 8412634124301227360296)))) (node (node (node (node (lf 548875) (lf 8634103139577201721384) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 8781316788803793485836) (lf 7046766631) (lf 7046766631)) (lf 1531272257522516036) (lf 3195163)) (node (node (lf 5435957257) (lf 8855274923874838855732) (lf 5435957257) (lf 5435957257)) (node (lf 16107577512) (lf 8781541974282720559126) (lf 16107577512) (lf 16107577512)) (lf 1826911) (lf 3228009)) (node (node (lf 48930482233353) (lf 8634058111277509328950) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341815) (lf 891817186803892286) (lf 4228341815) (lf 4228341815)) (lf 1621357445551783976) (lf 7896017195049270280216)) (node (node (lf 6509830169) (lf 9371972930014716657754) (lf 6509830169) (lf 6509830169)) (lf 14564253833) (lf 7986798679) (lf 6863008536317934354460))) (node (node (node (lf 4630683653) (lf 7527091331768779194412) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002312) (lf 7969849200743446724620) (lf 96768366002312) (lf 96768366002312)) (lf 52232641372183) (lf 3326257)) (node (node (lf 7748434236364146507923) (lf 8855401024664405458996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8191147086930162090010) (lf 99517816152213) (lf 99517816152213)) (lf 53332689952801) (lf 3383707)) (node (node (lf 1269787) (lf 9371900854828492554298) (lf 1269787) (lf 1269787)) (lf 13356277955) (lf 827437) (lf 8633895965198249279512)) (node (node (lf 88253503491431971867082756) (lf 5534689829625983565832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119860459299010) (lf 2089211) (lf 7527046293573482151976))) (node (node (node (lf 79790579942186610048679940) (lf 8633995055385167888428) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 7010555462912068419604) (lf 26941055131685) (lf 26941055131685)) (lf 14564384921) (lf 3260743)) (node (node (lf 117108525670533) (lf 8634112153373526245428) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 936836690403262496) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15369789603) (lf 8633778871607937433624)) (node (node (lf 18143888236565) (lf 8486529206778466173004) (lf 18143888236565) (lf 18143888236565)) (lf 14295802051) (lf 139654084813030) (lf 8855401009271242670104)) (node (node (lf 125905692565637) (lf 7010483398720960593928) (lf 125905692565637) (lf 125905692565637)) (lf 990904631520952460) (lf 9445881521099197104318) (lf 8043600163634562908200))) (node (node (node (lf 112710479093893) (lf 8634103141776224976940) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 8191102048734865047574) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029675210) (lf 3342681)) (node (node (lf 14429659287) (lf 8633995060882726027318) (lf 14429659287) (lf 14429659287)) (node (lf 105015911276715) (lf 972868785957175334) (lf 105015911276715) (lf 105015911276715)) (lf 57731273252903) (lf 6641602569237720039448)) (node (node (lf 8117414157133615890572) (lf 8855491114249139077204) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630279) (lf 974899) (lf 9372026936926361485336)) (node (node (lf 100616656707747) (lf 999873891047030792) (lf 100616656707747) (lf 100616656707747)) (lf 16174948557) (lf 3326217) (lf 8855392010868080934952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855473075661373751336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 7453160222693544607756) (lf 7046766629) (lf 7046766629)) (lf 119311307530389) (lf 3178785)) (node (node (lf 1204243) (lf 8855355988668131672116) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 8781623039076013375510) (lf 3691405347) (lf 3691405347)) (lf 69825364451415) (lf 3244399)) (node (node (lf 119307280507029) (lf 8486511180285328752694) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732696719070832541742) (lf 8191327250706466537534) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 131407411765419) (lf 8486313005409049673752)) (node (node (lf 1335331) (lf 8855464099248444571744) (lf 1335331) (lf 1335331)) (lf 14564335753) (lf 2023655) (lf 9371765730346996776988))) (node (node (node (lf 11074084997) (lf 8633895976193365557292) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 5903633724897170210836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8191327264458147414166) (lf 3522875)) (node (node (lf 46732801155093) (lf 8634058110177997701172) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517749035156) (lf 972862188887408666) (lf 99517749035156) (lf 99517749035156)) (lf 1585320401457250336) (lf 3506559)) (node (node (lf 10404369013426299748362) (lf 9371972912422530613306) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 13624729795) (lf 69826572574823) (lf 7822338305145354944536)) (node (node (lf 125905424130211) (lf 5682272789415183171592) (lf 125905424130211) (lf 125905424130211)) (lf 1679437) (lf 2105595) (lf 7822230227550390878248))) (node (node (node (lf 9740061028098951421958) (lf 8634031084182186917932) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288702989) (lf 5903651740395191353366) (lf 3288702989) (lf 3288702989)) (lf 14564368537) (lf 3178833)) (node (node (lf 7822122132367603810436) (lf 9372026952319524274228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421721) (lf 7969849213937586257956) (lf 3691421721) (lf 3691421721)) (lf 15772442819) (lf 6641584554839210524696)) (node (node (lf 1279039888305635348) (lf 8855491109851092566092) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 125908377182403) (lf 62129856913489) (lf 9371927857734559154200)) (node (node (lf 8412490009117514285188) (lf 7305658325498614562824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449747535) (lf 2105585) (lf 8633895973994342301736))) (node (node (node (lf 112161729912964) (lf 9372026947921477763116) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 792716004769005590) (lf 4228243499) (lf 4228243499)) (lf 9224371956382669815962) (lf 3490139)) (node (node (lf 1253401) (lf 8043735279319965663286) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 7969849217236121141290) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407143297191) (lf 7822194189957278826520)) (node (node (lf 1826977) (lf 8412724221582542372950) (lf 1826977) (lf 1826977)) (lf 12027736550504384708614) (lf 2023651) (lf 7895963154052764991516)) (node (node (lf 100066833784994) (lf 6051198665889813790732) (lf 100066833784994) (lf 100066833784994)) (lf 5839167571) (lf 3211535) (lf 8486466136592473571368)))) (node (node (node (node (lf 1335443) (lf 6715425585324827770924) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 7010456379322219577356) (lf 57727649128457) (lf 57727649128457)) (lf 990910679573217428) (lf 3227943)) (node (node (lf 10134659219) (lf 8634031088580233429044) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 7010483408616565243930) (lf 12148170899) (lf 12148170899)) (lf 15101321431) (lf 3391859)) (node (node (lf 119307817394325) (lf 8634103147273783115830) (lf 119307817394325) (lf 119307817394325)) (node (lf 516145) (lf 1071961172301643838) (lf 516145) (lf 516145)) (lf 925803) (lf 6863008534118911098904)) (node (node (lf 11476967587) (lf 8855491123045232099428) (lf 11476967587) (lf 11476967587)) (lf 118761216065672) (lf 16577781943) (lf 8855392004271011168284))) (node (node (node (lf 13221601413) (lf 8855274919476792344620) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 7305604288900155785236) (lf 129205167038635) (lf 129205167038635)) (lf 1777753) (lf 3522881)) (node (node (lf 99516339626131) (lf 8486511179185817124916) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 7969786161343779700768) (lf 4228309031) (lf 4228309031)) (lf 9445746397715736690848) (lf 6198808653873847435288)) (node (node (lf 102814874558611) (lf 8855392030659290234956) (lf 102814874558611) (lf 102814874558611)) (lf 15235375299) (lf 69826438324327) (lf 9371864807339775852568)) (node (node (lf 99517413531813) (lf 7969669054559328321544) (lf 99517413531813) (lf 99517413531813)) (lf 5436448837) (lf 1810621) (lf 8486313014205142695976))) (node (node (node (lf 92369178402948) (lf 8412697176895033917484) (lf 92369178402948) (lf 92369178402948)) (node (lf 95119232770189) (lf 6493974572352735019030) (lf 95119232770189) (lf 95119232770189)) (lf 1794139) (lf 3375445)) (node (node (lf 7822230220957885309060) (lf 8043618185729653817398) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434201) (lf 7969786164642314584102) (lf 434201) (lf 434201)) (lf 57731139018789) (lf 7822176175558769311768)) (node (node (lf 121506572230805) (lf 8265105231896812109908) (lf 121506572230805) (lf 121506572230805)) (lf 15369674949) (lf 62129454063665) (lf 8855446045267516456984)) (node (node (lf 56628003282983) (lf 7969849198544423469064) (lf 56628003282983) (lf 56628003282983)) (lf 7449731143) (lf 3219847) (lf 8412553059507934543912))) (node (node (node (lf 647215) (lf 7896026217641687826484) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 8191210135125922136086) (lf 7449600047) (lf 7449600047)) (lf 14832853149) (lf 3375457)) (node (node (lf 2214797335) (lf 9371900852629469298742) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 8191327243009885143088) (lf 12685107381) (lf 12685107381)) (lf 1108012517094375590) (lf 8412490000317058220056)) (node (node (lf 1564823) (lf 9371981935014948159574) (lf 1564823) (lf 1564823)) (lf 15503777987) (lf 1859795) (lf 9371702679952213475356)) (node (node (lf 1384489) (lf 7010429357724455305228) (lf 1384489) (lf 1384489)) (lf 14295916739) (lf 3326223) (lf 8855419032465845207080))))) (node (node (node (node (node (lf 548869) (lf 8855446054063609479208) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 7969660049559096819724) (lf 3288670247) (lf 3288670247)) (lf 14698569875) (lf 3293463)) (node (node (lf 5435957261) (lf 8633895980591412068404) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 7453376400973216923670) (lf 132503030833321) (lf 132503030833321)) (lf 14832803997) (lf 3457383)) (node (node (lf 2214797333) (lf 9371909859828724056118) (lf 2214797333) (lf 2214797333)) (node (lf 12684992669) (lf 882809987549134910) (lf 12684992669) (lf 12684992669)) (lf 13282160193960349040680) (lf 6862999526919656341528)) (node (node (lf 2214830105) (lf 8486529214475047567450) (lf 2214830105) (lf 2214830105)) (lf 13356277897) (lf 8523800679) (lf 6715425576528734748700))) (node (node (node (lf 2483101701) (lf 8633886968994110799916) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 7305631306099873546252) (lf 97318121808009) (lf 97318121808009)) (lf 52232775721031) (lf 3244331)) (node (node (lf 12013723795) (lf 8412679166894570913844) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 720660609754202138) (lf 12550824083) (lf 12550824083)) (lf 1144037465621479638) (lf 3219847)) (node (node (lf 972861642219094152) (lf 8855491097756464660534) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 999917871512141912) (lf 4765294659) (lf 4765294659)) (lf 925773) (lf 8264961083723387158552)) (node (node (lf 12013887651) (lf 7231754255613330292744) (lf 12013887651) (lf 12013887651)) (lf 129206375243971) (lf 17181884632) (lf 9371972895929856196636))) (node (node (node (lf 188423) (lf 8265060173910305767468) (lf 188423) (lf 188423)) (node (lf 1053944578930204834) (lf 720657311219318804) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1549291054346977304) (lf 3162439)) (node (node (lf 99516071190661) (lf 8634103146174271488052) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7969849211738563002400) (lf 135801968320663) (lf 135801968320663)) (lf 15504023779) (lf 7895909108658213191704)) (node (node (lf 120409073868947) (lf 9371927886321861476428) (lf 120409073868947) (lf 120409073868947)) (lf 55531042021381) (lf 1144046262788374758) (lf 8043744270026546003992)) (node (node (lf 125905424130181) (lf 7969687068957837836296) (lf 125905424130181) (lf 125905424130181)) (lf 114912724033677) (lf 1720444884563640382) (lf 7527091329569755938856))) (node (node (node (lf 1155085) (lf 8634085127377715462188) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 720658410730946582) (lf 846773498580123788) (lf 846773498580123788)) (lf 121510733373595) (lf 3424599)) (node (node (lf 10256777044238889312262) (lf 7822338321638029361206) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1414164371814629418) (lf 8781505954281794551846) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1892455) (lf 8633832914803465977880)) (node (node (lf 8117414157133615939732) (lf 8634103163766457532500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907840311429) (lf 140753663541424) (lf 9371972893730832941080)) (node (node (lf 88859811120682653817520134) (lf 8781541966586139164680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12396716465226540220432) (lf 3227913) (lf 8265096200508301541416)))) (node (node (node (node (lf 286739) (lf 8855464068462118993960) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 5903633720499123699724) (lf 57727112241161) (lf 57727112241161)) (lf 1531272257522515988) (lf 3277083)) (node (node (lf 3288604689) (lf 8265060178308352278580) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011240) (lf 7674755344256643710998) (lf 131953275011240) (lf 131953275011240)) (lf 53332690034775) (lf 3309929)) (node (node (lf 5972959257) (lf 8855419040162426601526) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 8781541996272953114686) (lf 8523341883) (lf 8523341883)) (lf 1925227) (lf 8043591147639215128600)) (node (node (lf 10625756950164750401552) (lf 9371981937213971415130) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564335813) (lf 7986798647) (lf 8043600157037493141532))) (node (node (node (lf 4630814725) (lf 7896026213243641315372) (lf 4630814725) (lf 4630814725)) (node (lf 96768365985928) (lf 8191210129628363997196) (lf 96768365985928) (lf 96768365985928)) (lf 103367511432038939215151174) (lf 3178809)) (node (node (lf 1220629) (lf 9371909858729212428340) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 7969849208440028119066) (lf 103915996881045) (lf 103915996881045)) (lf 53332287299617) (lf 3408255)) (node (node (lf 50031738724379) (lf 9371909862027747311674) (lf 50031738724379) (lf 50031738724379)) (lf 13624713411) (lf 630829) (lf 8855256894083166552088)) (node (node (lf 88255274378863047984037892) (lf 5682263782215928414216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128656552321218) (lf 2056427) (lf 8412490009113151242280))) (node (node (node (lf 9739988966106397196292) (lf 8855355984270085161004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 7969849205141493235732) (lf 24741897609229) (lf 24741897609229)) (lf 15101272277) (lf 3293511)) (node (node (lf 117110136348821) (lf 8855473082258443518004) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 972865487422292000) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15772475619) (lf 8855139800492854706200)) (node (node (lf 18143888236557) (lf 8634103159368411021388) (lf 18143888236557) (lf 18143888236557)) (lf 15369543875) (lf 139654017663206) (lf 9371909843336049639448)) (node (node (lf 125906229436549) (lf 7969714090555602108424) (lf 125906229436549) (lf 125906229436549)) (lf 990906280989720716) (lf 9408965512754617893054) (lf 8264961092519480180776))) (node (node (node (lf 112711552966797) (lf 8855464070661142249516) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 747680008495218710) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029675162) (lf 3359067)) (node (node (lf 12282159251) (lf 8855355989767643299894) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 8781623047872106397734) (lf 105015911211163) (lf 105015911211163)) (lf 61029808136231) (lf 6715389545532692463640)) (node (node (lf 1319067) (lf 8412697199984778100822) (lf 1319067) (lf 1319067)) (lf 56630687883331) (lf 679987) (lf 6641584557038233780252)) (node (node (lf 127004935774371) (lf 5534689831825006821388) (lf 127004935774371) (lf 127004935774371)) (lf 16175079633) (lf 3178765) (lf 9371900844932887904296)))) (node (node (node (node (lf 1204357) (lf 8855491090059883266088) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 7674521151578461880332) (lf 57727112224777) (lf 57727112224777)) (lf 117112149942421) (lf 3178789)) (node (node (lf 1543675923) (lf 7896161325630509187124) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 999881587628425238) (lf 12282405043) (lf 12282405043)) (lf 12913153249393756520526) (lf 3285391)) (node (node (lf 88520954929289) (lf 8855446061760190873654) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325111) (lf 972881980096708670) (lf 12819325111) (lf 12819325111)) (lf 1126030764498763978) (lf 8633886957998994522136)) (node (node (lf 2617548835) (lf 9371972933313251541088) (lf 2617548835) (lf 2617548835)) (lf 118761216065732) (lf 2023639) (lf 9371783744745506291740))) (node (node (node (lf 13221568645) (lf 8855256905078282829868) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 7010438369321756573716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9076798002144061571222) (lf 3244351)) (node (node (lf 46732801187861) (lf 8855419039062914973748) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 7010510433512864399392) (lf 846776247694688404) (lf 846776247694688404)) (lf 9445746397716005191888) (lf 3539327)) (node (node (lf 10537361555) (lf 9371981919621785370682) (lf 10537361555) (lf 10537361555)) (lf 14161600707) (lf 62129856897071) (lf 8412634115505134338072)) (node (node (lf 99517413499043) (lf 5903633718300100444168) (lf 99517413499043) (lf 99517413499043)) (lf 44535388921925) (lf 2056381) (lf 7896017203845363302440))) (node (node (node (lf 10268778629) (lf 8855392013067104190508) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292645) (lf 7010456384819777716246) (lf 97318390292645) (lf 97318390292645)) (lf 1843417) (lf 3211601)) (node (node (lf 7822230220957885309074) (lf 7527109351664846848054) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 450601) (lf 8191210142822503530532) (lf 450601) (lf 450601)) (lf 15772442787) (lf 6715371531134182948888)) (node (node (lf 1279039888305586188) (lf 9371999943915899535436) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14295867589) (lf 62129856913457) (lf 8412724187497681911832)) (node (node (lf 8412526037914533249156) (lf 7969741112153366380552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5302214727) (lf 2105569) (lf 8855256902879259574312))) (node (node (node (lf 918828892453707908) (lf 6863008549512073887796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 7305766419586253045782) (lf 7449468971) (lf 7449468971)) (lf 15101305051) (lf 3539291)) (node (node (lf 18143619768341) (lf 8265096208204882935862) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150619963546) (lf 855777394668585002) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 135805189808295) (lf 7895981166252251250712)) (node (node (lf 1269911) (lf 8486511197877514797142) (lf 1269911) (lf 1269911)) (lf 12027736550504854511622) (lf 2023635) (lf 8264898035527627112476)) (node (node (lf 126455112851618) (lf 6124985642184786214924) (lf 126455112851618) (lf 126455112851618)) (lf 6107603027) (lf 3244303) (lf 8855401018067335692328)))) (node (node (node (node (lf 1597587) (lf 7527082324569524437036) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 7305604284502109274124) (lf 7046766601) (lf 7046766601)) (lf 972894631594852500) (lf 3260711)) (node (node (lf 10403094675) (lf 8855392017465150701620) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 7305631313796454940698) (lf 12550856883) (lf 12550856883)) (lf 17114603743) (lf 3506547)) (node (node (lf 119307817394313) (lf 8855464076158700388406) (lf 119307817394313) (lf 119307817394313)) (node (lf 516129) (lf 972886378143219782) (lf 516129) (lf 516129)) (lf 876645) (lf 7527091320773662916632)) (node (node (lf 12013838499) (lf 9372026982006338224234) (lf 12013838499) (lf 12013838499)) (lf 118761216049288) (lf 16577650871) (lf 8412724189696705167388))) (node (node (node (lf 11074183301) (lf 9371783753541599313964) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 6125039689778361270292) (lf 129205167022243) (lf 129205167022243)) (lf 53332287348821) (lf 3547567)) (node (node (lf 117108525670547) (lf 8634085131775761973300) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309015) (lf 8191147090228696973344) (lf 4228309015) (lf 4228309015)) (lf 9445746396616225063072) (lf 6346382606463792283672)) (node (node (lf 120407060603027) (lf 8043744298613848326220) (lf 120407060603027) (lf 120407060603027)) (lf 8338874188302428700867) (lf 110620845065368920025317422) (lf 8265096191712208519192)) (node (node (lf 95119098552453) (lf 8191029983444245594120) (lf 95119098552453) (lf 95119098552453)) (lf 44535388872717) (lf 140754267373756) (lf 8633886966795087544360))) (node (node (node (lf 106507) (lf 8634058105779951190060) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 7010483406417541988374) (lf 103915728511141) (lf 103915728511141)) (lf 52232909840411) (lf 3391829)) (node (node (lf 1237015) (lf 8264979114614571089974) (lf 1237015) (lf 1237015)) (node (lf 335897) (lf 7305766428382346068006) (lf 335897) (lf 335897)) (lf 15369781444) (lf 7895963151853741735960)) (node (node (lf 88521223348365) (lf 8265123246295321624660) (lf 88521223348365) (lf 88521223348365)) (lf 14295801989) (lf 141303419363537) (lf 9371954879332323426328)) (node (node (lf 56628540153895) (lf 8191210127429340741640) (lf 56628540153895) (lf 56628540153895)) (lf 7449862223) (lf 3227907) (lf 8855274917277769089064))) (node (node (node (lf 9961593105863934033926) (lf 8043600170231632674868) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1450033) (lf 855766399552307222) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3408225)) (node (node (lf 48930482233367) (lf 8043744286519220420662) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107373) (lf 972874283515314224) (lf 12685107373) (lf 12685107373)) (lf 62129454243941) (lf 8633850929201975492632)) (node (node (lf 1826967) (lf 9372026971011221946454) (lf 1826967) (lf 1826967)) (lf 15503909063) (lf 1859763) (lf 6641602571436743295004)) (node (node (lf 26940786663461) (lf 7231790286609372577804) (lf 26940786663461) (lf 26940786663461)) (lf 14295916691) (lf 3162391) (lf 9371927866530652176424))))))
set_option maxRecDepth 524288 in
private def p18038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f40924bf5872a049234cc699046d2fce2ba85a497e30a5c158461d84e618725f7c01700b92fb626484de97d7117409a4be981aa037405082b097cf15342a584cf0a352f96193837097c3132428d4bdd8582180a035c3bf00d52f460f28bc38c4618e42844bc1885a03a25d4c32d07011a6634c8626974313b4354c32706e51a9e1ac84de8d4b0fb42b540a7803a029c15981d88d470b045e086050c051a8619983310b051a7e0268b9f0c05169e2e885a68d3717542d5411b82362ea234ccbb317810b4607d860285930b242bc82d08d2f07a4349cbaf06e515061ef854083b701240ed45db8096176a21dc0c708750c560248314846b018c11a469187a62e82027c279009d1a3e02f8bc280a30114028404d808a0132029c04500a504c6030813083c701240f1413380c204ca09ac06102690dd6025837486e7012c1b9406980be01a21d1c06507450dc6025837086f3012c1bc437780960dda0f3c04903cd07ae02481ea83cb01240f241e9809207a2074c04701d1039602380e481cf011c073406b80be01aa11bc063046d17362d685cc8ccf1a8c33346118d52184200ac6a100291a36350868c8d0b1a945e8463f8d4a1a4a31ec63f0c7918d631f86348d071a1434146758d0a19d2331c6850cc51a1e34d86868c7318e4348466d8c7219b232dc6390cb519ee33d86988cf319ec34746198cf61862335c6970cf1190e34b866a8c631a5c31845df8d4e190a2b8c69f0ae100562ef8014978301245ee40e3808e038a018c03100b92e162ca8b8496db0bf45b64b6985fa2da228cc5af0a31173e2d685ce85eb16cc17a45cb8b5a172a237c5b108dd146e2d7851a88e316c423844738b6211ca236c5b108d9145e2d7851685f716cc17d42f78b660bda179c5b305e511d62d8847482cb1354011416382ca16f40b14b998892165c2d1463780920b0c5e045cd8a8a174c2e64621820218761608620862b09e41728b99062a1874350863696af00d45ab45f7806617da305c6a50c1503de04b80f701c51e3600f836a8c07011c5e045f98336075203fc5f900fd12fe188878c87df0fbc25f45f7822601722f9c04500fe01142f985f70d4a1a842f28603009a2f840714be38ab20f9a5f0c1fd057607d25efc5dd0bc92f761398b988ca71a9c3294bdb808a01fc2f986a50bca014400281da974701fc5d180e4902b205440b853d1035013e030804e97b30b0c310404f81320b0c5d64007808a001c02745fd8bfa01fa5ebc03d00e12f5602280fb01c92cf62568b3c97a7179c32c4bd18be601fa02ac04500a92f3e03f85f30d4a179402841db83b6079234ec6a90d3a15c23e2c30f0f892f36022804e97570114014804e974312b41f445418b8615042a8828c8c4301145d5867b0c42078c007800517412eae02285eb0c0e2eaa5e5c24b05112f260be82ca8c8b1a8432246518c7219425e3c19d03a12cf603f83e9167a17ca5e2c34f166d2f0e022808100d2013c2f8c5e70be12f0604c80e2846b0b9411a4bbf87f2123c2314bbd891e265a5ddc24904d118ce3548632972b09845ca4bb98d5e19c63548670976f2e9431345fb8bf601fa334c6690d0a1ad232fc6a90cbd13ee2a584fa976b162424985c885270a4c18982e88c4b1a943124bb38d4218722f3c6a10bcd2eb6023807f174603a25cbcb9705092e5601d80708c3701245d645e3806201c22edc61b0c42176c2f185e50c9e2e525d8c5f700fd2e565ca80508c971a843254baf8c4219ec3274bad833207925d5c04d0006038a5d4c03300b92e9e5d1807e973b2e7403f4ba58d42180a5d1c6030d4217da5cec5f9169a038a5cac00706e517fe35285fe831f011c0c74647808e009c04480fb0c3f013403f8b950bc9183e34b860e8c2b0684124460d973a186a2fac6a50c351786353860c8bbb1a94323418f813201fc2f985f50bee176c2ee85e10c2a1834301818f0266123c07246058c0a1a5c30f4ba181c601345cfc5ff173b1a942f24b9b8bc618820edc62100fe178c2fd41d383a600640ed4b998332078a5cbc07f0c522e5635285f2972700e40384b91833607d25c7c5b50ae616925c6c19b03ed2e2e1ab8b89890a106a5c3c1a3034a160a5c2c4510b452e0e02d822c97030624259456f85d215bc2314155825e05525bfc30501862df614b82b296f711242d44b7988922dde2cc85a896eb17542d1468189660fd43408b738cc2103a5b8c58b0b912dbe18080c316db0a641594b6b87c215925b4c29901920aca5b3c3f7081d184e30986618d4619825b2c03f03a92d8e2ca85a48d5b1974337c6ad0cdd2d8621786658cba1ab433244d9803a007c26c45918b22110c070843096bf17442d24b5d833e06745a74b5b969e2d660ce824284b7067412d824096af089c02e4b55866a0eb25a9c33507652d462eb85aa85f316cc17f82f8969f16cc17c4b4d8d2e18125a5c2fd05320ac25a4c5930b2e129a5a3c0a308112d162ca85a89687124425a4b41813a035259fc4570b55169e2c985a6967b1a9432a443b817606dc0114435887615dc21a4b3b838a139259cc32f07820eb259bc1cf0376008a59ac489060e16fa599c4890b7d2cc60d082408d571ab435543ff87fa0ffc01147b18f62148c40b81c511a11ec65988829038a1ec2598c1c103961f02173c293061a0b9a597c1a103f52cb624783f908c1) (ReplayFast.packedGroup 6 0x27c0694cb38ba232ca612c671184934be1ac89a49a5b12cc2078185015e31a2695c58b0622171a694c28704510cf619e8d27865e137a692c24900420eca691c359194134861ac84e49a3f07042704d1d82ee0b3268dc34119411ab659686ad18c934662638d0c983b307464f4d178382139268ac5870a6a1712689c1fb0455344618b82cc9a1f08b412b822a9a1b165427c4d0b85b60b4c3eb4d0985b60b4c3ec4d0784f218824adc4910926256a682c5330a7a233a64fc3f7193d25de24a89769a07153c2b2466f8cde19f225dc5d9097531860b98cba896f124c21f830f031631821f5c3eb08ae12da680c043079d33fe1b381cd09c533f629a8c8099f70d642714ba7808e2e9a67cc43d0b5133de2ba84de99eb04941c9812099e7069c1244cb38b26172a658ccb1118e14744644cb18a4a147c4684ca38b6632c2053c09d014d001e04680068c43082c3104c8980be32ca643c049190d320e1e98c8298030f74600463784f218da2fec0490bf930b623d8ca2835b009c0d6427587ba3222035c08700d508d613a82348d230244348468f804a1a3a23fc47f1859269624489a48407022c1014c55860a315207bc04701ed2cfe2eb8b3e99d70a646754cf188de16045a74cef87c612c2676c45b0b5533ae17e82f299d315fc27e49b181f626c2673cb9f1799339614c82fd05e9338e1108b90964b0c9c1ba45498a2a15222edcb250bb5078e0cb820103c533866708ce30a4e14944a74ce399c22674295895499c31474290851f12a1337e42a852912d9337623f841c99b7167426384f899b3089c1464069804a01a266bc4af07d1044e019809d0226035266ac19d03a9334e1fd846e89a7134c0114cd18a2a0372667c1a1048501a604080690099333608580890099332e01784dd0691332626a83a70a2d32f60cd81fa996f13bc65b4bdf87ee10320ffc19703fd096e175825a965710b40724a9f84da01fa4f4c4df0afa10822fec05f04da02142fe423384660b9a30dc2730c3507fe0ff8cbc935727a41dd89aa944f19343258b4d176200240724a1f898e13824d8c27917b126be4d78a9f02a2289a4d7c153029a287a4d2c06f079d268e4d189b11342053c4d749a3934626940a889c29347054c0a689a2964b004c0028bde95e70fd420649b7820a26da4d6c0fd13592bc64db80f9136128d60858109020228d2074c1eb0c0a03a2575cb2515e22bac2748af2964b2cac59184eb16492cae27684ef1655331e35a86830961331631e86b698d30c1c6344b33860a2cca661c2570511330623e85be96bf164c5af466587ea33043328590998302d46324cbf8c9e19e428440078bd219340038370997b09b40ed45db8bb6079265dc2ff05e932e60cb8cb784f607921e2c3c5196b0cbc1d64cb384e202145d84cb180e201d4657c301166532b604c80e899570cf42c145118a2232a619e83ae994f0e041cd4ca588a22e2a651c3a90799328626384de993f12442304c9d860e01bc1334a85869e0d84011478d802e1e3203bc03d00ed1836306805094e3016c1174a1795020af45384a13950a285c1db8a12950b0ee41dd8a84993729f41608ae294ab295408589b48cc7115c2d145718cc615c264cc4890795325e229841c95b3150c2b3424f9462093c56c4c9387ea11042074a9d804a013250eca1d192629040a88a24943b287454e4c958922118a51dcaaf158e053c5164a1d9476054c50e4c93829a053c4fe4c91834207da647cb9f01c506a60cd822103ed069e0d381a90b0532362c181a9169d322e338867f096532262778376974702645d140dd875e0ecc23d80dc990f09e45d84203810a023c4d241ad8406065c0d64c858206039a641c4ab093132062c385c698ff095c63ec19d048131ee00f8c7307fe035263cc03500b9301660283709773281c08189ee951b2ee42314a8b95162a342758a688be313d40fd40698be201a263bc097013227c25d1c047174531d6021802298e71344638c59d0b0531be1ee84e906e52e9e5d380e698db0a5c18282b298d70bbc1204c69891201bc0b64c6788b22d42535c2bf14d531961fa843f081d316e1fa8c5a98c7124c630cbb518bf12cc62ec6830d69316e21f8bb5081e316633086b098af0c445b84c5581860aca629c599080317542d240dd880211ba06bc0dd002e035a628c4c90d4d313e308867e989b0d5c2114c4b86821032624c41b0afa137a623c3fb171531161fd841a988715dc2d14c418baa16fa61fc5a30aea138261ec47907f6107261dc493176a0c7c2594c39875230de2a68516986b071415a459f8b3e0b32619c12b02e2049a618c5d90b7d0fbe2ec83ee985f0a5c15a4c2d889e106a615c4c90a2d30a623d83a908d9308e23e8c22984f016c1cf4c258cfe12c2611c14108dd30861ae84de983f13340114c1d87ee2dce5b98672983703342104c19899a132c0114c1785fe16fa60ac1c50561304e11e8518982313242704c0f847a0bca606c5450ac9302e024864f0c962e6c5d8800b03c9302600b81d0980f11ec2394bdf86e62f7c0284c0597be2f32601c5630a9130062aa84e90a7d12f615f80e2897312f42dc84b897ff0b0c071469984e6066417282c30d31135e21480e882cb135c0b24bfd87020e6219bc339066e160a5fdc3050561183630681e48c6f0b0c31b860503c52fe6013805297ef)) (q (ReplayFast.packedGroup 6 0xcec1d64dd38b020aca6e1c3051b8537462168ba29b9f132428d819d1b7d1b6617286d89b9b11f4203813f075e11ca6e5c3af1b5d370e59b8bc91b8537262ce8dc790d6160a62ccc5908211f863ec830d0fc11f1618887c49b8b36fc12340a9859e02a42c14dc3817a0aca6e0c4e10afe0ac26dfc2410a3536f605e80229b77132428d8bc709c12f2614d829d004521ae1508bc890c705fc094485b90d6218c247885a97930a8c011495b97920b3a3a4c95b0e9104de09b80b90322058a618c13702c5120e2418c30993301bc64c4db981860ae246dc30f0622236a4afc31d063e2af2399c30d0e65257616e87c28e93257424a895e8e8f1d1c3a884950e9136de3aa848f0e9d2bee57d831d06422b2257dcafb063e2afa6dac47d027611ca3d9cc710f660b6436a40a18142028c2c14db389120f326d7c47d08d9342668487c29a4f245c48a85030f9d33c6203846e85ef0c1c11e8d27028211f4678818105ed349e264823d0a3636bc69383ac9b630b5c4444daf899208f428c830700de32bc64e82690ac236b60e0828c88731c84169870a886710e40bf84329b27367c15848a19b2622821f7c45707dd36ae2c484310b8936a62ca866288b3175c22c85a29b4f1664331c5d70cc5325e0628c968cd301d40b444d389a2134a070c58901c2315c218c6690861367e0d981c300452a362ce81f109a20df427e43f98b120fe424a8a8d0b91366622d8b749b1b0b643884c5f98be17226c4c4891881352e2ea8d4a9917110c6458b2c854b0a946c4894e91971d9c16e88ca889b11345c04d8989120a942d98301188221b6436851d0a46147c4374d858b3235fe22d85a8998b331419149738922124c4b94d4785ba22ba646c5890b1624023a3c49109261d1a638c2dd05a60b6c36b4bc58b6632346b64b6f8aee16a25b5c2dd0ec925261808d8491db0b74278c2d30e49077e0ef84f090e70d5c4a2446397be118a42ac70905a61c7a2c8c3f9091e16445df43998ad62d5c1cc4337866e0e02422c4df0086074241ac45b0b4d0a9615283011b310a965af82a4900b0b643e7466185ae1c9215bc40306f60cfa152c8350602198415288bf05322dbc60a875b05be2012152cd890cc221140668835060221342ea8b99056e234c44e88ab054a10fc09688ed0ce519866c48661108919ce33f86af16d519866c689491b1221cc41a80cd1a8e198442a42b786020a6415b8d7f054a137c5e284e08cc32dbc330843d088a31c428e867298e30c0414c82b71afe175415284df187e2f1609e8bc48ce7148439d4661853231c40968c950ce619846cf4da5838a138a638c30118e1367e1fb83010532367c2074da3853233ac6d0c179169d0ade06581cf056d367e05782b297bf19cc3308bde9b3b0e4c1154b6b8b12124c5b54d9b8926345241ac301106a36660a082a49b2f0b4c4874d9585a624426c9c2d311f920d641a884d1b1b36341ac8d7f09bd20d618085b31882122462982d31069353e1b084e296f7165c5bd42a78baa2e62152cc711a9e0a941538a849b23131c27148ed8ce2325241ac8ed0a5e148441a48ed91da148c41648559b2214bc29088549b2324ec291884088c70fdc2314d8b80ea05aa638cd8b16b6138242fc4c718e1211642f85210a46211264ac3f7192925264a485210a46211a4a4c9490a5e219a6c7c1c709c935fe26684cb1afd337e66f851d0a46215a6c6c489003601b41b38c249b130d646c44d8b8afe13346b64d89860204e46a74d878a9613e26c2c299019e0aca457cd851172123c4574d85892612444514d8387e20e620b3c17302cd04860bb81209b0335ec17a4d7f860235ec011813d1ad935ee15282a7004530961d983cc92af0c64166487390e61484291885090e721cc297895692ab2554291851d10e926762478c251659213642685210a46147442740cd86ba03324c8c99d1322148c430499d8a3a2672066c48713d203346bd84de928b121c06284530845217e42f852f128935f62cc84510b5135ee243857d099a132c05f84209a9f137c6a784e49af30b4c16e87268eb30b743ac4d7788b62d126bac43d1703165c2d4499f887a2d12340c43f0d0125564cf852910e521c62498b808b2319cc3338590909b21c42938529109921c64aa852f10e12676294885e90db2674294852510d926764ce852d10e125be248896e9ae7175422885aa9ae30fec6524d6f86222ed26b6c243169d25d624a89749ad715fc1794d69899a06d42704d67899a06e42704d658af21002135c28704d52dae2e28b6b096132be2d98cae9ac714f42c385c49ac3016c1ce48c78a56231a6afc83910b603843814d5d8b2e160a6adc5790afe13e26acc42d1411355e33c864e9aab124c2e24d5397e6137a60fc4e509c20d9c60f4d418baa35026a8c17302d1353e2bf8b5a9a9b165c5ba4067879e019c0ab4d4b8b3a16926a0c3ed0ac9253e6a0894e99570cec6554d498b3216926a3c5230a42207a6a2c5d50ac9350e2ea8b62929f253c296852b1099253e436852f129d3506290851f0a4621225b5c53116d534fe19783ae9a7b0cf41d74d3b950a137a69cc407028e11ba69bc54f0acd1a0624986809a6b0d145794d33866a0eba25dc16f0975305e2d98c169a63062c0c38756817f02fc0114c1b83161b324b7c49312dd0d9624283651835034e20d842108aa) (ReplayFast.packedGroup 6 0x2c0c08a0907be09b402481db0bf607fc5cb8195033219ec4fa824b13f214fc12d8c6b0482143c1768d6c865713ac566800100161832192c9ef17722f62142c21b0ab209c40498325050a13a41e8832b0d2a1992195c55904e2024c192828509d21a342968506864b09c41e8862b0c5218b4325863f0cb631bc6008be3064a0cac28783b5075e280a175c2eb060e0902492c2b116fa231601f80d48ec3231416e876091c714bc39b4263850e098a470c937061a249241fc921061a24d241cc311061e2382415c311061e238a410c82b10720c3441f47338e661c722cfc59f03f11c7638e8730822304444e7810114c5044608889b68f0308d45db8cac8b3f32f41174437886e167a3bfccd710421e0405a877e904302c4059882099af1bd435f80b70dd912962e984a494a712241e443bb99ae294c1dd8a0499af0efc1db8a02846f0b9411b4c9b885a1fca5e9cdfd09ea00841c04bcd8856039a5b9c3d119ad2bc602080da959b09ec1078bda94db2d3451ac5e900a524be04683e917a62f32323c3df0c8d24b6008837083a729b464d419f833e074a3bbc77712590fde1fb8b7308c1237e187831111bd1dde0c681870eed24b6370818b0d7923f647e830d1259241e497830d120d26b651a89ad15e128fe589831f159928f60f8822c944700942868a3f0c7217b24f3c4ed13cd05460a88a22935f26bc51e4e278b761692674c57919d1389628586390c45388e4fa84dd13fd31362288c4c9b7306f46dc4e21880a2d8270fcca506ae0ff46124e1d847a0bfc039c07304d1098e18181bd04c5383e5a58b6d007e163a6eec2590bc536de29287188c8317743204c07803a07ea3a3c7471b6e1d7a2c7c23d047e07520efc58f03bd2d8660385cb82f611b211cc23905f1166e1a28b60894b166c25285ca93770114023804b137511e62d884790b7d10c61fa8589176a124c21f843099bb00ec03a4b6195e60fd45b04baf899e3772210c4870841286e15e8bae82a7054c0a68a1a975f09e40f44a4383d22ebc592469789da09e434b4a3f81020142211c485084528f651e8a00947328e44fb4a3d9486053c51e4a399472053c51f469393fe27dc50083dd032e0c9c34949c7864e06641ee8692843b087402a49bd81fa042c08789bc834f069c12049b5936a271c07d8a5899532e9425e49b5821a03fc4da444f889e33724d6c107030a28d44d6469993fa27bc4f889f70d3227e2605c7110e1a124c38d4c05834207d2428c3350701212e2758cb90c4618e4283484389da30141b9481f98160dcc006801303b51eb60c6818b0d8d1e8e3d687a3030e1d7a3d6c18d03161b42332c5290a4614fa22bcca908e634fc271441b8752301a16ac09d01e5038624784b2814f029c40f80e10b4a16ac2cc882d0836210422a82d50de5106e07085ab0836115c423441b81c216942cb8843014e207c2cc882d0b562d7c42884930cca116c37940e18bae211c2ea884f0b722d7c4288b7b108603844208451168a16a4425857709fe106c1ae884881c3124c2c4884f087e383c32f8af3109a14941a08bed1091029e053882d0f5a2d7c4288e19109203842ea85d7109e211c27f831110962d1422d8449087a1bcc421818d18c503865af8851014e20b42d285ab0b2e10f44218b3f08b6114442386f31082124c1fa80e09c33071470c82b10b76386e5f984e09c3315fc2704c159792008c05d82b28f5b1eb405382d71059029e2cc84010b4a213c2dd8bf1014e1eb470c85031095029e2cc85a50b762fc45be803f0802213c14b8c15109213fc4258a8d03e2367c05382ce9c3316743d68e190802213a70cc59d052e141442481bb0b4a16d42dd8ca110be2df40518a849c2f033c6364ca98afa32a42394e158b6211f462044378b0215e421b46b38b7a1072343c6870d65384e0e28bf09c230eac2364dd78086375a707c67f0d5e12c42aa85c49a13342416d82d711152f8e0498be2979f01145e74b9184462e42706c3b719952f961ed8be49c170f442158be49c1314542a54e078992347a702c4c90a3115162a2856699a711e46694c13899e304a64bc30105e92efe0978bbe8137121c64b40978136025c2074c3d88a630f2701c3f5085d29b615f82bd14d9380632f8af2981f0bfc6074dff847a33aa6b5cc13047a35aa6fec4f503ed075e0eb81d51bf70c0c5be43eb89020faa6d9c06f1b6536e61828db89bf317543524cf188fa33c2622c479188931ee0108c7a8a8309f42a04c05842a32fa5cec0471739063e030818e944f011c513469389de1a4c65b400781f6001c5a68bd50022000c6024ba380c22e8a6fbc483054917262588c5d0b9137d618181bd056137ce26f8d69150937c618185be8c270fdc059840f0c2605526f7c18b09652dc62488b709bdb15dc2bc80ac86cf0d9c6c74deb89960d5426f495f92be2be41908ac6824304840b142c9859208842708de98afe15d4166471d861e1c726f3c17b08e537962ce84fc81b3010406c4de382e6058a6f0c023027a36026e1c1cf1b85327e0b98ce497bf2f7c64f4c73852e31ca6efc2910565120e2d98301090537762a185188adb15b42e44ddb82f6060417a482b86220c3c41542e9861e0ba2678c13f19e136ee26484e11b76376602184de80d700ac0354845833a091a0cfc57f033e2112604c01d1811375e19780229bab))) (q (q (ReplayFast.packedGroup 6 0x157218ac18114120f7c0bc89f100c231dc4d0808900f2374418a8a0080f301e450541ef8a620aec0fa8c0503f2066c4fc89f500c609dc1b9821503de26821b9c2bf13f900365138ba700c600344fc837909ce3242168c2d113e10dc60cd89f4842f026403082bf173901e64d0807904ee09f413889f913fa27ec0d0817302fa05e40c089f313de27c463b8a0901f60c744fa8027042e013434f85e50bd60aec2ff867903f62f5459584e70852280450383851c46141c1c4855514090c76671831718fd0c560308ba30be610a40148a0704b70e144ff421582e606044f98647141107be0f780190126017410a8a01071a2fda10ac01903de01740d089f9141a09dc27383dd042a0ddc12d82ed82fa27ba12dc0f5012627cc06f8a2701222fd4502421582fa0dc44f741eb842a13d40f54215884a00841c081eb86e2280202bc9ef0126089415d81f709ce015c02e80f5024a33d41ca838d13fe2814500832707a20dcc3268b4d0c06039c4f8842d02f6282202bca0b006a00dc6c88037006a388c4fa89ef012627cc11280fd042a015c37141ab812627cc16282f880a3084c4fa402f81fe12bc4ff802f00a228041ea81ab134224bc2aa8a0a835702441ea855d03560894146855107d2196434681af03ee282c2738e230a0d01462158e0b0c9a194432185ed00a2268404989f3095e03fc22341d7812615540eb803719ea01720ebc9ff064e096a08bc215141503a613280939416011c0748a01022e07ac11189f5012628140eb82ec83b70afc4f741d783b627fc0748a0102e627f430682bf03ad0bb61ca8a0683d703a450081170bf6281c0b989fd03d605c44f7842b057e0b1e5bd87ca83d7045c2fd8a0701d228042558a05072227fc02382bb03ae27bc16385a883af10ac0f586090ca22f9429f411781d228040238a0b03fa085410d89f513f600d40cd81a919c615640eb8a0507223282074c0e9022e011c0b98a0b042a086c4fa89fb006a06a467184f7059a0df4435411783fa282c08b8c79042a27d2074c1710a7e03a402382ed035e37f2176c04702e60a3c4fe40e9808e05cc4fe80e9051f089418e40e9941a05cc4fe85c3091a27bc2fd8a07085217ec0238173035e07dc0fa84f70b9e10dc3fc4047808e281c07481e3871a2802074c60d13ee078c0fe8a0b09da011c503839313fe0c9c0ba8a0907b60dcc3278b9b0c9a2d3416081e7001e2f02023c1e303fa27dc50581db13fe011c500832702e627f40ba8171141227bc1ed82c30d2d011e26b804703c607f44fb84ab140203a44fc8273033205c40ba817302de27bc50489fd13e21a6421482c3093e0c5428784e70b82153a023c04703b70e4c5038391070e28142558a00808f282c4fb8a0d09d609ec0f181fd051e0bb411389fb0a161a242fa8a1b03ca011c0ed89fc851f282c4fb84eb03c607f42ab89fb044e27d47118bc31971078e4fb8a0b03c6283430289fb051e2d5c02e89f5006e0814711884b0aaa1a4c26bc38b14090a3e30289fb141613ac13d811713de083416081e90c4618e4147839109ae2812147c4eb13fe142c28485510aaa388c1478a0504ae0e2c4fc89c71401181650584eb04f608242ab8605022e27bc1608e2503d118163028a011416155c1048c79070e0bb64fa8e231095078e17681e313f5181650582090bf6281c13684ab09da28141c889ff0c0a045c4f7842b0582290a302ca0b041217ec50384ab140a0e44276826d18f227d4711819717a117ee505811f072a31e4502838d13ea024c50042ed94160bb41ca8a05071a156450042ed93ee281c5058175141205c44f78429051a0a242b1824b140a156450080e902e627e44fe816f03320b0c3c089f08127024c25582ec89af155428544b9871228120f5c42b020a039a0f1c17304dd03a60b989fd02e209e40ba816f13de28241618c7701d2181c5cd81e313ea07ac18ec31d13f507ae1138cc281d3135c1c68a06808f023c4f9820700f207a415e817313f9002e02382c300162ec45d68bb3001e07aa005c009001603a224fc1eb0c0a32b224ec3d316790be618f89fc84cb0c7c4f9424d8d4231d2108c4ed141506be0cd89f50342282c0d2838709c6388c4ff802f07160e344fc81950422092c0d786170c4a09340b9816f13fa08d44f8424d940a281c0d181a1004227cc25788010972127424f817b03020e0440882f913fa07cc41c42118336068450581a5070e138c711828913f227d44fd8265049a08443d7455d864227ea1b8c1811ab10a160cd822303ed09be18e89fc81270c9c1e8809306e205c44f781751ab1024e26e802f064e19242ef8ccb076a19442f6864f0cf201444d0855913f61574049850680a3023402840938c960f440258093050a05cc5d8826f13f915662558a07072627fc193811f07a22d5c4fa8e23042a210c4fb822500ba00640fb84e7197e0dca255c62b0bf618a41b7817113de05d450484ab0ab21824082866d088d18a61e8862906ed18ae1e885fb06e218a6215860d82e227ba2fdc64d169a15660ba817302e228244fe816f13de31dc15f8bc08a7f05d450442ed940e0e4c4ff428589ce01844f880651406018c4fc828509da28344fb85150a9e152430a83b1199e174c2338c1684b713a47118c6f1aae141a009c4ef07ba192c5d98373002632da0ffc38b1401076e2ab84eb0412) (ReplayFast.packedGroup 6 0x27dc023816f02ea05cc4d089f1141227f4046842d009d00360028a0507a2000c4fb842b001a27cc023816f02e626844f889fd011a013a006c005140a0f4404884af001a182432d83e50a4e2dca002c00313ee282c1068004801b03fc00189f7179a014c0074005801a282c00289a1000627dc01789ef02fa27f402b8a1a805f01ec00289a10126003401789fb1416000c4fb80df058204945ab89f5032e015c0f3407b800a0e544d0400d8c46194450580051342000c4fb839507160e445038a0113fe13b4592842708560034504402f941600144d0809313e6000c4fb820904da023c1ca838b0722281c50089ff09da0c9c40f802f07b6188c504865102fe0dd421589ee80af13b40ff400d82fe27ba002ca0b000627dc107800d011227cc0b8816f02e627bc4f889fd05860f5402b8637169a001451a400d801a000c4fb820f00f62804276881f04f227f4074812300a501ee1ea807a81d305cc0be89f301f627ba03dc07b1406019400680dd140e03a45d5825a81d3019400189f70bca179c2ff8c8713fa05f40bc89ef17ba27c206ec00313ee083c06e8a0900aa17942f385ff190e27f40be817913de10a40d1407b800627dc10780dd001a0e241c1843713fe015401485e50bd6182c33c807d141a0264139826d13f227ec28a807b1805026621b800313ee012430f806113e205dc0bc80e880fb083c13d832a80f7139c1c18d3316a60f0c03d819d1c46142203dc45d0492090c171814513e211bc09a858101320bb465d400d800627dc107807d141a01ec06e8a0907b6280400685e500aa0e2421b40dd800627dc0bf818102ea27bc06e89fc80fb01ec03e800313ee0f7c1b88a0902fe0604074c32513f900be03e800313ee13b41ed81e9141205fc0c089ef001f0b0c4fe400d8bea182c2ff807d000627dc00684e70c3607940f489f9032a003c01789ef058627f40b9818113e628245ea84290712281a017c17702fe27c450483d914060cd428a824907660b8c5f5400d8bfe189403d800313ee00bc4fe800d141205fc0ba89ef01bb26c44f9402f82e605f40bc818113e627bc63b8a0917aa0f6421288511405003603d807d000627dc24683d914060cd44288389064a05dc4f880dd19a2143c4fc8199046d000e006800313e6024c0b883731341000e001828f0216003600685ff005e27f4132817103b6015a03cc9f301262682017c00d0bfe00bc001817d02f2014c4f78c77140201e40728a0d03d617c2029c17d02f206044f78c7716562822006c0030bca014c00689a080a7282c001811700a227ec1108bf913e90146045821c805f000c01789a100a608844fd8a0b011601442f2821c80a300bc0018053134208844fd82bb00a1014e01789a10576045c4fa802700a617942ff803713fa0aec2ff826500af05c40b789ef0c0627c2028c5ff04de00de0b9817d02f227cc16889ee805f000c006c093044a27ca001c49f022e27bc0288a0d001a07bc001400d805e2804074800c805f03b404989f3022e06bc25c400d941603b415d809313e6014450689ef07ba00dc02b89fb011e09c4017800c806f014450681170032066c02e8119072a075c502400393de045c4d083d5034202240018a07006e3214091cb4d0bd20152028c9ef00a2111c0748101134103a64f7809301fa27ca028c9ef022e00640d2819b00a2017408c844b072603a450584e31c461fca028c9ef134206ac4d089ef030a03ec0018a07024601420d5c101034327cc0b989fd02ea28240b789f1034207dc0fa844709ce0aec506860307be09f430382170cf6022c18a41a193e605cc4fe816f18ee27c40ca819b034227d44fc8251046a32a431340039342045c04480fb00062834223819b13ea009c02685e50bfe0be40bc81eb034731dc0724003934203ec044811706e207bc0d180010006009c5ce89f504e209dc17c89fb063a27e20d1c0fb022e07bc04481a3009a002464741a387aa011408b808903de1a7c30f89f104fa05e44fe4037940e10a425e402f830a037c212811701d2281c092842b00ba280401a803707162f4c4fa8a05005e2832074c38d140210b4504818101d227f208cc093024903b608b81f903ea30145c88019034606bc02e8a0101da27bc0498cf5024a03a422589fd141636440c08e2319362822076c9f902fa05dc0bf80ed023227f44f882fb1412281c17284270fb5045e25581ab1722045a0d5c4ab050a06ac4f7428589ae0a1425544d783fa07d40cd8116850b0a140f980df1416015c10d89fa850b0a1408bc11713e912ae505821f1341111e0fb8dfd140207d415d84e7095628241ed849f13de10b4223449f82fa05c424f44bd941212ae0c084aa8973015c2ae44ab82ea127e17c89f280a326840cd89f5004e014424f89fd02e605f40bc818113e627bc63b8a09011210a40268b9f01c9127e4d0819b00a206844fc81a30616127c4f9816f13e20bec36c449f86160be2223c0e70c12194410a4437940e2ee4086817113e50f5608589f302e20dce08089ee86e30f741ea84b914010c562a089fa842b10b41bb407983fa08540b989f300f203ec147c225134108564fe828f134204044d089fd04fa0be44f9816f02ea27c450483df042a009c4fa8221042e022c4fd421582de31dc0fe8a6d097901e60bc89f100c208944d08079062a08541b84225844a)) (q (ReplayFast.packedGroup 6 0x101c202802284470cec63941dd9426077450a83bf151d00d6111803500ba36145c8421384263332091c417168d03962158103024603921cfc10101f226ca1c5ca37021226e2161c303037a0ae20dfc1bf05861e5a1c3c8c3092a22921bcc975132d0dde1608a7e86eb02e40b1437381621b3c05b871886e31cf43a7859b0ecd0d962e98544865708f47024329884e10a453b432587962f5c1e440a78a5a14ac053408988a6022218ec5250f350c560c484450c250be6292889e85db25b4290893c858b19dc33a86350d6a0b12174c5270a4a254a172c51d00890b4600f801b01b50b2e6b38d3a837f0b0c25f41b1836206fc011408181022a72162c56d05d10b0e187830d0f290aee3558c808547149444a42a19276147449e428f850a149413b4285850a1ba416e87c0850b0b6c16f87188443088462b427d923e147c493427b84f61d9428f876a84f7149428e8762830f1cdc292873a81cf039c3d081870eb509e65b588c884ef09dc3dd82dd0dc509de16f82db0e2509d641c883e84e705bc094427183ca11ca137c313176908561ed821484d716246aa4265874a388212dc485189908fe2eb83ea846b0c046f040a9854602a210ec51516b104365538ab5021a272a073c18d1835011602285d111a61754468821d047e039c46685470f7e14d42818b2908b608d2128c4930b9108d616f8716817f0d8c6f584df0afa13342108365017d01166768717008a1692110cc5d1bdd087610e8d751155087659f88bf087e227421e821d188e224c622835d118d087621e8b3f117e110c38b843f113a22d41288893046a1a6c4698b3f117e23441f182210d6a1a0c5a1818b0f1208744a24251887a2cfc45f843f113a0d5c5c585770afa2dd426f8cb0847f234465885271a46224a11bc39f17520e7211ac43d0b4d08962ea8cec8443234c59f88bf1b3635dc466421d86ba32c210bc3fb0135078660c84de808b166402240e791a214a42938cb1104e224c026c1c11a41011616c8886804b11ec1d28353079900460408025009a17942ff85dd00be01141ed8b2b085a187c00880e703c20de2108c3011c2905561d48b61080e03540208039185900a601482ce81c3055462780e0841f2df45f880c70bf1082621f8c6283ff10fc69a41f5861e2ed20f7c1650a3507ae2bf82a3054234ea0f4c3fb07522d820f3c6af0c6619c42b741e58b9605220f1c9e50772278a0eeca131505076e00c801d01a9075e06580bd09a5075612b8035044e31fc5b68bc6835f00fc01d816a835712cc33784608347146c1e28268834300841204199803a005c0ea4197847a0bfc1344195837e09aa08cc5af0b7d045e6f98d6918322a146c74111898e353a076c03f006a049a05ac2971be902c605880b3016a1e2a058c79d0162227a074c48f19150376247897e814b25c42498982813326144b989928127024c532810113a1024e08580fd137d02364de811081130d5c211407f8aea308203ecc1108ad01ee11f8079950a2fb2031c3a90a35015e2dc8071079901562bf85750595014e0e08a1e809f1c741888732809305e46f140478ac60a2a01bc19b049900be30c85ea80532e1c0fb400d87a21aa2005c4c909c5002628a8248800f13cc27b8582800b0a8c05282c51976333c17d400381be0492000c005140a00041e984bc80030014502800d005227cc00189fd02fa05e40c089ef18ee282425680fd0002281c21480e50c12196c348852707c9000600089a1000e078a001c02904c9000601489f3000a2814006800313ee002c0308001001227c40bb817913de27f407d8ce717fd002e0028a05001a002c00189f71416083c5ed827913fa05f40bc80e913de27c402a85e50bfe2f72014c005140a003400189f7008e05c40b989a113de341c4fe400d811a024403c400b89ce001c5008005140a000c4fb800d1342024c4f98387071a282c4ff8a0709d612bc506800b000e28040028a05000627dc024802910a21094017807f0d0a19ac32a83e5076a2d5422e84a1092e2822017c00714020cd400189f704f209cc4fe89f902f206046684029800a281400189f70092280c1dd832907ca196432b86550c8a194c3428e0d074609cc13689f50a1e27e44fd800f833a095c121400d801a000c4fb827903c207744fe80e9024600da006c4e7000627dc0068a07086e282c10780dd00020262006c0071402000c4fb8385141627fc107807d005228345e7800b80c6019403089f9140627c442885490a2a05e4252854e800f0014502800313ee0f4400389ef02fa05c44fe89f304f2024400589a10422176c1078a0a8017001450283d1000e27bc0bb89f100c2000c4fb804902e227cc048817d13fa09e403f866b1762192c0bf8a09093a15440058a07084e320c1bb82750b82139c2a68a0c800f001450283d1000627dc024800d140e003c4f98091000e10b4504818102f627f44f88c7704f20b0c0308bb1173a192c07d89a100170e4c5058ba113fd001e0028a05001e27cc04883d1001627f40bc89f1000e03f45d14007805e0014502800f13e6002c4fe8181141212b41e88091000e26840068a07000627dc13d8273141a27e41c9837713fe1934325866b0cb212641f283e90b820eec2a88e08805f000c10889f680170014502800f13e60f44048800313ee09e4108800a801f001450283d10006) (q (ReplayFast.packedGroup 6 0xe615682b905622d2c23f85f30afe369401c805906f606545bd865105aa0d340aa81870636064c3248313862609d21bdc059045e15e4200828a855b35cc15640e98bbe15b44bd898d01d2265a1a8c56d12f626344908591132d0d3616a8652855b11441a681c3038a06f40d982ad056611a41ff835109ed0ab61568549083d0d36158829b0b020d345a582b108a20ae4068837b0a920b5462286538292129c2b74187830e149c29587648627149429588ef12b20c4c49544ab8b6212aa116cc7f045919466fa8299053606f45dd45238636064c027861f143a148c366464f958603f453b464d94f203f4562464b8c8a0de453e80fd15911926324810b01fa26e2324ca5f02022732320c29917920684320464782ee05f417a464594fe03f456543158a52149437e883b10a6217443283150f05186630c861a8c871c043c2883d10ae21a418a88608c8315fc31a8bc884cb0994011463f86fa356a31bc97b177a26321bcc3790131182612086088c6b0e9c28d462d8ada317a315c99712c626042b683f68c5316e42f1839507260f3a27bc4f70a52149c292884889ef13dc437852f12a113de295852d109d0de61bc80a509fe25bc27b40a5814a263c247897c86f3189c27f83788c4f02944cc46258132024c3a6876d0e86316c3ae439790a20cbc1f883968c4721d44348857183a218230fc6ef0d7e1bc437d86f903ce1c0a30dc5290a5a1d9230cc5290a5a1e944ca893312d20c544c5454195da081c57f450f8a8206dc0e4850e82c32db41528161088d185e4d1820b02a118561528c9702ba111a309ccb5186d183628f86058a3a203a0d6c3eb035a181220fcdd3083d00761d3801c8c1715dc19f46058c0a275427489d8835b0fac085810114c213b452d402f805e06b2304c54d0a31181e0b2851881f72b3c4f580fb1525181627589e684330864103820b13b508664eb821915b90fee1fd82c1057a29ea1fdca6b15c10fae1f583fa8c031dac29486fe8bf7045416745f5803e006c06a45f397d20ae206ec2990749010602080430571026606e89791336125404c40dd92e6037404c45eb85620acc01f8b4088ff11fc15c44c5884230d20efc4c50a7a077a1e9c5b108ee0f4a25cc80d0a4a205a219c3ed1a5d0dce25c80d481630dcc058874286f715e4219837b17911796294882e89c714a441942139ae217920e7c299039d048e1988122804f009c109426588f60992265c01f1b99019626584e280c30184032415588f605522f3c297124917962428e1e840b081442545db9b86150213ec27d0a4a176a073c0e70a3e177e69886cb031a1e7a23fc04117d109261248444889f1a84020836a869b0d3423f401d979200721a6c35f069a11a41ff844e87fb0ff423445db8a3a24722e7c53304d504860c88120803b305400e8d928b970a2c0a945c386961512210c57f05360a745428da484c3098403a41cf85fa10845b64111839e04422cfc12b013a04a22cdc395045915be18d81930305098e14381bd04c61854114456d92de0de22aec13919c905160a284ac8ab320ac47041538b3e08b20a8ca3902a6054454c455783760782052c0a5092225da090c05b01860482067c0cf060a0f2c159854986be0d345e445458a82070c0d9850e886716042194541860a2fec15c80cb1791143e182850e886b06040be84348a7f06ec59b84171861143e5e484170565142613a852d104113ce14c82fd169613cc14c82fd16962d641794507819230f20ccc2b10566066446243e986060fa227bc98d091e25ea27ac6b3056513ce0bc8b5a89c70d4c26f44d9875a2f82176c0a101a90a86150852705d9135e022851d0f6100a62bf8028893b0d5424e44cd8ed6148c38041c79ad2071c011449d898e0da424e446183d611820f0ca8503c112fe2728353183d12f662c87488973136405044af9ac22ea461344ad874611d2139c17704e512ae23b85be894b14644a7437986f22602250c5430ac9127e0c58774893b0ffc6e444099c021aba003c37d0812001a24cc59d12b5125e00d8c7a88d30344234448d82fa04a20a4c09f029111c6296882888d303040114457852e115a0d8ca3d045606c414544618b3a115e0f8895a83d312140f4445385fe35aa225cb5b16da105604f80d483cf0c4c5b88491025e079a1dbc307052701bc2448168829b05341494319890237c20f1c319089605dc67241dd882a310a0b6c1dd0202078c4d583b7077e26a20b5c16d02d51116183844482cf05e40b3444b8532164c4ab4447860a0462222c06f04d110de0c08c28885711ec1d4817908e1108e1d18e110045108605d8d9282db05bc0b6435186a22e2220bc0cb1b79078e0f189a687f727040858a6687d7040407e89d287d3072c6e04295852a1a721f2c4ed148d0f7e0e28c1087af2c7457384ed161d023e0478a7c87ab0c4410443d38bb237c21e5c0cf060a374c21042bf857e0af4537437786ee2b921e4c42d15290f160478a7a87872aa41608a56834f069c28d438787422cb21a4c363090a27a2193c35d08a2168c2dc8c48805722bc1c388b0801b0efc0158327001a19041a4406580be019451043bb88d237521dcc6010bbe0d22047c08f085a10a4584408f961610ac58a4085811e29740428a0e811f023c0418a10876b0ed454383d915110ed61ed83d715210e962d885830747) (ReplayFast.packedGroup 6 0x362434d84010422310430a8161194615dc2c28b4902ba0c2c5a7821d009604ec1c9825301cd04ee21e833f06da0e341c4813b01260dc43a2413b8e8e05b4082c9431296123c4a3404b80960e4c07387470ada029c1f5404b887a0cfc1c683890096039e04980dd820a0162025c0a50e8e1d240b6804b16ce324c49f404b85761972020c54d16f614c400080090a8a0a646fa82a509aa2db462a8647015e2d2c0e181c5036625242d98b630b2a0df45a285b901ba1a842c18cab09fa10f41f9803509ee0f340af855d0616129c31280410a52216c04980588083129c3128041081e197435585c70b12162c2f240418e92024c3a185290de9002600085450012010402582630082039c004804b1a82253a073c34f1675012e00d801f0042181c1208df5037a0a1c31f81fb04510106004804119920004010804b00ca21b2025c1bd04910106025832d0672369400080090082145c670409989d613a456f408789a2182c27c404b9c32012c670406b8c8a2bdc0ad824f0de5017e2d88cc08097002426a851709aa00246868b7b072e000400484d51a1a04ec1d58b7b094e0cbc0ac83cb0036007c18d814b08b60e5427b8df5037a0b0c14880af0c0e2cbc114825900be012c1bc8b1116362b5c571855501ce081202fc275028a15641bd804f09820fd42c685711925012e2538b1d161a2c4c5838a311632012c1ee805f010e01ac05280990bde14dc342413b8042344c0de813a82b728c458983bf160d04ee26a80210c1100260008545000200240208021067217c409d815b080216542a7415b9b7e06f4694413b801204ec1be854682b30714005413b80120ce41be81a680830cd42a24009800200240208b8f02762ccc2af85c314a504ee0008009008204ec2a385950a8e15142688d868277170c6d980478a8a13540d086348083002400080411b1215cc2004041800215141d3854a801300040048e19008210042bc85751bea2fec0d98dbf129d010600080471c32002400080cf02b601041b5833302760d340de859509fa2cc45f3413b96f6386400080cf0012056c3c680f300820dac199833106820ae415885790b5216941c985b9045e0a2c670824b087a02bc298831b0a360964189813b02b205d4239818704d202641748525191a0952134ca7d0202277a09dc14b02d2192409d817b0e8e277c3478a2e842b24c4186891882b708545fd82b3038602f4134815b0aee37d415684fd069b30dc2a342ad9662146c2a5426989a605942a342158b0215fc0adc33f0a8904860e284f6808f085462a4009800200246dc8545003601d40904009808e37d42bc85a9008e37d42bc82c3037a00042a2802100120c6c22482d5069a09a40af815b0305011e00085450a220ab45fd81c506a2011c34d83b1968a1532023c021065e16542d0804709ed0dee46d8906808f0e640fd80470b350d4600d802119560e942d783b0848f1454123434d894e10041d5854a855b15e4200842109ed0296052862684a7216c2968636826b150c2794001800204d46fa82158af235fa0d3c335186d065626a8dbe82ab0a6c689414591fa0c3c18888d8826b000408cc05b1aee116c34d85ca81cf129c26e8379160900e622a841d0b72168a009c61b0e02149437e4001967e0ab401c81bd038a070c5bd800100260a645b680af01aa10540518b5b05ea0c2c02c80e70d36100421e858501d210dc082c52d11c503a629685df0eae18b43b340e7838a06f45bd8b6d015e0c2c30d805980b21c0a009c039038607140de8013056615e4200837b0c8213da009c039038a00040de81c30366004c123886d080215cc038804f0636064c4a780e71882289455d847b04a6187a009c03903860ab420a800116f607140de81b3069a061c30d81550c3d000601c81c3037a0ab407480010532112a000c0e9032a2dec01c81c5037a064c0fe831b020a0acc2bc829d0b52100407985470a1226b42f18227006a0e341ca864f0c9a0f4400080f9020e297a000c04b0002292c5288a4d00263222082c1bd06362dec0e2819305aa0dec2848649044e37e44a740e9832a2dec01c81c3038a06f40d98193055a07f40d382e305322db432381fb015e03542fa84151bb6025417a8b4f07020c2c08285510d36175408c80e908ba051428a8565072a0fac04981ad0a161a2c34485e10bba04d452a821502022712074c4010b0a1a6c21e85d516f6064c24583ed1bf235041cc82270a620d04049825510b614b4074835108be263212ac4bd0b8d04161858b7b16da2e4c06a80af0516107c2d485ab0aea16142dc8c371a720e840c9842b0bbe0954074810514c910ae23f852d0a4a215c2208858883f172c145830b16da2e4c20f842b09ed107e21e8b7b015e107c2ba858508fe09562ef8193186e0e84074862b157e2994514862d04aa357a23fc52d0a4a30dc1d08622883f169431484f6834f16bc0ca8b7b0072070c0e281bd03260c6c20f82b30b0215e42bf829d080203cc5e48509034e0eac23f441f832a2dec01c81c3037a06cc1568415083e0d3620085d50aea04646df82d50ade11941a6441f838a06f418d8b7b05aa064c284841f08ff129c325441f82aa13da0cacb7b0072070c0c982ad0b2a2d8c20085b5032a0dee0de81c510d9065626782ed05660a745e480f306fa26b401a8ce880b31bd437d8c5b0ded))))) (q (q (q (ReplayFast.packedGroup 6 0x35f4200823b052e16942dd80cb0331094e14b80cb03b6058609a82b481970a5c0ae8c6d0196058211dc1e70475094616f82db0dd9093612682df05b61c42126c6e105ba1ee2124c2df05b61b020edc1db028908ee26d828e83e312443fc40558b3207c402a84fa80db0d6c0368c2c83cf314c0f380010476136c16e8cb08477314c0f38d8509b609ea0f3cb5f16f62cfc1248c531b0a00040548b77087a0944126843d0a4a130411d8587049e0b740c688ad04120fd410b830b061e079c34e888d0522303a126c5250499094612884c10a4a1db438c875d0e9a161c1fa82170cbe1a741558c6484a314943b4424f85ba2302126c2dd119d09266298d8500022ddc228824905ba0be2124c5250e8508ee16e88d4845f0b7446141b18eb222f2054c5af0b32314c0f88b45099e37940548a8d071a06c2116c3a71b6508ae204826a842f19fc3578c3a841f0e844ce41e583ca30a20e7cc0b0e2233bc384416b8002083a0afcd05008903162d781ce8137121c0628307128a085c04d835f0afa0ffc0b5815e84532e341674223891201b468040d980de0c1c2448c6901b205a210ac23b0889084623e8cf1084508161d3834b09aa0ada06cc09f01b105ae0b5825d1baa146a0fbc12f192907b658684ef15c9078e0f187fc83cf149423841e582f6106a0f1c1e70fbd073e2678dc8836706cc46485271121071603f832683870dfc00341bd8b1209420d9c52b054506be39b8799030e2502014c57d0af600a20d3c51d0a4e1ce2023c1a7008d06b61b0834f0469069e29485271059068e2938529108d065e17f823d034500f670e803d032d06862ec84aa832b11dc2374187888621c20b6c0bd052e06dc20b824d044636ca0b2c4cd0a3a18020b0c5f912b5057e11d81a282bb0a5c5fd415b8c1a12e20acc5bb056505562e98c0c828b07dc4ad4135971a256a018c03116ae099a073c0011c1d034605d80c7004503060d78d8a816b00ec13040a7814e24f42978856814f14a4293884080af14943e84047906e14bc4774021804214ac29288ee8043247c29388ea803b0d045f64001803a2d8c2ca85d108ae000200ec0470b660a646fa80e70b32078c00e815b0a8900760238b4b03660a646fa82fd0042011c07381e318a62d2c0e182fd014e015c0e7801d02b1015e02b80e7008e166414c82fd0bd6344202bc0e7008e015c5b640479c32029c09a80e7016a314c023886c80af166414b80b5014e0304068895b03da35242d485b50832015a09ace1901ce02d4629859916be2cfc0aa81451afe04d2073cb5f0001015e073805682b732ac6298da7054a056626a8c36814f029c1828b5f000202d47098c5309ed051600082970b3235245bb8d7f0b7216ec22885eb0bce2df416680a301b9029e5af800116f22d7c00080a7028a38642cc81551a9235fc2da85bb06e6005c2f3415596be35f40004145814e2d7c00080b5185e07144a740a796be000414b85af07be029c0a28c531a922ddc59f85990b76116c2278bf10bd60b3c01a83371b05029e5af8001052e051406080d102ca1664053414596be00045be85bb1a91029e2d780a6827707b4304412189b20cbc5f0411980b6344a089cb93184903a66f480dd82f2060423740a78b06256c0f683fe80ef14b441b407191be0852010c243001900665ac800d9b420bca000c001001a0c0c08c400d8242000417e831b06060c142de85bb0276003400c84c500420fb4352835b06960c945e48d03056a0ea41138b3f054e1a6c2008193087a1614284806b01d2187a035c06b1366042c520406b8212041c4e64021824200041818305003201dc006813b05fa16f40ac878d167e0a9c34d8401032603cc1c98577135a00846cf81b31bae065413881e50a4500860aa82b48033003409d812100020c0c17e82a70d3610042bc82b500420e5409080010b7616f418283030276006417e82a7001a10042bc82b500422cec2ba81530ac631fc25240218b7600841cc401987da1a941e785e3172a0064038402190a20e0401083391b7e340a006c001028a2cfc000830502b2076c1578121015e04ec17e83031a26044c68985e30326139418d85bd054e1a6c1c68395079e07ec120850900d603740c9864d014e064c2ef8ac1144a2adc56184ed001905666b98120827700042dd8b6282430484000830305fa16ec70c8b630b4a16ac2ba8393027621b20a2c5bb0b5611445b18305055e076c1c98d12824300041818b3b10da00042dd85ab0b4a15d4182830316c62cec17e85bd024204ea07cc0f9020e03f451b40f9948203e452f413b8a9a1464598822d045504d630c83150c85006600c8d128243178c1ca83cf09ed039e6558022814b05dc0bf8cd280970c4418788d68083297c1608ab680130e7c1c54001967e000400485b3053225245a58b6d0a8a37d462a81b3015e0a9432384d500820484073851707420cd46558ddb0b0a04d40fd804b0baa1a6c30a856702c2159421e830b044e0f840528747027617243a787450d5a1d5209dc73f07ee1d42052c1ad014a024a025c009053200042a28df5054a13542d9804a826b0cd46864121828211f420283ab08e5039e0048299000215146fa82a5008233240908b4a8097100c6ae4041800200242a282991bea0a9426a8b6d18aa191c0578b4b038607144a485b30a622dec02081350baa) (ReplayFast.packedGroup 6 0x28466e8383071e0e4463e82e3060206b409e817d02e60c5c21a853f030204dc0b481d119e216e41d680110ac630aa008c1fd0aa20d9456c8cbd00220184286868b0c7217842f68131010a26d43a38aad00a22722042ca991542286454d8aa507b217f2030c0611376023c3a3810d0262183c0518a7514de0ed40428a9e814703fc08189d2811f2c0c4f68a971646080c0724011811e143458f8a3313d62c9c5768a9301f60042047c68b0d1217840988aa315622acc52c89b5011d02860538bed033a02840d68c7f016215a2050c0a702aa06745f68a85069e010c1a084c90b5e03341858c6b04820bac0548531018a16e423e856b0302028c05a817302c60dd40578417014202742c2831717321a6c21e80cb0b8e1abc32f84110e92024c21c40cb8196024c42d852f0209032e39e852f0e0503165f6804302e619a2054c5650ad216e405a8d50814f0a9442240a5833a07640008cd4805b0fd42c38493087e09ac1158dab0d5e1ac435a865f0cce1a0c632842f096600b407b836f0771028e0ce822704ae07545ab80d103a1023e2ff85dd085a0f6c4968b2a810f05bc64f40558652023a01ac7c50fc100a62eb8318800f16ec2d1400596f600a46a58b5f00aa00140038029052e12645c7859d098e0a5c0f98111074a217c05083fd0246070c05240079b0a00a46d48005006a00a42ce80010196385c0038086806b2d7c0b680050052167414b8055015e126405385f501520c0c5f88da70bce17ac01f80350b4a16a405182cd0b7210f40628317032603740c080e10ada024c13d40a98002389c0cc40a78052001414b849903e611a424b85b51709029666d8bed0a9500a6002800100522dfc0ae829718da02f409a801303762a1467b40298052001402a80010b32071414b8d8503b501562cc8005052e389c159403783163312014c0050026166400080291bf60c0c08a8bf0805305ac009c297000216640db8013028a04d44ad8bf1034a16ec2db81dd0b05004e14b800102c100166d38c53002600dc6b38d85006e00141268599005232841a08b5f0b4a16a412c85b5087a12740eb8b7b070a029c68c8531045500a6002824d050a166401b813b16f6071405381d716be0fd421f8259092614d46d5822b01be0d0401484de80a7359c01181cd097d00de002816d1b0a09da002cb7b18a6361459f8013006e014c00283070b32352468b8e07009a16e42e88d1f0b520d0421e81171afa0e4c07784cb1bd2129c185817302ce02bc312805501d206c467e86af0cbe10441504055834e351c0494037800a004c0b68d491afa2ddc13882790ba210f40548037030a0f841f180a501b2269201bc16d04e2034c0af82791196124c0de803706160152039c5ad0ba22cd2002c013033e059468b811706ba07ac06b8d1f0aea15ec2be81c11a2e0d847038d4916ee16ec1c980731a1e33cc134800505de02b20cfc013009a05960b685df02be2d7c054415f887a2dda054c16d01a6232c2c48271092609e462f84b3061619f43558d9b00ab1d8405480548277095416d826280272cfc00941139ad20d9c0328022818317fc07b40b1848a144c1238dc48157124c01b40139b0a004a01bc4b118ba3452009cb5f0026314c058401398a600dc00985991a9216ec2dc8b8f03fa045c0f580ab109a059469082dd09ad02ae2648c1118a2160c05080ab0181004e0b68c530025034e45382dd0e95029639b82dd112100de2cc828f014a16942da8a1f19421184604819f006e256a052c0a501a60a3c294851d0346314443340e9845e1d7a069c24f0eb9029605280b1850a14a41288248814f097416d8260814b2dec052829f051e35246b485bb03261664134830b01a6035c0588117002e03a43d187ad0226316c62880a681a70a7c6a485bb0b721664133857d09922f14426836301a60d22089c18d02c902965bd828f1ad2064c2cc80a501ae045c0f58017016203a43d187ad0226132409d895a8227079c66f40e981d20e94264854702ca255452482dd02bd03a6253802b148902c63bf8529016102966a485b91bd6099c26480a5109a0d8c089834880571d1c16e802a814b15f405280e884cf2ddc5c7826709bd034e272803f01a50a3e0b6801284e322ec16e875684d30a7c68e82f48027004c16e88250a522322133c59906d2104c1aa8dc681c31e9c49a8997131a1d9c4bd818901c107de187849103ee04bc1624253934a32641a083a117bd083e1ab89a51b660f84107416d8b32198c0b642498da60b743d441b7852e094c1818145036e2fc20ebc1d705b6099a11dc2490d7a0b743b741d784d21ed208ac1d7022a16a2114c43f0fdd079e62d831f0d01075e14b822882db361413882970b3208ec1818d7d03ce2fc40db8145000e10040b684db05be09ea0b6c5990802079c138823b06062fc40db82971afa136c0a2800702b5021e2cc85a50b6a2d7c2008dfb052e021a003c5990b4a16d45bd840106062fc40db81c91bf60a5c267895b05da02841d28007006e00d40b68d82810f075c287858306760cc41be854b010d09c62cc81e709b61004147426985ba1b72133c2df0e15098e16f871484bb09743db426185be1c3212ec2dd0dbd096612c82db05be1c6a12cc95d0dd5095637282dd0f7908ee6c2823a82d70a5c2cc85a91a9216ec0b585fb16f908ee2cc81e709b6)) (q (ReplayFast.packedGroup 6 0x18c401783fb05c100be2d38035006628b40bb8a3b179601a2013cb9517262b54125802f004d020e045826d02e2188453d40578066015a03dc69b051901760798d4d0519014601980a700a2046c02e8ae1041a2c5a02ec0a7063e2ae41068ace80a3029c028820d041627aa028c9d7043e2bb2007c03319d62d2c5b68ce5007e027c028800f0aae163a02bc11b12bd01460198ce502de257a019c0a70b4e0c6c0198b4b00a2015c2a0821b041a2b7202bc0330b4e0c6c5b6805701760bf402e869b1036368c28e807b103101762d3831b00660bf414c800d0d36169c18d80331696015c0b98b6d017601446bb854d0152017403dc07b01cd017604d881480af169c18d8033169601445b6803f014e0174043817d011a086436b869b168a1ba4375854d0dca14d457782c11529014617e8cc31b4500ce0198c710f660b5c16f8704806705f42d3831b00a205cc34d8083024a00cc05c8d7700ae30645a885a903020b2c2bb8c2301120a9202bc5a700a21a6c2a680a700ad020e0b985a71a122d142a680830162034429a817d15a2029c5778b45152a0b043b8818b16a2349c59440838b4e032c5a2854d02e60144684831b014e031405285350a7214ec299813b016a03d4195828b013a178c0bc8281145605f40c08aab15fa2af45398083029e063a065c0510b4e029c06680330bee01746bb854d00af032c2d38d09014e02c4068853515de2a541608056819b05cc0668bf70f6503463de82d30fa5033602880cd014e032e06580a4819b169c1d840cb85b6169c68480c50a6a0b5c5a28884818b342c6d840b585b60112052caef04020292058cd0b0f81029656d8cd915de081c580409d814a0b6c04e40a996020c84568405182fa05cc0948050814f2d140fc40a58f520b4c3d54051811a31c402840a1800a23dc16982d7113600043f3409d800a0b5c40e409b8a6a14cc409408997da1324628861280e7379c253406f88ba2ce2036c0d701aa00fc5a5405380a60ea403681ee80a704fc203841a80870b4c3da4025804a2e3c59a402580a631a41838293013e009422280650085009604485b500a631a41838293013e01cc037809b00860d4c0128db319560bc4692409b860e014c1498c69013e12fa044c57519f610cc044805318d20c1c149809f00e601bc0218353004a36cc6928053060e04e41494089888a36b464e407380e6132467f8043042a008a039c3530459014e628807300ca014c1d9817519e101ce1ac8db280cf1b8c00282d90fa1017e40788010fe6017c2e7826b1b362034298880b18261f7413780050fa1017e35a8683101e1fcc400806700be1de2033c6b50d061abc3088493030e37bc0c586e3087e12d43f483e107c61f940448357090a02bc033405f901e20043f9849300e61f946778443087e1b8c3f4809b00bd01ce40087f300e6204418380a50fd210fc050809d101e0fb470a82530ff5028603988110926028432e86ab04d62ed40fa85310616114c3ee40a59ae221cc3fd86e30886083a050c06f07ea10fc6328af3015e0d046348c2d1b6606143fd83a1035502760398811092601bc40682130b9e1fa435786b507ea10fc32f86831a59015602a83c4812b124c663826a810b230427f88ba80fb110421f871080c70afc1bb403d88ba129a001c0af030a000a01cc0c9000e00e2005c4c905ee08f4005819700c600f2038c427085a2a4a003c5810aee001c159405f8c0a2032028c70505ae1b52018c33d075a021401885d50ad5010e0e681b9004500c6021803108ce16c4028825f188101460218031067a050c0e3828880870cf460883ae8063010c2708043006216ec2de807d08de16ec2bb85a480870cf426483ae8063021404a8561067a0ebc25081a908f2017c050807d0a62137c0218d81068202d40288031038e089c0388183054e064c22d823680e303bc0b8809d01e203ac4288237087a01c450e806b014501c60df804f00e215640a889af1346062408483e48063021404a8561067a0ebc25081a900be028403e84df0086360463f80b500a20a2416581cb014a03bc0b8809d01d600c405381bf0c2e00d2053ca1d0475029605283930d3502960c18193014a0a9c5d440a588b60e7204ac33d075e13245f685190086360463f407d8b6211ac1dd846500fa02142df85650a22097c10e805109be0cbc02180a902fe029c0528d3f175e06a40ba80b508ba154426d8289061207f40e382270296058c05c80950592143434586890bc217fc09980b114aa03f408089c28163013c52b83c301c502a612f80010511029e04285650a22137c69f846b0776119403e85b10b7e097c10e832f02ea014405382270511029e0bf84df008602945d781a904be02d414481fd038e0b2451f83eb0612058c05c804f14fe2b2c5728af713c2024430e40a59af60bea051c6c90d8e1b4411586c4814302142ec856b0aca144426f84e1196a010c051849b0141028e23b846b097502860d0825f032a0a240da83a2810b34f40428bec811f1edc16987ca810b0e3c34d406195d210a453440519a7a17345f684a3196901260c280f5000a043c083805d006603e4527844900772fbc0794011833a00441f68223014a1a9c264824280230044052803f007631f418081390092359417a40118022120c63e401189b6052c0ce80a717da010c1a78a85012a) (q (ReplayFast.packedGroup 6 0x22404b807312c21d4c12d80c911660b4c002890a80e71704254847b075230e42be80731851025e6cd86af0cbe18cc29285350d6a1a0c0448671177e0244025851d12ce35c44c440918096136c62881c50d4e15d404885351b361abc35a86330cbe1a0c0c380890a3a35fc3a040919a4631440e2851d096e25aa045c12f061e0fe2025c0910116052c1718425000a012c5da86b50a4a1a0c4a68d77035d024604581c5012212dc49c4091812207141878bb50d6a1a0c0c38d770e6902462498589087e024433f86af0962154c2e240918cbe346c579408b9b361ad434186b70c7a124c187818b096a156c1914089892610fc1fa802d081e0534259408185a60142032c01d000201260408013812e01242ea801300ca1b8c24484470a3e1b9a024c06501161b8a009c0971a86025c04886dd00ca0a9c36f80130dae012403286e301120c4437087770411025e03480650a4a1b8a048c45100ca1b8c34d852500d1019659f809100d21b840328085054e1b7a032c1c50dba1b8403280691a9a175436f85a30b4e0fd421f85750dd619cc26f865f1895019603285270db501965bd8b4506b234840328c79194d0246293851d0db6314437340898112022e29586da811302240ba823e811312041f74085800a01a4042845b16be1f6416c86ea810b00142288589092610f42ea86730cbe021457983411aa5021621e87c90622317c0c6845b0db901a603380690f81019e00287d7010a00143eb8067100e116c2d3881b16f61fdc00187ed019e2da428381e30ef5000e18883d518b6000c218408585b21ba2040c0050f6501f60028d0880f708446e54069800a342a033cc670dd20b6400287d680a724541888998808b011403d88bc805f0a9c0178d20808b0014022888105ae1ee4273808100a6019c6b381c10231019e1128084808b001403e88c300d223044408525117601141ac8527111d01160408d1717da1ee4033804480fb20d403e408180d22304294882280fb007400282d9110101ee6bb805280d31a6c22d8052807300e400287cf05a61ee201cc00505ae0b6c440403388aa00e2017c5d50d4e0d6469183ed0aea3664017401d96be005600a801d00d21c6200ac71b16f6005200ec01d0e360a9c00acb3f0029007638d80330e1207142288713167e0a9c03d8080802b1c2c38885c10e1a302c03e83f5003a17540448713002a103432f8672802b17542a883f50b121aec35c8343068e0d143848d410ce614c432f826b012a36ac63286b10d6a025c33386831c0612cc1e8809107ce19645d2801501ee130c14a40898e1a19cc32f8af3068232842728bed0e2a00bc02283e10a7a025200ec719003a36dc389835917da0b9200ec70b0e1a01f42e087110e12073c1f1867f012a197c29981ff15e6011400e871281031c343888bb50d5e197c0ff870b08a201a434d871880f72dd42cc83110e0901a60e285250e25019e29e81df0d0e34aa02ecdd909c1015e1448d3680a72cfc0028d7900a6014459f8d8c80a7014459f800100a60b5c370405385b2014659f800500a2014c6bc888105be00043e7405380a2015c029805d000a0b7416f80670a5a2072033c005000214b43d5405380a6000416f806680bb0144002807b00d20144221805d09260634259867d0a561aac040826b0a623502034c05d09261624028844300ae00140c682dd18be0c2c187852504fa22246ff88e480bb01445af808280af001402b805116be020c03480650bb602fc0c682dd05be21ec3d981131ad2005c044820900b90226185830f046a21da041c00505ba0b7c44580010fb101a602880690103001416e82df10f200043e3406980a20634028800500d201ee16e82df16f621f400087ca80d3015c02884430b12124c62f800505ba0b7c187852f0a4201a400083e90f5501a643b881d05ee011202bcb5f00a200140e282dd00ae21ec3c3888b0166079c02ecb7b10f9015e02882df16be001400087c90ee21f6405981e7058d014e00282dd110501460288451000a014434d872f0a4a07143944051800a2cfc393872116be2dec398872309260144394852b0a5a149428f871f0dde1cbc3968df9080217541f684a10b5e0a1c2bb8b350e561b5c0f281930d861404253818b15a5014624983f5087e0144258867f0cfa197c355840d068232845f6872b1ac61cb2028c4db087e01441158341077a3284016872a80a30f8429885531a8a1cba024cb5f0dd500ce59f80050e0a10042c9871b0b2e1c3434d843d0aea15cc2ea8711181635bc11086af0d8218cc3388caf166a1c1c37682e7046608c402280530a360e1c387402f8ad62d5c26f839906722ff2013c30b1bfe09d2007c00f0066029c2d38051006a2b8401789dd004e020c03d8af8804f169c0078051006a00cc01789dd014e2b1c0858027018602f436b895f00ba0fea017c5a7001e014401a8033014e046c2fb8ac707f6012436b80c3004f00cc05385a7001e014401a8ae1004e277408d85f700ae2b1c1fd8a7b0ee2062c3e7802f02920a341e98288805f2abc51d86a31bba2bd2013c033014e169c0078051006a2b840138af90106257a013c5a7001e014401a80af0066029c13f8027030a05c40b783fb14f62abc3b8860306462d3431d85e90c2202040ab402780a2169c007803500660aa40538ae1158e009c51680810bd2) (ReplayFast.packedGroup 6 0xc61a08030804b1eec16987d08047009400180450045013e02787d31246141448d404f809e140c280891e809f01a427f87d0800711bc001404b8282000a022c405000500d623e8002801f0004007400b8112002a018c43f045500be01382e0805b0004033402b887e0252014c02b005a00a4545402d89d201c2015c04f151610a4590402980c210a42758b1e804b33c4001401788da000a00ac027100a0122009c45116de3292008c0270069002e040801c8007004c5bd800b012e002c451800510fe026c00888b3038a226422d8c6700060112008c011005a004400580a88023004400580150002149445b40158a4a005c008c00b044a009c16c806480170b4c002800b002a149405c400b85a600144858011001614a441880250a4e23a200ac0890149002e59f800a8023242c008890e80170224014801300162d7c11280148053001447682250017004c053802b0016001401782d30f1e237404d804b005100be0098089000a00ac43f801d005e026a015c013008a0b4c00289088017004c00580910016004c01588b70136022400e802f80262dec22d88a3000616a444c807f0a4a22ca015c2d300170014005890d0a3a243a014cb7b11fd002e48780270f9a1494485800b017d004e0148225002500a60158525005e000401440138002009c02882d9002500be1f48011005e31444c8402f802200ac0008527004e1f8a015c001005500b60008027016100ae01380668053009c3fd4017804e01a2008c02f002e350c5af8001002200b42ea817b030200c40158056802f2d7c008818102fe05ec0148d690baa2cfc0e28b99005e089408b84a70062005c1d18db501ae37b42d2404f884e0f2201bc055008e00dc1eb4011802202140168288805730440168dbb19ca373a008c5d50b5611246b48c531a8607ec2ea85ab0022367427240118baa16ac0158d43005a2cfc2d28b5f0aee15d426f8173005e08941c78031032600446d781211a0500ae0158d4302fa2d7c112802f038a314c2ea831b02f2045c02c804f187d016600f80171ad2000401685d50b4a15dc2ba8ded09be035c008807b024237da027c5d5182213941c78d02805735a42ea85a50aea137c6b98a850baa16942ba84df06820214270822700ba16ac21e85790aee32cc6b48c531a8607ec00081fd005a2cfc26d855108b600bc1c7807500623514298804f00b206b4041802b0131020e06b808302ee027404480a2813b054415e8050810702b44d6812d08721d1c0e984630e4901662ea85a50aea13846598d43005a373c2a7404f9b5e11d404180d702ee26b400e843910aa028c02780b70a5e016204cca2f13be288c58c40858baa16ac2ea856b071e354a016c5d517e613840e58d1f0053175400280270b4a1a6c2cb802905a600b2041c147095900a659f85510052011203bc16f18c1011e03b8001008e22a203bc0270fe9011e00282d3120500de04c81ec805b2cfc2a887cb010a1f3a014c0850f6d009e16b8051000a116c34d8027005a02d448f8d77124602ac5af8929005214b441b84c10b0e00dc48280470f26147c2878205124d011e002845b0d36009c01680b5123e35dc49180ab16be24a4014852d106e13042c38037120a2e642dd8077008e0ac421d820504f9011e05580770176031c22d869b004e0014014891716be24a401988fb005a0a6c14c804711c901de002845b0d36009c01680b5123e35dc49180ab16be24a401980290a5a20dc2608587006e24145cc85bb122e23ec5b682b30572239414e829b0392011e0fb8265013900a601380050156116c34d802d016a247c22c8573005201da01bc005006623ec1fa8b5f1252245c0f3843f015e14b410b88370d3a0c0c6ef402d80a200b4013800508b61a6c48f852b11dd00b602880ab000a0fa422d869b008d009e05580050a4e009c29288eb0a520fa44164027804e02d422d8050804f020c00280ab16be149c2a88051006635dc292891b11f20a0c29a80b308b2244c294802d04fa20cc4808205004e143c67e80370f2102ce29a803311f215cc2cb8901005a244c01484e28107149c5af8005010623c4398845b016602d61ac84df0aea16a2059c525124102ae16d8005011200746bb845b0b4e221434d888b1112149429a8883038a2dec633887b10fa011421f80ab07c600b2019c455006603242bb857909e9027600282df01660b5c04e8c671211027600282d7018a02d448582db10fe2d7c04e82df016636642bc859711fe14b44188303056602bc06481e711e9031616b8005016a242c292890e817f14a441840b585ae001416d887f05be02cc05a81cb106214a405cc225121d02d616b800505b621fc05a890f0a520fa441840b58baa386a059c0050cc102c600287cc8153001443f40a7916e00146cb40a5800a13c204dcb5f013a026c45c409d800a00043ff82d71221026e0028d9480170704005409781120072048c2d30089022e5af880881130b6407a80508047008c6bd823880bf017c4084073800a23ca025c5270a3a012c03980910a4a022c4c4404b8a4a01cc048804b0a3a12dc4b3404b9ae2012a039c09700e6024402581f5096e1abc292808903d2259204bc4930b120c3c0c5899f18bd022603980910ce214945df898680e702440258551084a139c29a8d9b0a4a1abc35a86330cbe19c43418bbf030e)))) (q (q (ReplayFast.packedGroup 5 0x3e16982d90006225c226801c801b009c3e4400996be001e00180051141000e0028b7b000e2d7c001831b05fa0a645a58b3f0302009c0088001087a116c3238049002a021c63c809300aa00243bb82d9009d00265a58b6d007e0bf414c8b3f017a00d40258023169e2d7401d82a4800f2d7c001831b1696009c0008045000e01240438c790119001e34d800316be0c6c5b680bb004e00045a582fd053205e40068b5d007600641f4815a8007002422d8225000e05dc0138b3f000200b400788630b5216ac14685770b72000c02a8afa805b116c00085f70b5216ac2bc8158801f05c40034009800e009c008800100920b540048056800f000401380890092001c6bb81f8800f00040138089009200440178041000e06140178001004e0224024803300222cfc5af843d024a02bc06182251aee00b40288803101214d42a68a80800f00040088089004e0124017800f000e0acc2bc8cf90083116c53d400f80b200bc0088a5f0002009c044804900662cfc5af811d001e05d40298a7d008208a43fc404196be124c1128d77005a1534020804680b300bc00080270112012459f8b5f0f9e20241128d77005a153440180418a6a285a003c02f0022297c00080270112012459f85bb0b7a05d453e8055000e04740b785a30aee000a003cb3f004e00440178a5f02ea29f402a85bd000202240248041023e05bc00380028083000401380890092116c093402f808200040138089009200cc0088b3f16be0aa40c2802f0582016421e8125015e030c1128d77005a014440188090a6a153457340518002014402e8c5b093d01760c5877280a32d7c000818b0ef900be01387cb0f9e1f6401787c90c5e030462d4041967e0004013801116be0104028804100b3000401380890092116c1fd40418002009c04480490066004459f80530082000459f8027011201240198053058200445af817503a610a43fc82251aee00b42a680470a6a2b9a029c7cb0f9e10fc3e440518f9e013e3e58c630fb100ee03c80e6802300145af800100220c2c0008ce519d62db414c82fd013e3014027845b0c8e1124228806d0096014459f8b5f007a00ea027cb4b16da00fc1858ceb033a339404f81e106162db45a58ceb033a00045b280e70d3630146728b3f170205dc0278063004e2d7c00087d50a3e017a027c30b19ca2e040bb8b4516da2d2c675819d00022d9434d8c05167e2d7c02783fb004e00b402f84ff16be00040238053088610fc02480330fd500ee0e9802700a90026004803b02e201aa004cc790011015e07982d5053a0ad202acb5f000201540f887f080ab000424784950115011614c82fd0c8d) (ReplayFast.packedGroup 4 0x644288383194e0fc400f801b1b66036c619401996ee169c34d8b4516a22e042d4802f00b6008c1cd806f007a15d40018c370a8e05c40c881270032301c578402f8b4e2ddc2d48579005a00bc0b78cba805f01dc18d402d8d360a2c0168171000600ac00a80ed03b2066c5c1402d94e20052015c5a90d362d442ba80030d4e0fc4014c0230015006618d801880430b4c4564019806e15641bd802915d50046000879c801300640088015000a000c007845500120b4c34d81c50026008200ec027000a023a008c01105a62d7c00a8027000600643e182251aee01a43de8535089a00ac3db401980460052008cb5f002a009c00280030022006400e807d1aee1f4c29a802b8056319c01c401d8032109400e80148033005400c802396f6007622d8d77095d00660138005089a1f2a008c027002a116c112806900b60042007c027000a003a00ac003001500465bd8b45046d0036001807c8013114400981c500061a6c0d94001800210940028b3f0142062c0048493001a00446b78221004e0b6435a843d00061ed400e8683168a016c25a83e1046d0046006800310f50036169800d05a60aa400888fb044a002a008c2d30a4e004429288f8802315444738c51009a337a007c0430f910006013800f00e6003c00080050f910006000844d0015)) (q (ReplayFast.packedGroup 3 0x92003c0010b4e0032000c0150002102c2d585bb0b722cfc00d8009002e1a6c001805b025609cc2cf83f1000e0f1c0b48af0800f006c004869b167e0fc4000840b16ee2dec00b8b450006016c0958273194e054c16883b7051500065bb8b7b00561a6c0018019167e006c004869b00261a6c2d38b3f0036002400b802b00060284003800b0926016c4318273091a0fc457d828b076e0044000831c8037000c1f0802880330064292890105a6229a00cc0211209005e00a85a90aee16ac2dc8b8116a22d1434d805b0046004c00c83f102ea005c42883c10735004e00983f080331a6c5a28b51170200b402d80230006) (q (ReplayFast.packedGroup 1 0x1434d800300022d140068027000e01a429a800f0a4a0022007c0031702000400e8007038a16a45a8800f0aea00e401884de801b009c0684009804e) (ReplayFast.packedGroup 0 0x2000c22d800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18038 : (runProg 6 (evenMask 217) (s18038,get4 s18038 0) p18038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s18038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5172,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z972 28),Z6894,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2121 121),Z3424⟩,⟨⟨(R u7 Z335 7),Z5320,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,Z7264,Z1195,Z1195⟩,(R u126 Z2388 126),Z3760⟩,⟨⟨(R u28 Z554 28),Z5475,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u126 Z1536 126),Z7729,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2670,Z4781⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5817,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R (R Z1817 u67 67) u103 103),(R u121 Z2963 121),Z4927⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z997,Z6926,Z997,Z997⟩,(R Z2187 u122 122),Z3505⟩,⟨⟨(R u65 Z421 65),Z5381,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z7301,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u79 Z2440 79),Z3854⟩,⟨⟨(R Z593 u92 92),Z5498,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7829,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u62 (R u54 Z2780 54) 62),Z4803⟩,⟨⟨(R u65 Z849 65),Z6713,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1871,(R u124 Z3103 124),Z5038⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z7073,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2246,Z3632⟩,⟨⟨Z476,Z5400,Z476,Z476⟩,⟨(R u28 Z1349 28),Z7453,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2509 57),Z4735⟩,⟨⟨Z635,Z5719,Z635,Z635⟩,Z1712,Z2850,Z4864⟩,⟨⟨Z903,(R Z6762 u116 116),Z903,Z903⟩,Z1951,Z3211,Z5085⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5289,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z7195,Z1114,Z1114⟩,(R (R Z2316 u46 46) u61 61),Z3710⟩,⟨⟨Z503,Z5425,Z503,Z503⟩,⟨(R (R u28 Z1418 28) u60 60),Z7601,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4761⟩,⟨⟨Z691,Z5762,Z691,Z691⟩,(R u100 Z1754 100),Z2913,Z4889⟩,⟨⟨Z935,(R Z6854 u116 116),Z935,Z935⟩,Z2030,Z3322,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5177,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,Z6898,Z977,Z977⟩,Z2131,Z3430⟩,⟨⟨(R u7 Z339 7),Z5324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z7275,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R u126 Z2394 126),Z3793⟩,⟨⟨(R u28 Z560 28),Z5481,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1547 u96 96),Z7778,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R (R Z2690 u36 36) u60 60),Z4788⟩,⟨⟨Z771,Z5824,Z771,Z771⟩,(R u100 Z1849 100),(R u57 Z3030 57),Z4948⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5205,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6943,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2196,Z3545⟩,⟨⟨(R u65 Z428 65),Z5385,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z7323,Z1288,Z1288⟩,Z2454,Z3875⟩,⟨⟨(R Z597 u92 92),Z5507,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1666 1),(R Z7851 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u54 Z2787 54) 62),Z4807⟩,⟨⟨(R u65 Z856 65),Z6725,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1905,(R u124 (R (R (R Z3121 u92 92) u116 116) u122 122) 124),Z5057⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5262,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z7081,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u124 (R u100 Z2276 100) 124),Z3644⟩,⟨⟨Z482,Z5405,Z482,Z482⟩,⟨(R Z1388 u92 92),Z7458,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 Z2538 121),Z4744⟩,⟨⟨(R Z650 u69 69),Z5734,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1735 u36 36),(R (R Z2874 u87 87) u103 103),Z4869⟩,⟨⟨Z907,Z6776,Z907,Z907⟩,(R Z1971 u118 118),(R (R Z3234 u61 61) u64 64),Z5092⟩⟩,⟨⟨⟨Z268,Z5295,Z268,Z268⟩,⟨(R Z1127 u118 118),Z7220,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2332,Z3722⟩,⟨⟨(R Z519 u15 15),Z5456,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7614,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2619,Z4765⟩,⟨⟨Z702,Z5776,Z702,Z702⟩,Z1758,(R (R Z2927 u116 116) u118 118),Z4895⟩,⟨⟨Z942,Z6869,Z942,Z942⟩,(R Z2055 u36 36),Z3355,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5182,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z6906,Z983,Z983⟩,(R (R Z2162 u46 46) u58 58),Z3452⟩,⟨⟨(R u7 Z343 7),Z5367,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z7280,Z1235,Z1235⟩,Z2404,Z3800⟩,⟨⟨(R u28 Z566 28),Z5487,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1560 32),Z7788,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2757,Z4792⟩,⟨⟨(R u79 Z785 79),Z5832,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u100 Z1857 100),(R u57 Z3034 57),Z4960⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z7007 u116 116),Z1023,Z1023⟩,Z2212,Z3585⟩,⟨⟨Z452,Z5390,Z452,Z452⟩,⟨(R (R Z1336 u92 92) u122 122),Z7379,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R (R Z2475 u46 46) u64 64),Z3883⟩,⟨⟨(R Z620 u15 15),Z5571,(R Z620 u15 15),(R Z620 u15 15)⟩,(R u65 Z1694 65),Z2825,Z4812⟩,⟨⟨Z891,Z6733,Z891,Z891⟩,(R (R Z1921 u69 69) u103 103),(R u126 (R u121 Z3156 121) 126),Z5070⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5267,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u54 Z1083 54),Z7144,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R u124 (R u100 Z2282 100) 124),Z3651⟩,⟨⟨Z486,Z5412,Z486,Z486⟩,⟨(R Z1392 u92 92),Z7485,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2547 121),Z4750⟩,⟨⟨Z657,Z5740,Z657,Z657⟩,Z1743,Z2878,Z4876⟩,⟨⟨Z911,Z6790,Z911,Z911⟩,(R u7 Z1984 7),(R u126 (R u124 Z3291 124) 126),Z5096⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5307,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),Z7226,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2345,Z3735⟩,⟨⟨(R u79 Z532 79),Z5463,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1490,(R Z7630 u116 116),Z1490,Z1490⟩,Z2635,Z4770⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5791,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R Z1787 u36 36),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4906⟩,⟨⟨Z952,Z6885,Z952,Z952⟩,(R (R Z2080 u72 72) u103 103),Z3375,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5189,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z987 28),Z6917,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2177,Z3495⟩,⟨⟨(R u1 Z398 1),Z5374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z7294,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2426 u15 15),Z3824⟩,⟨⟨Z581,Z5493,Z581,Z581⟩,⟨Z1592,(R Z7794 u116 116),Z1592,Z1592⟩,(R Z2767 u118 118),Z4796⟩,⟨⟨(R u1 Z823 1),Z5846,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R u100 Z1867 100) u116 116),(R u124 (R u121 Z3048 121) 124),Z5006⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5221,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z7055,Z1054,Z1054⟩,Z2239,Z3613⟩,⟨⟨Z467,Z5396,Z467,Z467⟩,⟨(R (R Z1340 u92 92) u122 122),Z7419,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2502,Z3985⟩,⟨⟨(R u79 Z628 79),Z5712,(R u79 Z628 79),(R u79 Z628 79)⟩,(R u65 Z1701 65),Z2833,Z4855⟩,⟨⟨Z897,Z6755,Z897,Z897⟩,Z1928,(R u126 Z3202 126),Z5081⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5282,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1105,Z7184,Z1105,Z1105⟩,(R u124 Z2287 124),Z3691⟩,⟨⟨Z490,Z5421,Z490,Z490⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7537 u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2556,Z4754⟩,⟨⟨Z679,Z5751,Z679,Z679⟩,(R u100 Z1750 100),Z2888,Z4884⟩,⟨⟨Z915,Z6817,Z915,Z915⟩,(R u7 Z1992 7),(R u126 Z3304 126),Z5101⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5316,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z7260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2380 126),Z3754⟩,⟨⟨(R u28 Z549 28),Z5467,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1498,Z7701,Z1498,Z1498⟩,(R Z2660 u116 116),Z4776⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5799,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z1791,(R u121 Z2957 121),Z4915⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6889,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u57 Z2095 57),Z3386,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5173,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z6895,Z973,Z973⟩,(R u121 Z2123 121),Z3425⟩,⟨⟨(R u7 Z336 7),Z5321,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1200 32),Z7266,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u126 Z2390 126),Z3762⟩,⟨⟨Z555,Z5476,Z555,Z555⟩,⟨(R u126 Z1544 126),(R Z7730 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2673,Z4783⟩,⟨⟨(R u79 Z754 79),Z5818,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u100 Z1845 100),(R (R u121 Z2964 121) u122 122),Z4931⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5201,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z999,Z6933,Z999,Z999⟩,(R Z2188 u122 122),Z3506⟩,⟨⟨(R u65 Z422 65),Z5382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z7303,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u79 Z2443 79),Z3861⟩,⟨⟨Z594,Z5500,Z594,Z594⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7830 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u62 (R u54 Z2781 54) 62),Z4804⟩,⟨⟨(R u65 Z851 65),Z6715,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1894,(R u124 (R (R Z3118 u116 116) u122 122) 124),Z5041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5259,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z7075,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2249,Z3633⟩,⟨⟨Z478,Z5402,Z478,Z478⟩,⟨Z1358,Z7454,Z1358,Z1358⟩,(R u57 Z2516 57),Z4736⟩,⟨⟨(R u79 Z638 79),Z5724,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1720,Z2852,Z4865⟩,⟨⟨Z904,Z6764,Z904,Z904⟩,Z1952,Z3231,Z5087⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5291,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),Z7198,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2318 u46 46) u61 61),Z3713⟩,⟨⟨(R Z514 u15 15),Z5426,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z7602,Z1447,Z1447⟩,(R (R Z2611 u118 118) u122 122),Z4762⟩,⟨⟨Z699,Z5768,Z699,Z699⟩,Z1755,Z2914,Z4890⟩,⟨⟨Z938,Z6857,Z938,Z938⟩,Z2044,Z3326,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5178,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z978 28),(R Z6899 u116 116),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2136,Z3441⟩,⟨⟨(R u7 Z340 7),Z5326,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z7276 u116 116),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,Z2396,Z3794⟩,⟨⟨(R u28 Z563 28),Z5482,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,Z7779,Z1553,Z1553⟩,(R (R Z2691 u36 36) u60 60),Z4789⟩,⟨⟨(R u32 Z774 32),Z5825,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z1851 100),(R u57 Z3031 57),Z4949⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5208,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6988,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2198,Z3547⟩,⟨⟨(R u65 Z431 65),Z5386,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),Z7349,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2459,Z3880⟩,⟨⟨(R Z598 u92 92),Z5539,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),(R Z7852 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u54 Z2789 54) 62),Z4808⟩,⟨⟨Z864,Z6726,Z864,Z864⟩,Z1914,(R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124),Z5058⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5263,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z7098,Z1076,Z1076⟩,(R u100 Z2277 100),Z3645⟩,⟨⟨Z483,Z5407,Z483,Z483⟩,⟨(R Z1389 u92 92),(R Z7459 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2541 121),Z4745⟩,⟨⟨Z652,Z5737,Z652,Z652⟩,(R u100 Z1739 100),(R (R Z2875 u87 87) u103 103),Z4870⟩,⟨⟨Z908,(R Z6777 u116 116),Z908,Z908⟩,(R Z1974 u118 118),Z3260,Z5093⟩⟩,⟨⟨⟨Z269,Z5297,Z269,Z269⟩,⟨(R Z1128 u118 118),Z7223,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2336,Z3729⟩,⟨⟨(R u79 Z520 79),Z5458,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1475,Z7615,Z1475,Z1475⟩,Z2620,Z4767⟩,⟨⟨Z703,Z5779,Z703,Z703⟩,Z1763,(R (R Z2930 u116 116) u118 118),Z4898⟩,⟨⟨Z943,(R Z6879 u116 116),Z943,Z943⟩,(R u100 Z2067 100),Z3357,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5183,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z984 28),Z6909,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2164,Z3454⟩,⟨⟨(R u7 Z344 7),Z5369,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z7288 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2407,Z3818⟩,⟨⟨Z574,Z5488,Z574,Z574⟩,⟨Z1566,(R Z7789 u116 116),Z1566,Z1566⟩,Z2758,Z4793⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5836,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R u100 Z1859 100),(R u124 (R u121 Z3045 121) 124),Z4963⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z7032 u116 116),Z1032,Z1032⟩,Z2236,Z3591⟩,⟨⟨Z453,Z5391,Z453,Z453⟩,⟨(R (R Z1337 u92 92) u122 122),Z7392,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R (R Z2477 u46 46) u64 64),Z3884⟩,⟨⟨(R Z621 u15 15),Z5574,(R Z621 u15 15),(R Z621 u15 15)⟩,(R u65 Z1695 65),Z2827,Z4825⟩,⟨⟨Z892,Z6739,Z892,Z892⟩,(R (R Z1923 u69 69) u103 103),(R u126 (R u121 Z3157 121) 126),Z5073⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5271,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u54 Z1086 54),Z7158,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R u100 Z2283 100),Z3663⟩,⟨⟨Z487,Z5414,Z487,Z487⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7486 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u121 Z2548 121),Z4751⟩,⟨⟨Z663,Z5742,Z663,Z663⟩,Z1744,(R u54 Z2881 54),Z4877⟩,⟨⟨Z912,(R Z6791 u116 116),Z912,Z912⟩,(R u7 Z1986 7),(R u126 Z3292 126),Z5097⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5309,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z7244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2346,Z3737⟩,⟨⟨(R Z543 u67 67),Z5464,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1495,Z7631,Z1495,Z1495⟩,Z2655,Z4773⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5793,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R Z1788 u36 36),(R u121 Z2954 121),Z4911⟩,⟨⟨Z958,Z6886,Z958,Z958⟩,Z2083,Z3382,Z5159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5191,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z988 28),Z6919,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2183 u122 122),Z3498⟩,⟨⟨(R u1 Z402 1),Z5375,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z7296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u79 Z2431 79),Z3830⟩,⟨⟨Z583,Z5494,Z583,Z583⟩,⟨(R (R Z1601 u87 87) u96 96),Z7795,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R Z2770 u118 118),Z4798⟩,⟨⟨(R u65 Z840 65),Z5851,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u100 Z1868 100) u116 116),(R u121 Z3056 121),Z5015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5229,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,Z7059,Z1056,Z1056⟩,Z2240,Z3615⟩,⟨⟨Z469,Z5397,Z469,Z469⟩,⟨Z1341,Z7425,Z1341,Z1341⟩,Z2504,Z3987⟩,⟨⟨(R u79 Z629 79),Z5713,(R u79 Z629 79),(R u79 Z629 79)⟩,(R u65 Z1703 65),Z2834,Z4856⟩,⟨⟨Z899,Z6757,Z899,Z899⟩,Z1931,(R u126 Z3203 126),Z5082⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5284,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1107,Z7189,Z1107,Z1107⟩,(R u124 (R u100 Z2288 100) 124),Z3696⟩,⟨⟨Z491,Z5422,Z491,Z491⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7563,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2560,Z4757⟩,⟨⟨Z683,Z5753,Z683,Z683⟩,(R u100 Z1751 100),(R u54 Z2894 54),Z4885⟩,⟨⟨Z916,Z6835,Z916,Z916⟩,(R u7 Z1995 7),Z3318,Z5106⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5317,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z7261,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2382 126),Z3756⟩,⟨⟨Z551,Z5470,Z551,Z551⟩,⟨Z1499,Z7702,Z1499,Z1499⟩,(R Z2661 u116 116),Z4777⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5806,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R u100 Z1793 100),(R u121 Z2958 121),Z4918⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6890,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2115 121),Z3388,Z5166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5174,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z6896,Z974,Z974⟩,(R u121 Z2126 121),Z3427⟩,⟨⟨(R u7 Z337 7),Z5322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z7267,Z1205,Z1205⟩,(R u126 Z2391 126),Z3763⟩,⟨⟨(R u28 Z556 28),Z5478,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 Z1545 126),Z7773,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2679,Z4784⟩,⟨⟨Z758,Z5820,Z758,Z758⟩,(R u100 Z1846 100),Z3018,Z4934⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,Z6937,Z1002,Z1002⟩,Z2189,Z3517⟩,⟨⟨(R u65 Z424 65),Z5383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z7304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u79 Z2446 79),Z3866⟩,⟨⟨(R Z595 u92 92),Z5502,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1659,Z7831,Z1659,Z1659⟩,(R u62 (R u54 Z2783 54) 62),Z4805⟩,⟨⟨(R u65 Z853 65),Z6716,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1902,(R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124),Z5044⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5260,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z7079,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2255,Z3635⟩,⟨⟨Z479,Z5403,Z479,Z479⟩,⟨Z1384,Z7456,Z1384,Z1384⟩,(R u57 Z2518 57),Z4741⟩,⟨⟨(R u79 Z641 79),Z5728,(R u79 Z641 79),(R u79 Z641 79)⟩,Z1729,Z2853,Z4867⟩,⟨⟨Z905,Z6772,Z905,Z905⟩,Z1957,(R (R Z3232 u61 61) u64 64),Z5088⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5292,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z7199,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2323,Z3716⟩,⟨⟨(R Z515 u15 15),Z5428,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1461,(R Z7603 u116 116),Z1461,Z1461⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4763⟩,⟨⟨Z700,Z5774,Z700,Z700⟩,Z1756,(R (R Z2925 u116 116) u118 118),Z4891⟩,⟨⟨Z940,Z6858,Z940,Z940⟩,(R Z2052 u36 36),Z3351,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5179,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z979 28),Z6900,(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2157 u46 46) u58 58),Z3443⟩,⟨⟨(R u7 Z341 7),Z5337,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z7277,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,Z2401,Z3795⟩,⟨⟨Z564,Z5484,Z564,Z564⟩,⟨(R u32 Z1554 32),(R Z7780 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2692 u36 36) u60 60),Z4790⟩,⟨⟨(R u32 Z777 32),Z5827,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u100 Z1853 100),(R u57 Z3032 57),Z4952⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z7005,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2207,Z3551⟩,⟨⟨Z436,Z5387,Z436,Z436⟩,⟨Z1322,Z7350,Z1322,Z1322⟩,Z2463,Z3881⟩,⟨⟨Z599,Z5550,Z599,Z599⟩,(R u65 Z1689 65),(R u62 (R u54 Z2790 54) 62),Z4809⟩,⟨⟨Z885,Z6731,Z885,Z885⟩,(R (R Z1919 u69 69) u103 103),(R u126 (R u121 Z3151 121) 126),Z5062⟩⟩,⟨⟨⟨Z162,Z5264,Z162,Z162⟩,⟨Z1077,Z7119,Z1077,Z1077⟩,(R u124 Z2278 124),Z3647⟩,⟨⟨Z484,Z5408,Z484,Z484⟩,⟨(R Z1390 u92 92),(R Z7481 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2542 121),Z4747⟩,⟨⟨Z653,Z5738,Z653,Z653⟩,(R u100 Z1740 100),(R (R Z2876 u87 87) u103 103),Z4873⟩,⟨⟨Z909,Z6784,Z909,Z909⟩,(R Z1975 u118 118),Z3261,Z5094⟩⟩,⟨⟨⟨Z291,Z5299,Z291,Z291⟩,⟨(R u7 Z1135 7),Z7224,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2342,Z3732⟩,⟨⟨(R u79 Z526 79),Z5460,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1484,(R Z7628 u116 116),Z1484,Z1484⟩,Z2623,Z4768⟩,⟨⟨Z704,Z5783,Z704,Z704⟩,Z1765,(R u57 Z2941 57),Z4902⟩,⟨⟨Z945,(R Z6881 u116 116),Z945,Z945⟩,(R u100 Z2068 100),Z3359,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z985 28),Z6911,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2166,Z3469⟩,⟨⟨Z387,Z5370,Z387,Z387⟩,⟨(R u57 Z1250 57),Z7289,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2413,Z3821⟩,⟨⟨Z576,Z5489,Z576,Z576⟩,⟨(R Z1579 u15 15),Z7791,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2761,Z4794⟩,⟨⟨Z811,Z5840,Z811,Z811⟩,(R u100 Z1862 100),(R u124 (R u121 Z3046 121) 124),Z4965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z7038,Z1044,Z1044⟩,Z2237,Z3596⟩,⟨⟨Z456,Z5393,Z456,Z456⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7393 u116 116),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R Z2478 u46 46) u64 64),Z3885⟩,⟨⟨(R Z625 u15 15),Z5576,(R Z625 u15 15),(R Z625 u15 15)⟩,(R u65 Z1698 65),Z2830,Z4849⟩,⟨⟨Z894,Z6748,Z894,Z894⟩,Z1924,(R u126 Z3195 126),Z5078⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5273,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u54 Z1092 54),Z7173,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R u124 Z2284 124),Z3689⟩,⟨⟨Z488,Z5416,Z488,Z488⟩,⟨(R u28 Z1397 28),Z7535,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2550 121),Z4752⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5747,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1746,Z2884,Z4882⟩,⟨⟨Z913,Z6811,Z913,Z913⟩,(R u7 Z1987 7),(R u126 (R u124 Z3301 124) 126),Z5098⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5311,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),(R Z7246 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2347,Z3739⟩,⟨⟨Z546,Z5465,Z546,Z546⟩,⟨Z1496,Z7656,Z1496,Z1496⟩,Z2658,Z4774⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5796,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R Z1789 u36 36),(R u121 Z2955 121),Z4912⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6887,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u57 Z2086 57),Z3384,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5193,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z6923,Z989,Z989⟩,(R Z2185 u122 122),Z3501⟩,⟨⟨(R u65 Z415 65),Z5378,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z7298,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u79 Z2434 79),Z3835⟩,⟨⟨Z585,Z5495,Z585,Z585⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7796 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u62 (R u54 Z2774 54) 62),Z4799⟩,⟨⟨(R u65 Z843 65),Z5857,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u100 Z1869 100) u116 116),(R u121 Z3059 121),Z5018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5232,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z7061,Z1058,Z1058⟩,Z2242,Z3619⟩,⟨⟨Z472,Z5398,Z472,Z472⟩,⟨(R u28 Z1346 28),Z7440,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2505,Z4733⟩,⟨⟨Z631,Z5714,Z631,Z631⟩,(R u65 Z1704 65),Z2836,Z4858⟩,⟨⟨Z901,Z6760,Z901,Z901⟩,(R u54 Z1936 54),(R u126 Z3209 126),Z5083⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5286,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1108,Z7191,Z1108,Z1108⟩,Z2295,Z3707⟩,⟨⟨Z492,Z5423,Z492,Z492⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7584,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2576,Z4758⟩,⟨⟨Z685,Z5754,Z685,Z685⟩,(R u100 Z1752 100),Z2897,Z4886⟩,⟨⟨Z924,Z6852,Z924,Z924⟩,(R u7 Z1996 7),Z3320,Z5109⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5318,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z7262,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2384 126),Z3758⟩,⟨⟨(R u28 Z552 28),Z5472,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u126 Z1533 126),Z7727,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2663 u116 116),Z4778⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5810,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R u100 Z1794 100),(R u121 Z2961 121),Z4920⟩,⟨⟨Z970,Z6892,Z970,Z970⟩,(R u121 Z2117 121),Z3390,Z5169⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5175,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z975 28),Z6897,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2128 121),Z3428⟩,⟨⟨(R u7 Z338 7),Z5323,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1221,Z7272,Z1221,Z1221⟩,(R u126 Z2393 126),Z3789⟩,⟨⟨(R u28 Z558 28),Z5480,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u126 Z1546 126),(R Z7774 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2689 u36 36),Z4785⟩,⟨⟨(R u32 Z770 32),Z5823,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u100 Z1848 100),(R u57 Z3029 57),Z4937⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,Z6939,Z1008,Z1008⟩,Z2194,Z3521⟩,⟨⟨(R u65 Z427 65),Z5384,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z7305 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2448 u103 103),Z3868⟩,⟨⟨(R Z596 u92 92),Z5503,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),(R Z7849 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u54 Z2786 54) 62),Z4806⟩,⟨⟨(R u65 Z854 65),Z6723,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1903,(R u124 (R (R Z3120 u92 92) u122 122) 124),Z5046⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5261,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u69 69),(R Z7080 u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R Z2267 u36 36) u60 60),Z3642⟩,⟨⟨Z480,Z5404,Z480,Z480⟩,⟨Z1387,Z7457,Z1387,Z1387⟩,(R u121 Z2535 121),Z4742⟩,⟨⟨Z644,Z5731,Z644,Z644⟩,Z1732,(R Z2872 u103 103),Z4868⟩,⟨⟨Z906,Z6775,Z906,Z906⟩,Z1963,(R (R Z3233 u61 61) u64 64),Z5091⟩⟩,⟨⟨⟨Z247,Z5294,Z247,Z247⟩,⟨(R Z1126 u118 118),(R Z7200 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2330,Z3719⟩,⟨⟨(R Z518 u15 15),Z5454,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7604,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2613,Z4764⟩,⟨⟨Z701,Z5775,Z701,Z701⟩,Z1757,(R (R Z2926 u116 116) u118 118),Z4893⟩,⟨⟨Z941,Z6868,Z941,Z941⟩,(R Z2053 u36 36),Z3353,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5180,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z6902,Z980,Z980⟩,(R (R Z2159 u46 46) u58 58),Z3446⟩,⟨⟨(R u7 Z342 7),Z5366,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u72 72) u96 96),Z7278,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,Z2402,Z3799⟩,⟨⟨(R u28 Z565 28),Z5485,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1557 32),Z7781,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2719,Z4791⟩,⟨⟨(R Z780 u15 15),Z5831,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u100 Z1855 100),(R u57 Z3033 57),Z4958⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5213,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z7006,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2210,Z3581⟩,⟨⟨Z440,Z5389,Z440,Z440⟩,⟨Z1331,Z7366,Z1331,Z1331⟩,Z2472,Z3882⟩,⟨⟨Z609,Z5558,Z609,Z609⟩,(R u65 Z1692 65),(R u62 (R u54 Z2792 54) 62),Z4810⟩,⟨⟨Z887,Z6732,Z887,Z887⟩,(R (R Z1920 u69 69) u103 103),(R u126 (R u121 Z3155 121) 126),Z5067⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5265,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1082,Z7141,Z1082,Z1082⟩,(R u100 Z2279 100),Z3649⟩,⟨⟨Z485,Z5409,Z485,Z485⟩,⟨(R Z1391 u92 92),(R Z7484 u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2544 121),Z4748⟩,⟨⟨Z654,Z5739,Z654,Z654⟩,(R u100 Z1741 100),(R (R Z2877 u87 87) u103 103),Z4875⟩,⟨⟨Z910,Z6789,Z910,Z910⟩,(R Z1976 u118 118),Z3263,Z5095⟩⟩,⟨⟨⟨Z293,Z5300,Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z7225 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2344,Z3733⟩,⟨⟨(R u79 Z531 79),Z5461,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1487,Z7629,Z1487,Z1487⟩,Z2632,Z4769⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5790,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z1779,(R u57 Z2947 57),Z4905⟩,⟨⟨Z947,Z6884,Z947,Z947⟩,(R u100 Z2073 100),Z3372,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5187,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z6912,Z986,Z986⟩,Z2171,Z3488⟩,⟨⟨(R u1 Z389 1),Z5373,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z7290 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2423 u15 15),Z3823⟩,⟨⟨Z577,Z5491,Z577,Z577⟩,⟨(R u79 Z1591 79),(R Z7792 u116 116),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R Z2766 u118 118),Z4795⟩,⟨⟨(R u1 Z814 1),Z5842,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u100 Z1865 100) u116 116),(R u124 (R u121 Z3047 121) 124),Z4978⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5219,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z7044,Z1049,Z1049⟩,Z2238,Z3609⟩,⟨⟨Z459,Z5394,Z459,Z459⟩,⟨(R Z1339 u122 122),Z7414,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2501,Z3886⟩,⟨⟨(R u79 Z626 79),Z5580,(R u79 Z626 79),(R u79 Z626 79)⟩,(R u65 Z1700 65),Z2832,Z4853⟩,⟨⟨Z895,Z6749,Z895,Z895⟩,Z1925,(R u126 Z3199 126),Z5079⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5274,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1103,Z7179,Z1103,Z1103⟩,(R u124 (R u100 Z2285 100) 124),Z3690⟩,⟨⟨Z489,Z5420,Z489,Z489⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7536,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u121 Z2551 121),Z4753⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5749,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u100 Z1749 100),Z2885,Z4883⟩,⟨⟨Z914,Z6814,Z914,Z914⟩,(R u7 Z1990 7),(R u126 (R u124 Z3302 124) 126),Z5099⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5313,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z7258,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2377 126),Z3741⟩,⟨⟨Z547,Z5466,Z547,Z547⟩,⟨Z1497,(R Z7658 u116 116),Z1497,Z1497⟩,Z2659,Z4775⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5797,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R Z1790 u36 36),(R u121 Z2956 121),Z4914⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6888,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u57 Z2089 57),Z3385,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5197,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z990 28),Z6925,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2186 u122 122),Z3503⟩,⟨⟨(R u65 Z418 65),Z5379,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z7300,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u79 Z2437 79),Z3840⟩,⟨⟨Z590,Z5496,Z590,Z590⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7828 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u62 (R u54 Z2777 54) 62),Z4802⟩,⟨⟨(R u65 Z845 65),Z5870,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u100 Z1870 100) u116 116),(R u121 Z3060 121),Z5036⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z7069,Z1067,Z1067⟩,Z2243,Z3620⟩,⟨⟨Z473,Z5399,Z473,Z473⟩,⟨(R u28 Z1347 28),Z7441,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2506,Z4734⟩,⟨⟨Z632,Z5717,Z632,Z632⟩,Z1706,Z2848,Z4861⟩,⟨⟨Z902,Z6761,Z902,Z902⟩,Z1937,(R u126 (R (R Z3210 u118 118) u122 122) 126),Z5084⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5288,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,Z7193,Z1113,Z1113⟩,Z2310,Z3708⟩,⟨⟨Z493,Z5424,Z493,Z493⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7598,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4759⟩,⟨⟨Z689,Z5761,Z689,Z689⟩,(R u100 Z1753 100),Z2912,Z4888⟩,⟨⟨Z926,Z6853,Z926,Z926⟩,(R u7 Z1997 7),Z3321,Z5112⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5319,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1182,(R Z7263 u116 116),Z1182,Z1182⟩,(R u126 Z2386 126),Z3759⟩,⟨⟨Z553,Z5473,Z553,Z553⟩,⟨(R u126 Z1535 126),(R Z7728 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2667,Z4780⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5815,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R u100 Z1799 100),(R u121 Z2962 121),Z4921⟩,⟨⟨Z971,Z6893,Z971,Z971⟩,(R u121 Z2119 121),Z3422,Z5171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18038 ok18038)
