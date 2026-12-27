import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s36237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 7969732111551181389844) (lf 57349)) (node (lf 24741897609229) (lf 1116987273641295900) (lf 111057654382666) (lf 24741897609229)) (node (lf 129206509478091) (lf 9150503904843137646664) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121098345) (lf 16845176874) (lf 8121098345) (lf 8121098345))) (node (node (lf 352267) (lf 116557292929052) (lf 909809593470238742) (lf 352267)) (node (lf 101716973740197) (lf 8633913990591875072044) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 9150566961834990714964) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 630578717441228808) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 918836587893719098) (lf 8781532974780047196196) (lf 10256632915856606773254)) (node (lf 69823216705583) (lf 7896161325630509187124) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526426865737) (lf 1117019159478976608) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941725) (lf 828737101985300488) (lf 1941725) (lf 1941725))) (node (node (lf 15235080355) (lf 117654187327499) (lf 1071978764487606314) (lf 15235080355)) (node (lf 1630279) (lf 963870382258569270) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 8191020978444014092300) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3473755) (lf 8191183112428646236180) (lf 1597573)) (node (lf 1433647) (lf 109957605818396) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104516) (lf 981894678385999944) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1126029664987136202) (lf 1130512370469748792) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 112161729912970) (lf 94564442800139) (lf 7453232287984164061210) (lf 112161729912970)) (node (lf 105015777091751) (lf 8412679162496524402732) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522515988) (lf 9150639019429028773972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056371) (lf 6789068426640514777096) (lf 2056371) (lf 2056371))) (node (node (lf 12416376969) (lf 918844284475113544) (lf 7969786164642314584102) (lf 12416376969)) (node (lf 12685090993) (lf 8634058110177997701172) (lf 12685090993) (lf 12685090993)) (node (lf 1117012018962530504) (lf 1053968765098475622) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195139) (lf 7305739390291907379208) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682631049378) (lf 119855828156506) (lf 972874282441506864) (lf 1026919682631049378)) (node (lf 7896134315035445444742) (lf 100064014630966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1603338648727339076) (lf 137998776467478) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391797) (lf 7969732107153134878732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 8191048005539336503318) (lf 4630585349)) (node (lf 16040583343) (lf 1053962166686400540) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097415308) (lf 9150639012831959007304) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856897103) (lf 138001460822078) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957257) (lf 963869282075574283) (lf 84669375315994) (lf 5435957257)) (node (lf 66524279136309) (lf 1035922480751755308) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 1117010363385905238) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 693629112224530440) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 981896878281670732) (lf 882796791798988838) (lf 32437539397651)) (node (lf 15235375299) (lf 9150639001836842729524) (lf 15235375299) (lf 15235375299)) (node (lf 122610245001371) (lf 1130500272620437512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8191237149027105013768) (lf 3244301) (lf 3244301))) (node (node (lf 3288653861) (lf 9329164384) (lf 8191246182614638837816) (lf 3288653861)) (node (lf 48933703852101) (lf 8043699252721969889338) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 1103478676735262756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 999876089398771724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473779) (lf 792716004769005590) (lf 1105927)) (node (lf 12550840499) (lf 128651317035036) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 112158642536524) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 16442523728) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 963870384875814966) (lf 7010555471708161441828) (lf 1220629)) (node (lf 1414164371814629402) (lf 819754096684089396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804116066455) (lf 119855223930970) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 8191093033839028895752) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1279038238836817932) (lf 116557293027412) (lf 828759092217905194) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 7822320307239519846454) (lf 125908377182403) (lf 125908377182403)) (node (lf 105785658228184424664186958) (lf 1130488178260787212) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211543) (lf 8781623031379431981064) (lf 3211543) (lf 3211543))) (node (node (lf 3825606665) (lf 1117021359777448042) (lf 1071961172301643838) (lf 3825606665)) (node (lf 119310502109321) (lf 1035930175722487866) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108012517094375590) (lf 1130514568285077542) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490121) (lf 8191264172823892541452) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 7305658332095684329492) (lf 155655)) (node (lf 1351104630041640972) (lf 1026919677798285340) (lf 999917870841004112) (lf 1351104630041640972)) (node (lf 129207314800843) (lf 8412670170690432434248) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1130507971886301232) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 6442680331) (lf 972859989864153110) (lf 1663115)) (node (lf 9002857885867424759956) (lf 900814489917128748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 1053958868151566420) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 7231754255613330292744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 963872584167505978) (lf 90166933454884) (lf 12282159251)) (node (lf 11732696719070564040734) (lf 8486457135990288580660) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12691900407449987498056) (lf 128651317035104) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523735135) (lf 972852292208640008) (lf 8523735135) (lf 8523735135))) (node (node (lf 3557138469) (lf 1053959967663112203) (lf 828759093828583472) (lf 3557138469)) (node (lf 98531217785703672605851654) (lf 981884780768084022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 1130534358286712852) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 6789077436038792790028) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3244383) (lf 855765300040679444) (lf 1597575)) (node (lf 7449485359) (lf 112156629106716) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 1080973869248675912) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 1103500668310323256) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 1035922481624170540) (lf 747682207518474266) (lf 647215)) (node (lf 105015642841255) (lf 981879283209945132) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237829) (lf 1117009264277127252) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056518695862450) (lf 8191020976244990836744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1515669) (lf 1026930675263766600) (lf 7231952430489609371686) (lf 1515669)) (node (lf 1597507) (lf 1026919677798645812) (lf 1597507) (lf 1597507)) (node (lf 1558297154224275482) (lf 1080992561886003306) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3285391) (lf 8191183105831576469512) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682631049348) (lf 126452897726560) (lf 7305766438277950718008) (lf 1026919682631049348)) (node (lf 8486466157489704943750) (lf 8855473083357955145782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 137999044395034) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522869) (lf 747674506776330252) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 7010501420816051503126) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 126450683084828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 1117002667207360584) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 1130534361507938372) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 1080962874132037643) (lf 6789149506826970382372) (lf 1812111379)) (node (lf 12416639157) (lf 1116987274044571692) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 1035945570495938646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7453178234893030866952) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1035940073810214988) (lf 891803991053746214) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1116991672091082804) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 1103490769484300296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 7969885227341442498568) (lf 3162383) (lf 3162383))) (node (node (lf 3825606695) (lf 1080989264223535204) (lf 909828286778523704) (lf 3825606695)) (node (lf 48933166948361) (lf 9150539925943575281722) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 1130507971080994852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 792710505600253964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3449251) (lf 828744800177422358) (lf 581639)) (node (lf 12282388643) (lf 6862999537914772619308) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 9150639015030982262860) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 134704670769240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836931262867980292) (lf 100064887046198) (lf 8191147092427720228900) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 837768495193604148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076770979996205891734) (lf 8855473103149164445786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521802424) (lf 6494001586253917896712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 909828284765110314) (lf 6375596059)) (node (lf 117111478853765) (lf 900819989488533558) (lf 117111478853765) (lf 117111478853765)) (node (lf 105785658223678075989245982) (lf 1130504670935449612) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 5682263784414951669772) (lf 3326231) (lf 3326231))) (node (node (lf 10920940896786848202788) (lf 1117024657037197323) (lf 972885277557784644) (lf 10920940896786848202788)) (node (lf 972888033719779464) (lf 1026922978078392378) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755045) (lf 134701315325990) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293515) (lf 6124994653782087483412) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 81370840121364) (lf 286739)) (node (lf 103915460010125) (lf 100062001020956) (lf 999917871512141912) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 954873080621727816) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098570) (lf 138000521101360) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 136348770959388) (lf 6493992588950267789338) (lf 42334217805837)) (node (lf 1499191) (lf 918828888426643500) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8486529211176512684116) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7969624018563054534664) (lf 2007251) (lf 2007251))) (node (node (lf 963870385950048390) (lf 1035930178205564986) (lf 999889284209819684) (lf 963870385950048390)) (node (lf 12819292335) (lf 963869282746941492) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 8855473108646722584676) (lf 14564384981) (lf 14564384981)) (node (lf 1040505) (lf 7231916385199915925512) (lf 1040505) (lf 1040505))) (node (node (lf 99517413499043) (lf 117656804900950) (lf 855780693203468336) (lf 99517413499043)) (node (lf 127007083520195) (lf 8855419040162426601526) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 1130500273559961622) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 693631311247785996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3514795) (lf 891794097059708948) (lf 1335443)) (node (lf 4228243495) (lf 116554675683356) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 8855464086054305038408) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 1130534360702631992) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 94566456066059) (lf 7969822186842263846938) (lf 1433735)) (node (lf 7010591510958326464662) (lf 1026915279752134700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 8634058128869695373398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007221) (lf 7010438362724686807048) (lf 2007221) (lf 2007221))) (node (node (lf 14564139157) (lf 1080973869248479243) (lf 7969822193439333613606) (lf 14564139157)) (node (lf 13356277955) (lf 1116991671688233012) (lf 13356277955) (lf 13356277955)) (node (lf 122610379350227) (lf 1130485978969063432) (lf 122610379350227) (lf 122610379350227)) (node (lf 3383707) (lf 855758701360300040) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427555) (lf 131948912312331) (lf 855785091249979448) (lf 127005338427555)) (node (lf 57729259987013) (lf 1116992771602710582) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820260036) (lf 1130511268944838682) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 7231871351402665394188) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 7453232285785140805654) (lf 11074084997)) (node (lf 16174686381) (lf 8456503324) (lf 16174686381) (lf 16174686381)) (node (lf 7449731147) (lf 963882476886474828) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 138001997692998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 98965107228724) (lf 747687705076613156) (lf 12013707411)) (node (lf 16711622839) (lf 7896026217641687826484) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881943) (lf 9150666042126304673878) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 693629116385280008) (lf 16577650871) (lf 16577650871))) (node (node (lf 119857170497674) (lf 1117004866834595916) (lf 909818391173873702) (lf 119857170497674)) (node (lf 97926090784102505085681668) (lf 8043618185729653817398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 1130522262853320712) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 909801896888844296) (lf 3293455) (lf 3293455))) (node (node (lf 7046897703) (lf 1080990363735162982) (lf 972878681561825336) (lf 7046897703)) (node (lf 57729796874249) (lf 9150548933142830039098) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 137999849701414) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 7231952416195958210572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3219847) (lf 7453340372176197894166) (lf 1630343)) (node (lf 6863008549520194945170) (lf 810742499382820908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 1117004866230616140) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 138003608305758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 1053942377423388726) (lf 7969822192339821985828) (lf 14295408787)) (node (lf 1548475) (lf 8633977045384704884788) (lf 1548475) (lf 1548475)) (node (lf 53332287348821) (lf 9150666044325327929434) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 7305658325498614562824) (lf 2056411) (lf 2056411))) (node (node (lf 1335331) (lf 1117009264881107028) (lf 101162049536042) (lf 1335331)) (node (lf 125907840311429) (lf 918834387998048310) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967062734) (lf 137998105182220) (lf 14967062734) (lf 14967062734)) (node (lf 3293467) (lf 6493920523659648335884) (lf 3293467) (lf 3293467))) (node (node (lf 58827831861283) (lf 136348502573176) (lf 909835983359918150) (lf 58827831861283)) (node (lf 58829979623499) (lf 1035930177333149754) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 138001057775658) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440973) (lf 7010438369321756573716) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7231952420594004721684) (lf 1106053)) (node (lf 1062946280693858444) (lf 102261024309276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 9150548940839411433544) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 1130534360165761072) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 810742494416699403) (lf 747682203357724698) (lf 112711552835717)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8855473099850629562452) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 14563860629) (lf 1116994971498381370) (lf 855775192826593318) (lf 14563860629)) (node (lf 1564861) (lf 963869284760207412) (lf 1564861) (lf 1564861)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 991329) (lf 8191147077034557440008) (lf 991329) (lf 991329))) (node (node (lf 125906229502117) (lf 1053962166686400523) (lf 891809488611885104) (lf 125906229502117)) (node (lf 118211393151171) (lf 1035927976699232310) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 6789140486433576091660) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3457381) (lf 8191327227616722354196) (lf 1089541)) (node (lf 12819243183) (lf 117654187327516) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 8855473093253559795784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 138001460625470) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 900818886352863243) (lf 8191210137324945391642) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1116987273641721900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 1026938369496318038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 675614716265152520) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 109959619084299) (lf 7453340380972290916390) (lf 14564139145)) (node (lf 13624729795) (lf 1026919679543509044) (lf 13624729795) (lf 13624729795)) (node (lf 121510733439131) (lf 1103473177297993736) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260681) (lf 7305793433487435923464) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583015338118) (lf 136347495694347) (lf 7969876246530466807864) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 8486403096093294919738) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820014244) (lf 1130525562596212762) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211583) (lf 828739301008556044) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 747680008495218710) (lf 13221601413)) (node (lf 3959857203) (lf 1080990361923141660) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 1026932871938179148) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 1130525565817438282) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161207443) (lf 837769595309211702) (lf 90165322530852) (lf 14161207443)) (node (lf 2039993) (lf 8486322028001467220020) (lf 2039993) (lf 2039993)) (node (lf 122609976631447) (lf 1035947767908532314) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121032793) (lf 6789140484234552836104) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 963886874261880843) (lf 91266445082662) (lf 15944730714125)) (node (lf 117111478853827) (lf 8633913996089433210934) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 972852292208951304) (lf 3227925) (lf 3227925))) (node (node (lf 7046832165) (lf 126453166358630) (lf 891817186803892286) (lf 7046832165)) (node (lf 99135754527527676485877768) (lf 8634058113476532584506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805189808295) (lf 1130504672680280102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 828739304229896204) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960357789828) (lf 94567328481308) (lf 7453367393773962166294) (lf 109960357789828)) (node (lf 1387139475112869908) (lf 819749698637578284) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1728595) (lf 9150548947436481200212) (lf 1728595) (lf 1728595)) (node (lf 132507124990128) (lf 5534653800828964536328) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295670933) (lf 1116992772475125814) (lf 7305793448880598712356) (lf 14295670933)) (node (lf 1548461) (lf 918833286473154612) (lf 1548461) (lf 1548461)) (node (lf 66526963769431) (lf 1053967664244621408) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056381) (lf 8191102041038283653128) (lf 2056381) (lf 2056381))) (node (node (lf 11208532131) (lf 116557561708628) (lf 111057654333482) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8855392018564662329398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 1130494775867523092) (lf 6510338137) (lf 6510338137)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 90068884532267569981440010) (lf 819749693805658140) (lf 8191327255104513048646) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 9150666026733141884986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161893) (lf 138002265882666) (lf 7584161893) (lf 7584161893)) (node (lf 3178833) (lf 6493992585651732906004) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 8191093040436098662420) (lf 155653)) (node (lf 26941055082509) (lf 94566456066076) (lf 1071967769371213898) (lf 26941055082509)) (node (lf 120410282221763) (lf 918844283602698312) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161865) (lf 138004682096682) (lf 7584161865) (lf 7584161865))) (node (node (lf 614411) (lf 117656804573212) (lf 909809595080851478) (lf 614411)) (node (lf 103915996995749) (lf 9150422824656682041388) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 981901275455766612) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 6493884492663606050824) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 954865384644313146) (lf 7969903257133114802212) (lf 10256777031044682629126)) (node (lf 69823216705567) (lf 8043735278220454035508) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769417) (lf 126452293746784) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 855758700152176648) (lf 1941693) (lf 1941693))) (node (node (lf 1017911383462019235) (lf 117657073090646) (lf 7231952435987167510576) (lf 1017911383462019235)) (node (lf 56630687899719) (lf 8855401025763917086774) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 1130512368053829652) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 666609717644263436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138823) (lf 3490139) (lf 828743702276407316) (lf 1138823)) (node (lf 3288719403) (lf 1026930672914726940) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 1026930672914923592) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1126030764498763978) (lf 1130514569493037112) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 139275) (lf 94567328907308) (lf 747682205907861530) (lf 139275)) (node (lf 105015777091735) (lf 8634040091381441675308) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 1053958869493825620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 14563860617) (lf 963880280480464968) (lf 792724800862027814) (lf 14563860617)) (node (lf 1548465) (lf 8855419039062914973748) (lf 1548465) (lf 1548465)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7453313342881852227592) (lf 3227907) (lf 3227907))) (node (node (lf 1026915284114751620) (lf 119855223881739) (lf 96764003221552) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 8486529194683838267446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603338648727339044) (lf 1130534358420930582) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424565) (lf 8191093036038052151308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 693636812966674454) (lf 1409392645)) (node (lf 1450033) (lf 1080983764853276700) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1053952272424058952) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 1026919677798285323) (lf 972862188887408666) (lf 5436219409)) (node (lf 8120639543) (lf 1053936879261270060) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 117656200675414) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 6789095448238279049224) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 112156629106699) (lf 7969876236634862157862) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1053941277307781172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 120410684874907) (lf 1130504670667014152) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 882780300735184904) (lf 3260685) (lf 3260685))) (node (node (lf 3825524773) (lf 1035953267949748324) (lf 891813888269008952) (lf 3825524773)) (node (lf 57729796874309) (lf 8855355991966666555450) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1130500274499485732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 76972793610252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3252619) (lf 7231952421693516349462) (lf 73735)) (node (lf 12148170915) (lf 1117024657037197340) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 9150611993433217990732) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 16845176912) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465171) (lf 981884783653765174) (lf 7305703376888051138596) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 837768493180338228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571270) (lf 9150612001129799385178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 738665112659066888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 156132597465100) (lf 116554675683339) (lf 972874282441244714) (lf 156132597465100)) (node (lf 117111747322053) (lf 8043681236124437119030) (lf 117111747322053) (lf 117111747322053)) (node (lf 105784551419033653416149022) (lf 1130493675819008012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 999873891047030792) (lf 3227927) (lf 3227927))) (node (node (lf 7046897713) (lf 128651921178730) (lf 891820483728162884) (lf 7046897713)) (node (lf 118760746303684) (lf 1116994970223116346) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108016365720617126) (lf 137999850012710) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162443) (lf 999876089399083020) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 7453232284685629177876) (lf 155659)) (node (lf 1351106279510409228) (lf 1035926877187244060) (lf 118754235842640) (lf 1351106279510409228)) (node (lf 129207314768067) (lf 8486457146985404858440) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801099) (lf 1130511270421233712) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 9328918556) (lf 999881587628425238) (lf 1155085)) (node (lf 9002839869819446395028) (lf 8486403088396713525292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1080980466318442580) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 7305541231908302716936) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 981886982408585274) (lf 8191327236412815376420) (lf 14429642899)) (node (lf 96114251522628260181950494) (lf 9150539922645040398388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12691900407449987481672) (lf 1117024657037197408) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8523735103) (lf 999873890375516168) (lf 8523735103) (lf 8523735103))) (node (node (lf 6778363941) (lf 1080981567373705302) (lf 7969822198936891752496) (lf 6778363941)) (node (lf 98531217821735768226848774) (lf 8412697182392592056374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772459235) (lf 1130488178931875862) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 675616916899020812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3277151) (lf 7969876226739257507860) (lf 1204363)) (node (lf 3154468903) (lf 1117004865827602460) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 1117002666804510792) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 1130525564609478712) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 1053936877918584843) (lf 828746997589950490) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 8634058105779951190060) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 981902372954128470) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040053) (lf 5682272789415183171592) (lf 2040053) (lf 2040053))) (node (node (lf 1777813) (lf 1026930675532202056) (lf 7305739406784581795878) (lf 1777813)) (node (lf 4765294659) (lf 1035926877187604532) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224209946) (lf 1117021358905032810) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 828737105206640648) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 126450683084811) (lf 7453340390867895566392) (lf 1368103)) (node (lf 1646665) (lf 1035927978309894198) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 1130500273828397082) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359031) (lf 6494001588452941152268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 6789149499130388987926) (lf 4630814725)) (node (lf 11879702701) (lf 128649974775836) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 954875277631717452) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 1130514570432561222) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 7010510435711887654948) (lf 1812127763)) (node (lf 136901614297269) (lf 6863008549512073887796) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038389123694614) (lf 8855491115348650704982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 693629114774667272) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 1053954470104891403) (lf 7969885243834116915238) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 7379535399074901999670) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224362949183415074970) (lf 1130512367248523272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 3288653833) (lf 1117018061242564708) (lf 972878680488017976) (lf 3288653833)) (node (lf 57729259970569) (lf 954865384040333370) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 137999715794980) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260741) (lf 7969786150348663422988) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3473785) (lf 8191183113528157863958) (lf 1122439)) (node (lf 12282388627) (lf 810742497369554988) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1053954471447314508) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 138003205652568) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981046450943836164) (lf 1026920779927552054) (lf 792723701350400036) (lf 10182981046450943836164)) (node (lf 1126004373065261210) (lf 7822320306140008218676) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061472918) (lf 1035947769519194202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 6789149491433807593480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112407) (lf 1053958868151468043) (lf 101160438923306) (lf 4228112407)) (node (lf 125907571875973) (lf 918834385984782390) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610245099727) (lf 1130507969470382092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 10920940896786177097736) (lf 1117024658312331376) (lf 107759119499332) (lf 10920940896786177097736)) (node (lf 118760746303624) (lf 8634112156672061128762) (lf 118760746303624) (lf 118760746303624)) (node (lf 57731273498697) (lf 137999850209318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342667) (lf 675621310784782356) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 6789194534027151147028) (lf 548883)) (node (lf 130303739076749) (lf 1035927976698888220) (lf 1071975465952804952) (lf 130303739076749)) (node (lf 8634058123378647646346) (lf 8043744296414825070664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098538) (lf 1130525564072607792) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 9060728860) (lf 6789140494130157486106) (lf 80999653353768227677749252)) (node (lf 34638441930791) (lf 9150503889449974857772) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569923) (lf 8855464092651374805076) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8190984947447971807240) (lf 2007219) (lf 2007219))) (node (node (lf 1237141) (lf 1053944576715079738) (lf 1071946878650482724) (lf 1237141)) (node (lf 105015911309487) (lf 8634040095779488186420) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762043081) (lf 9150621013826612281444) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040497) (lf 7453277314084833198088) (lf 1040497) (lf 1040497))) (node (node (lf 125905692565667) (lf 117657073336406) (lf 7305793455477668479024) (lf 125905692565667)) (node (lf 118211393167559) (lf 9150566945342316298294) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007363) (lf 1130504671606538262) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 6493947545257412608012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3375461) (lf 909808493958610964) (lf 1597587)) (node (lf 7449468967) (lf 1026937269984591900) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 9150611991234194735176) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 1130511271360757822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 94567329153068) (lf 8191183115727181119514) (lf 1695879)) (node (lf 9076653869361651925158) (lf 1035922479141093420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 8855419057754612645974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 7231799291609604079624) (lf 8523817079) (lf 8523817079))) (node (node (lf 1515657) (lf 1080973871060746312) (lf 8191183122324250886182) (lf 1515657)) (node (lf 13624713411) (lf 98964503003188) (lf 13624713411) (lf 13624713411)) (node (lf 122610379350219) (lf 1130488177992351752) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 7969849198544423469064) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298467) (lf 131950724382816) (lf 8781505964177399201848) (lf 127005875298467)) (node (lf 40136939708425) (lf 7527172404258653405242) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820260004) (lf 1130512368456482842) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473723) (lf 7305658327697637818380) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 747680006884605974) (lf 13221568645)) (node (lf 131953275027628) (lf 1035953265466703900) (lf 131953275027628) (lf 131953275027628)) (node (lf 6375989319) (lf 963882478899740748) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 1130534361642156102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 98964502642699) (lf 8781397866791225835556) (lf 14161191059)) (node (lf 1515701) (lf 8043600170231632674868) (lf 1515701) (lf 1515701)) (node (lf 135804250415303) (lf 1080981566769725526) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117028512710705334) (lf 6125057697579801018376) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119859250946186) (lf 1117004867103031372) (lf 8781559997477323096102) (lf 119859250946186)) (node (lf 97926681079912863791333380) (lf 837769592691966006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 7969903241739952013320) (lf 3326223) (lf 3326223))) (node (node (lf 7046750217) (lf 1117019160754192486) (lf 999900279326097464) (lf 7046750217)) (node (lf 57730333745161) (lf 963872583295090746) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941383) (lf 1103478676869480486) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 828739302619283468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3416479) (lf 8191210135125922136086) (lf 1122313)) (node (lf 1482805) (lf 819749696624312364) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 963886874932985940) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 1130534363252768862) (lf 7583965233) (lf 7583965233))) (node (node (lf 117110136283283) (lf 1053942375476805643) (lf 828752498369429540) (lf 117110136283283)) (node (lf 12685107381) (lf 9150485879449511854132) (lf 12685107381) (lf 12685107381)) (node (lf 48934106603593) (lf 1080983765792981082) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056379) (lf 7453232278088559411208) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 1117009265149542484) (lf 972881979022753834) (lf 2617548835)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967029966) (lf 1130525561656688652) (lf 14967029966) (lf 14967029966)) (node (lf 3375389) (lf 6789068428839538032652) (lf 3375389) (lf 3375389))) (node (node (lf 90067113590792198824411146) (lf 136347898544139) (lf 8781560015069509140550) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 8855491099955487916090) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032807) (lf 138001460477994) (lf 8121032807) (lf 8121032807)) (node (lf 3457357) (lf 675621314945531924) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7305739396888977145876) (lf 1138821)) (node (lf 1062952877965025420) (lf 1116994970222805020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388921869) (lf 963880279876485192) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 1130507972423172152) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 94567463469188) (lf 837764098019508268) (lf 6494001596149522546714) (lf 94567463469188)) (node (lf 93696104730989123407855654) (lf 8486457131592242069548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 9150621005030519259220) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 1237129) (lf 102263037575179) (lf 91266444771366) (lf 1237129)) (node (lf 12819308721) (lf 981883681256456244) (lf 12819308721) (lf 12819308721)) (node (lf 14564368585) (lf 1080989263351119972) (lf 14564368585) (lf 14564368585)) (node (lf 925793) (lf 792708308187611144) (lf 925793) (lf 925793))) (node (node (lf 125905692565637) (lf 1080983764853276683) (lf 7969885249331675054128) (lf 125905692565637)) (node (lf 127007486173379) (lf 1053942375477149750) (lf 127007486173379) (lf 127007486173379)) (node (lf 8634112179769926238370) (lf 137998776270870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 7010501415318493364236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3506533) (lf 972858890352525332) (lf 872488965)) (node (lf 16040468655) (lf 1117010363385823260) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 9150620998433449492552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929895) (lf 1130522266477199422) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 918833285130780683) (lf 891797393983979546) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 94566456492076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1035945568885276758) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7969669054559328321544) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878684649324680) (lf 109960491941960) (lf 8191210143922015158310) (lf 972878684649324680)) (node (lf 14161600707) (lf 8634112153373526245428) (lf 14161600707) (lf 14161600707)) (node (lf 121510733373595) (lf 1130494775062216712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 136348770959456) (lf 882806689014251576) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 8855337977568157040698) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 137999044902938) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 891789696731267084) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 8781397859094644441110) (lf 11074183301)) (node (lf 3557187619) (lf 1117019159478976540) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 1035940071327137868) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913796814) (lf 138002266128458) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013756563) (lf 837769595577647158) (lf 972867685371428900) (lf 12013756563)) (node (lf 1531963) (lf 8633895980591412068404) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1053962166686449754) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032761) (lf 7231862342004387381256) (lf 8121032761) (lf 8121032761))) (node (node (lf 1279038238836817932) (lf 963886877818667092) (lf 8191327237512327004198) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 8855274924974350483510) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825498701915) (lf 1103463281961631756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 74773770665992) (lf 3277077) (lf 3277077))) (node (node (lf 3825508361) (lf 1080992560946429963) (lf 909831585313407038) (lf 3825508361)) (node (lf 119310502125765) (lf 8855419042361449857082) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 1130507971215212582) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408201) (lf 7969849200743446724620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1138699) (lf 100064886702108) (lf 882787997316579350) (lf 1138699)) (node (lf 11363446580124630417428) (lf 7527109346167288709164) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5839167571) (lf 963886876946251860) (lf 5839167571) (lf 5839167571)) (node (lf 16175186096) (lf 5682227753418909384712) (lf 16175186096) (lf 16175186096))) (node (node (lf 117110136283269) (lf 100064618856502) (lf 882795692287361060) (lf 117110136283269)) (node (lf 12685058221) (lf 8633995059783214399540) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882121) (lf 1117018059967332448) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007277) (lf 747672311913824264) (lf 2007277) (lf 2007277))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 999917870841004074) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338129) (lf 137998641741844) (lf 6510338129) (lf 6510338129)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845))) (node (node (lf 1417261) (lf 94564442800156) (lf 972886378143219782) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1116994970625966138) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 16844980266) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 6789140490831622602772) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 747678904822841364) (lf 286725)) (node (lf 1351106279510458404) (lf 981883680853491740) (lf 972888577166475338) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 7896161336625625464904) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032777) (lf 1103483075587145776) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155211) (lf 117653515763723) (lf 972859988790345750) (lf 1155211)) (node (lf 99517816152213) (lf 837764097147093036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 1026937269984690260) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 6789032397843495747592) (lf 811059) (lf 811059))) (node (node (lf 10256777044238822162438) (lf 954865384912748602) (lf 8191264186018032074788) (lf 10256777044238822162438)) (node (lf 11732412989545260630046) (lf 954862083492184116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691792317210438565960) (lf 1080992560946430048) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1810621) (lf 882780298319052808) (lf 1810621) (lf 1810621))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 7305739412282139934768) (lf 1351717)) (node (lf 56630687883331) (lf 9150548930943806783542) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024067) (lf 137998642053140) (lf 6913024067) (lf 6913024067)) (node (lf 3408169) (lf 8781316788803793485836) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204359) (lf 3539291) (lf 8781478922788425629716) (lf 1204359)) (node (lf 3288719399) (lf 1117002666804314140) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 1035937872303882312) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 134702523088952) (lf 16175177963) (lf 16175177963))) (node (node (lf 139271) (lf 1026915282100977708) (lf 7969741122048971030554) (lf 139271)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522401300) (lf 9150666041026793046100) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 666607517010395144) (lf 1859763) (lf 1859763))) (node (node (lf 14564139159) (lf 109960223260744) (lf 8781442903887011250214) (lf 14564139159)) (node (lf 1515697) (lf 9150566944242804670516) (lf 1515697) (lf 1515697)) (node (lf 52232909840411) (lf 1117019159881777254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 828737103596027912) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682161262724) (lf 119856096591962) (lf 972874283515314224) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1026920779055136822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134550210374361710628) (lf 1130493676758532122) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473717) (lf 738667311682322444) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 6125057705276382412822) (lf 4630618117)) (node (lf 7583703085) (lf 119855223881756) (lf 7583703085) (lf 7583703085)) (node (lf 5436465227) (lf 9150666034429723279432) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 1130512371275055172) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 1026919680415924276) (lf 747687700915863588) (lf 1204243)) (node (lf 8120639541) (lf 9150666019036560490540) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7010456377123196321800) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 1026932874287022156) (lf 8191237165519779430438) (lf 50031738740763)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 1130507969201946632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7453376393276635529224) (lf 3293453) (lf 3293453))) (node (node (lf 2617548809) (lf 1053967664244621323) (lf 8781541992974418231352) (lf 2617548809)) (node (lf 44535120437257) (lf 9150503897146556252218) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1103483074781839396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 6789194529629104635916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3408249) (lf 7305739397988488773654) (lf 188423)) (node (lf 12148170899) (lf 131949851967516) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770998051014) (lf 1026932873683042380) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 138004682096720) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 100064618610742) (lf 792723699739787300) (lf 29139004465157)) (node (lf 105015911276699) (lf 8633913994989921583156) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191327264458147414166) (lf 1026940570264436826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708437720) (lf 8781388844198808289288) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080595991) (lf 116557561462868) (lf 96764002959402) (lf 2080595991)) (node (lf 125907840344261) (lf 900819987475267638) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658228184424664121374) (lf 137998104870924) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 1071931485487693832) (lf 3277079) (lf 3277079))) (node (node (lf 7046832137) (lf 128652189614186) (lf 7969885260326791331908) (lf 7046832137)) (node (lf 972888033719779464) (lf 102263037886522) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 1130522264866586662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 76972793921548) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 828743699055067156) (lf 286731)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 122052770775120) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 8634031099575349706824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740152582149) (lf 125351036682251) (lf 1071939182069088278) (lf 24740152582149)) (node (lf 9002857884217955877012) (lf 9150485875051465343020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1117009263874277460) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 7453115184498247565320) (lf 2056437) (lf 2056437))) (node (node (lf 14429905047) (lf 981886982677020730) (lf 972867686445547556) (lf 14429905047)) (node (lf 12819325111) (lf 954862085505450036) (lf 12819325111) (lf 12819325111)) (node (lf 119311441764553) (lf 131949851967584) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523604031) (lf 74773770354696) (lf 8523604031) (lf 8523604031))) (node (node (lf 6778429477) (lf 1117010364392734806) (lf 828759095439196208) (lf 6778429477)) (node (lf 98531217821735768159698950) (lf 8486484158687564480566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 6051225687487578062860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3318163) (lf 891794095449096212) (lf 1335435)) (node (lf 4228243499) (lf 112158642372636) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 109959619280968) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 134702523285560) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 1080958476085461003) (lf 7010591495007622332442) (lf 1433739)) (node (lf 105015642742935) (lf 9150566939844758159404) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 8412697199984778100822) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 6124994647185017716744) (lf 2007269) (lf 2007269))) (node (node (lf 12416360585) (lf 1035937874786959432) (lf 7453313359374526644262) (lf 12416360585)) (node (lf 5033730115) (lf 1053941275965521972) (lf 5033730115) (lf 5033730115)) (node (lf 1558295504352788506) (lf 1117024657439916144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 8781478916191355863048) (lf 3350935) (lf 3350935))) (node (node (lf 6912663591) (lf 128649974775819) (lf 855785089639366712) (lf 6912663591)) (node (lf 44535120453701) (lf 1053942376819408950) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 1130504671874973722) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 6789149493632830849036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7231871356900223533078) (lf 9463472261)) (node (lf 132503030849709) (lf 131948912312348) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 138001997496390) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 1515703) (lf 7379517383576880857140) (lf 1515703) (lf 1515703)) (node (lf 119311441748167) (lf 9150639020528540401750) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7969687068957837836296) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868947) (lf 1080976068271767563) (lf 8191246172719034187814) (lf 120409073868947)) (node (lf 55531042054213) (lf 7527109351664846848054) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224371956382669815962) (lf 1130514566271811592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 891787499989942280) (lf 3244303) (lf 3244303))) (node (node (lf 7046832167) (lf 125352782102539) (lf 101162049732664) (lf 7046832167)) (node (lf 57730333810761) (lf 8043744288718243676218) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526599) (lf 134701181108260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 792710507210866700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3539321) (lf 828744801788035094) (lf 1237127)) (node (lf 12550824099) (lf 8486313016404165951532) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 9150666036628746534988) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210993) (lf 1130534362850115672) (lf 7584210993) (lf 7584210993))) (node (node (lf 10182981059645083369476) (lf 1035927979182309430) (lf 7010591500505180471332) (lf 10182981059645083369476)) (node (lf 1126003273486450842) (lf 900818887963639860) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076798001593970114710) (lf 8855491117547673960538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905573990584) (lf 7010510420318724866056) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375596055) (lf 1080980466318344203) (lf 972878680487821354) (lf 6375596055)) (node (lf 125908377247941) (lf 8633995060882726027318) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610177982670) (lf 1130512367516958732) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 58827831877675) (lf 131949851967499) (lf 8191327254005001420868) (lf 58827831877675)) (node (lf 118760746287240) (lf 8855473085556978401338) (lf 118760746287240) (lf 118760746287240)) (node (lf 7047274597) (lf 1130534359494672422) (lf 7047274597) (lf 7047274597)) (node (lf 3375437) (lf 6493929535256949604372) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 792714905257377812) (lf 548899)) (node (lf 846773498580074636) (lf 1053942375476805660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 963880277863219272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545428901930) (lf 134701986414640) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 8455946251) (lf 7969732114849716273178) (lf 81000833945388945089052676)) (node (lf 34638441930775) (lf 918828890439909420) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569875) (lf 9150611997831264501844) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 630578721601978376) (lf 2056439) (lf 2056439))) (node (node (lf 10134659209) (lf 1080966174479351866) (lf 792724797103882278) (lf 10134659209)) (node (lf 105015844192430) (lf 8855401024664405458996) (lf 105015844192430) (lf 105015844192430)) (node (lf 14564384969) (lf 1035953267077333092) (lf 14564384969) (lf 14564384969)) (node (lf 1040481) (lf 792708306576998408) (lf 1040481) (lf 1040481))) (node (node (lf 125906229436579) (lf 119853210615819) (lf 882802289357127728) (lf 125906229436579)) (node (lf 127007486189767) (lf 981884782781349942) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 6125057699778824273932) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3391845) (lf 972858889278717972) (lf 1597603)) (node (lf 7449600047) (lf 1117009263874179100) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1026930674659786824) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1130512370872401982) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 819754097556504628) (lf 828747000811290650) (lf 1695919)) (node (lf 9076653869361651925142) (lf 1053936877919010860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 9150566962934502342742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 7305586267904576503816) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777801) (lf 1117002668079775816) (lf 828753597881057318) (lf 1777801)) (node (lf 14161584323) (lf 8634103146174271488052) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350171) (lf 1103472077786349576) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 8191210127429340741640) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 136347495694343) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 48933703852103) (lf 8043681238323460374586) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099004218327990436) (lf 1130514567479771162) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506491) (lf 7453232280287582666764) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7969741119849947774998) (lf 10000375941)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 138002265931850) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 98965375664180) (lf 792723697592254500) (lf 10403111059)) (node (lf 16711622837) (lf 819754094670823476) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1117010363788755030) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 738665108498317320) (lf 2039929) (lf 2039929))) (node (node (lf 981886983751221386) (lf 112158642372619) (lf 972868784883367974) (lf 981886983751221386)) (node (lf 97926681115943860034904068) (lf 8412553067204515938358) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 121510666338508) (lf 134699302060040) (lf 121510666338508) (lf 121510666338508)) (node (lf 3178773) (lf 8191264170624869285896) (lf 3178773) (lf 3178773))) (node (node (lf 3825606693) (lf 126452897923174) (lf 8781650079365475319864) (lf 3825606693)) (node (lf 99135754527527676485877828) (lf 981886979791339578) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941351) (lf 1130500274633703462) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 7969822179145682452492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 855766399552307222) (lf 4899086345)) (node (lf 31339638464533) (lf 8412535047308448284716) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298487312) (lf 8412679184486756958292) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175186156) (lf 138004682096744) (lf 16175186156) (lf 16175186156))) (node (node (lf 12147925125) (lf 1053942377691824182) (lf 8781478931584518651940) (lf 12147925125)) (node (lf 12685107373) (lf 900818889976905780) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 1117012562812010586) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 747672310303211528) (lf 2056429) (lf 2056429))) (node (node (lf 2885984291) (lf 116557293273172) (lf 1071964470836232234) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 954863183003811894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610177982670) (lf 1130534357749841932) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 90068884478223274941366282) (lf 136348771008632) (lf 972886377069412422) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 9150639005135377612858) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274569) (lf 138001863180330) (lf 7047274569) (lf 7047274569)) (node (lf 3490125) (lf 693635713455046676) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 828743700665794580) (lf 1204357)) (node (lf 1062952877763625100) (lf 102263037575196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 981894676372734024) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764565946594) (lf 1103489673193881656) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112159649513604) (lf 918828887084204043) (lf 6789149501329412243482) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 9150539918246993887276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 1035944470984310868) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 666607514460258312) (lf 2056419) (lf 2056419))) (node (node (lf 1515671) (lf 102263910547514) (lf 6789194543922755797030) (lf 1515671)) (node (lf 1564857) (lf 8412697181293080428596) (lf 1564857) (lf 1564857)) (node (lf 16711885013) (lf 1117018060370149476) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 8781442887394336833544) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436549) (lf 1080983766665396314) (lf 891809490222497840) (lf 125906229436549)) (node (lf 127008023044291) (lf 1080963973644025910) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7305649320498383061004) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 6125012669280108625942) (lf 1409359877)) (node (lf 12819226791) (lf 117656200593436) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472097464460) (lf 1035937873914544200) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574827) (lf 1130525565012131902) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 954862082686615563) (lf 891797395594592282) (lf 5435957261)) (node (lf 1515577) (lf 9150611975841031946284) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1053959967663194198) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 8191029983444245594120) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 954875280248963148) (lf 855775195645329446) (lf 1269787)) (node (lf 15235342531) (lf 9150620987438333214772) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066955) (lf 137997836435464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 882780299124572168) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652230) (lf 9060728928) (lf 891813886658396216) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 9150485882748046737466) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277119) (lf 909804095509184524) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 855766396733571094) (lf 13221666949)) (node (lf 3959873587) (lf 126452293746716) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1053954470105055308) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796782) (lf 1130534361910591562) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 90166933143588) (lf 14161240211)) (node (lf 34638576050203) (lf 8855256909476329340980) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 1080983764853325914) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 7305649318299359805448) (lf 8120901689) (lf 8120901689))) (node (node (lf 156132597514260) (lf 981901276059746388) (lf 999890383721447462) (lf 156132597514260)) (node (lf 117111747289283) (lf 9150422830154240180278) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701911) (lf 1130484879725854732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 8191327221019652587528) (lf 3326229) (lf 3326229))) (node (node (lf 7046897701) (lf 1080992562758418538) (lf 104460584615998) (lf 7046897701)) (node (lf 110514274869385) (lf 9150566947541339553850) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 1130511269750145062) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424585) (lf 8781532961585907662860) (lf 3424585) (lf 3424585)))) (node (node (node (lf 106507) (lf 102263909990428) (lf 8191246163922941165590) (lf 106507)) (node (lf 1387137825643986964) (lf 8043618180232095678508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107603027) (lf 981901273442500692) (lf 6107603027) (lf 6107603027)) (node (lf 16175169712) (lf 6051162634893771505672) (lf 16175169712) (lf 16175169712))) (node (node (lf 954862087049461892) (lf 100064887291958) (lf 7969876235535350530084) (lf 954862087049461892)) (node (lf 1564735) (lf 9150503893848021368884) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 125352782102624) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007261) (lf 8781397851398063046664) (lf 2007261) (lf 2007261))) (node (node (lf 15235063971) (lf 981902375839809622) (lf 118754235842602) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 954863185017077814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510288977) (lf 1103483073708097556) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 666609716033650700) (lf 3162407) (lf 3162407))) (node (node (lf 26941055131685) (lf 1026915279751708700) (lf 999907975907491910) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 918844281589432392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032805) (lf 138003205521450) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 7305649324896429572116) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 6789149498030877360148) (lf 548869)) (node (lf 1351106279510458380) (lf 98962489376796) (lf 999910174930747466) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 954873078608461896) (lf 120410416439491) (lf 120410416439491)) (node (lf 108807751488355205487820872) (lf 1130504673351368752) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1269899) (lf 119856096296988) (lf 82470352060438) (lf 1269899)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1035944469373648980) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 7010393326728413020168) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 963872583899070522) (lf 972867685371740196) (lf 84023517546408279781031942)) (node (lf 11732696719070832476190) (lf 8412670159695316156468) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12691900403601495457864) (lf 1117021358502264928) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1126034063100707004) (lf 74772159741960) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6778298403) (lf 1035945571099918422) (lf 7453313364872084783152) (lf 6778298403)) (node (lf 98530627489893313900199942) (lf 963870384271835190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024035) (lf 137998642249748) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 6124994649384040972300) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3162463) (lf 7969849205141493235732) (lf 1335431)) (node (lf 4228259887) (lf 109959619084316) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 1053952271081799752) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726117) (lf 138001057972280) (lf 15906726117) (lf 15906726117))) (node (node (lf 253969) (lf 1026915279751708683) (lf 8191102050933888303130) (lf 253969)) (node (lf 135802102669479) (lf 963864886713696300) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1080980467258097748) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7969660047360073564168) (lf 1728691) (lf 1728691))) (node (node (lf 1220745) (lf 109957605818379) (lf 7010591501604692099110) (lf 1220745)) (node (lf 104466222612656) (lf 981883683269722164) (lf 104466222612656) (lf 104466222612656)) (node (lf 1558297154224275530) (lf 9150666053121420951658) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 7969822176946659196936) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 125351037239307) (lf 999895881279586352) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 8634112154473037873206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 1130494776270176282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 8781388846397831544844) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 6789140491931134230550) (lf 2483200005)) (node (lf 7583703057) (lf 125351037239324) (lf 7583703057) (lf 7583703057)) (node (lf 5436465223) (lf 1080973870188331080) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1130525565414785092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 1053941275965161483) (lf 6494001601647080685604) (lf 1543675923)) (node (lf 12416639157) (lf 1080958477025542188) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 1026938371241181270) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7305604282303086018568) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 1026932871938015243) (lf 7453376409769309945894) (lf 85231410240267290920763402)) (node (lf 55530236715075) (lf 1080962875072053300) (lf 55530236715075) (lf 55530236715075)) (node (lf 9224371956933029675162) (lf 1130511267736879112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 891787498379329544) (lf 3326221) (lf 3326221))) (node (node (lf 7046750245) (lf 1080989262411497483) (lf 909828285167910968) (lf 7046750245)) (node (lf 57730333745221) (lf 918836587021303866) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1130504672546062372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7010555458514021908492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3424633) (lf 7453313350578433622038) (lf 319495)) (node (lf 12550856883) (lf 136347898544156) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 9150621000632472748108) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1130525566756962392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 100062001020939) (lf 7969786163542802956324) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 9150422829054728552500) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798002144061571222) (lf 8634112174264247173210) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437688) (lf 747672307753074696) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112411) (lf 1026937272333533268) (lf 855785088431357994) (lf 4228112411)) (node (lf 125908377215173) (lf 9150485880549023481910) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658228184424395685918) (lf 1130500272888872972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 5534689831825006821388) (lf 3293463) (lf 3293463))) (node (node (lf 7046897673) (lf 1117024658043895920) (lf 891820485338775620) (lf 7046897673)) (node (lf 110514207752328) (lf 9150611983537613340730) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454243941) (lf 1130525563401519142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244363) (lf 972854492306014220) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 972858889278406676) (lf 548875)) (node (lf 130304007577765) (lf 98964502642716) (lf 130849266532432) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 9150539933640156676168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42334217707533) (lf 131948911755275) (lf 738675004102967322) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 900814491930394668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 116556689047636) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 630578719991365640) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 102263910301754) (lf 8781623046772594769956) (lf 118209782145171)) (node (lf 12819325103) (lf 8043744285419708792884) (lf 12819325103) (lf 12819325103)) (node (lf 136903762043093) (lf 136347898544224) (lf 136903762043093) (lf 136903762043093)) (node (lf 69826438225983) (lf 6789194527430081380360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894341157) (lf 1117010364661170262) (lf 8781478938181588418608) (lf 55528894341157)) (node (lf 118210990497987) (lf 8634058111277509328950) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789603) (lf 137998775959574) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 6125012663782550487052) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3342687) (lf 7969885233938512265236) (lf 1597579)) (node (lf 7449468971) (lf 963886874261880860) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 8486529204579442917448) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 138001058168888) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 828746999200677914) (lf 1695883)) (node (lf 135802505322663) (lf 981879285223211052) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 8486484176279750525014) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 675614713715015688) (lf 2007253) (lf 2007253))) (node (node (lf 14563844233) (lf 1053952271081603083) (lf 828753596270444582) (lf 14563844233)) (node (lf 5033746499) (lf 1080962874132398132) (lf 5033746499) (lf 5033746499)) (node (lf 12765570287405265141786) (lf 1130480481410842632) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 7453340364479616499720) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952352403462) (lf 128652189450336) (lf 8191210153817619808312) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1080963974583681078) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497435301) (lf 1130507970409906202) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 16174686383) (lf 136347495694364) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 954875279644983372) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 1130525565549002822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1116991672963498036) (lf 8191102056431446442020) (lf 10403094675)) (node (lf 16711622839) (lf 7822239241346715402292) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 1053959969005453398) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 8191047997842755108872) (lf 16577781943) (lf 16577781943))) (node (node (lf 102264984453258) (lf 1080976070084001868) (lf 891803992664358950) (lf 102264984453258)) (node (lf 55531042086981) (lf 7896044233139708969014) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853205) (lf 137997836746760) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8781541966586139164680) (lf 3260687) (lf 3260687))) (node (node (lf 3825524745) (lf 1053968765970890854) (lf 1071957873766563896) (lf 3825524745)) (node (lf 48933703852041) (lf 963872581281824826) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 1130534359360454692) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 7010591487311040937996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3187075) (lf 8781478923887937257494) (lf 1368199)) (node (lf 12550824083) (lf 9150395803058917769260) (lf 12550824083) (lf 12550824083)) (node (lf 53331750363153) (lf 1080976069211586636) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 134705073422430) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925139) (lf 1053942375476805639) (lf 7453313358275015016484) (lf 12147925139)) (node (lf 1126004372998078618) (lf 8412616116499787612212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 1053962168028708954) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 7231871349203642138632) (lf 2056427) (lf 2056427))) (node (node (lf 6375858207) (lf 1080980468130512980) (lf 999900278654697514) (lf 6375858207)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967062742) (lf 1130514566540247052) (lf 14967062742) (lf 14967062742)) (node (lf 3277083) (lf 666609713483513868) (lf 3277083) (lf 3277083))) (node (node (lf 58827831894059) (lf 131950724497520) (lf 972885278631592004) (lf 58827831894059)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 138000520839210) (lf 7584161895) (lf 7584161895)) (node (lf 3391821) (lf 6789077440436839301140) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7010591491709087449108) (lf 77978150488493595035746308)) (node (lf 1062952877965025444) (lf 100064014286876) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 8634040106774604464200) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 138000521297968) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 9329164316) (lf 8191093043734633545754) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 954857685445673004) (lf 31339772698647) (lf 31339772698647)) (node (lf 8043744303020015894674) (lf 1026937271729553492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 5534689829625983565832) (lf 2023651) (lf 2023651))) (node (node (lf 12416376981) (lf 1116994971229945914) (lf 828753594659717158) (lf 12416376981)) (node (lf 12819341489) (lf 9150548929844295155764) (lf 12819341489) (lf 12819341489)) (node (lf 16711885015) (lf 1053967665586847844) (lf 16711885015) (lf 16711885015)) (node (lf 991345) (lf 7969786148149640167432) (lf 991345) (lf 991345))) (node (node (lf 99517413499013) (lf 119856096346202) (lf 7969876242132420296752) (lf 99517413499013)) (node (lf 127008023060679) (lf 1026920777310273590) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 1130512368188047382) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 738667307521572876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 81370840432660) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 116556688949276) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 8634112164368642523208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 1130514569895690302) (lf 15906480301) (lf 15906480301))) (node (node (lf 113261375733894) (lf 837768496066019380) (lf 7969849208440028119066) (lf 113261375733894)) (node (lf 9076626847213796245654) (lf 1080958476085887020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 981902374967394390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 7453160220494521352200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1777849) (lf 109960223506504) (lf 8781478932684030279718) (lf 1777849)) (node (lf 15235326147) (lf 9150611980239078457396) (lf 15235326147) (lf 15235326147)) (node (lf 121510733439179) (lf 1130493675550572552) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 8781505937789120135176) (lf 3227913) (lf 3227913))) (node (node (lf 819750800901554310) (lf 136348502524000) (lf 882806687403638840) (lf 819750800901554310)) (node (lf 57729796874311) (lf 900822186498523194) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 137999044706330) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 747674509326467084) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 8191102048734865047574) (lf 11074117765)) (node (lf 3691421747) (lf 125352782102556) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 981896877409255500) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 1130522267282505802) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 837769590141796359) (lf 828752495148089380) (lf 12013723795)) (node (lf 16711622837) (lf 8412535051706494795828) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1026940568519573594) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147481) (lf 6493992579054663139336) (lf 8121147481) (lf 8121147481))) (node (node (lf 981886983751221386) (lf 963886877550231636) (lf 999890383050244134) (lf 981886983751221386)) (node (lf 112713432342723) (lf 8486340043499488362550) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 137997836943368) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 909801898499457032) (lf 3195157) (lf 3195157))) (node (node (lf 3288637449) (lf 126452293746699) (lf 1071957873766760504) (lf 3288637449)) (node (lf 99135754527523827993837576) (lf 8486484160886587736122) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407143297191) (lf 1103483074916057126) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 8191183108030599725068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 100064618266635) (lf 8781505945485701529622) (lf 9740205138888510980100)) (node (lf 1387139475112869924) (lf 9150404810258172526636) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553901350691461298454544) (lf 8634040113371674230868) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124990128) (lf 5460866824533992112136) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295408773) (lf 1080963975456096310) (lf 7969849213937586257956) (lf 14295408773)) (node (lf 1548469) (lf 7822338320538517733428) (lf 1548469) (lf 1548469)) (node (lf 53332287348809) (lf 1035953265466703968) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056413) (lf 7969741112153366380552) (lf 2056413) (lf 2056413))) (node (node (lf 2886000675) (lf 116556688949259) (lf 108858631045162) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8634031089679745056822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 7231790286609372577804) (lf 3473693) (lf 3473693))) (node (node (lf 90068884532267570048622602) (lf 810742494416699420) (lf 108858631127110) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1053944575842664506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 138001997414442) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539277) (lf 738671705568083988) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7969822183543728963604) (lf 1335429)) (node (lf 8707709976289488437388) (lf 954873077803057180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764565946570) (lf 1103490772705525816) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 918828891447050372) (lf 981879286095626284) (lf 7305658335394219212826) (lf 918828891447050372)) (node (lf 101717107957927) (lf 954857687458938924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522516036) (lf 8855491114249139077204) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 1777815) (lf 918844284206678088) (lf 7453277330577507614758) (lf 1777815)) (node (lf 1564849) (lf 8486484157588052852788) (lf 1564849) (lf 1564849)) (node (lf 16711885001) (lf 9150639029324633423974) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 7231952413996934955016) (lf 3187075) (lf 3187075))) (node (node (lf 810742502000967812) (lf 1117012563684425818) (lf 909823888732012592) (lf 810742502000967812)) (node (lf 127008023109831) (lf 1116992771199860790) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 134700241584150) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 738667310071709708) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 7010456384819777716246) (lf 2483101701)) (node (lf 16040452263) (lf 119853210615836) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 8855491107652069310536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 134702925938750) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 963869285364187188) (lf 972862187813601306) (lf 3288473609)) (node (lf 3825655861) (lf 1026915281496997932) (lf 3825655861) (lf 3825655861)) (node (lf 52232775721031) (lf 1080981565830070358) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 6125012661583527231496) (lf 8523800631) (lf 8523800631))) (node (node (lf 32437673631771) (lf 963882476215304203) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 14161633475) (lf 1035926878798266420) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066907) (lf 1103478674856214536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707295297670) (lf 8456503307) (lf 7969885253729721565240) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 900822188511789114) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 137999715483684) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 972854491231895564) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 82470351749142) (lf 13221798021)) (node (lf 12282405043) (lf 1117021358502264860) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 1117004865827766348) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913600174) (lf 138003608223824) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7748434236364146507923) (lf 954863185889493046) (lf 6789194542823244169252) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 9150404814656219037748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068439) (lf 1117012562409160794) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 738665111048454152) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 156132597514252) (lf 981901276328181844) (lf 1071947978162110502) (lf 156132597514252)) (node (lf 125907840311491) (lf 837769594705231926) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451415) (lf 1130485979237498892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 972852293282758664) (lf 3162391) (lf 3162391))) (node (node (lf 7046733833) (lf 1117021358502264843) (lf 972881980096708670) (lf 7046733833)) (node (lf 119310502125705) (lf 981886981804605498) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071983720075411622) (lf 1130512369261789222) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457353) (lf 891789699013197836) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221195) (lf 109955994845195) (lf 891795196571336726) (lf 221195)) (node (lf 1387139475112755220) (lf 8412553061706957799468) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107619411) (lf 8855419056655101018196) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 6124949611188743929864) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 900822189115768890) (lf 8191237164420267802660) (lf 1237015)) (node (lf 69823216705591) (lf 918833288486420532) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769429) (lf 1053968763756265568) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 792708304429465608) (lf 2007229) (lf 2007229))) (node (node (lf 12013854883) (lf 117656804655190) (lf 122052770775082) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 8043744286519220420662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 1130504671472320532) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7969660049559096819724) (lf 3227943) (lf 3227943))) (node (node (lf 26941055131661) (lf 1035922479140667420) (lf 1071965570348154950) (lf 26941055131661)) (node (lf 120410416455883) (lf 8412634141893413404744) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047258185) (lf 138003608223786) (lf 7047258185) (lf 7047258185)) (node (lf 3342673) (lf 738671708118220820) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p36237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8e37886ef1bf249346fb532182ee170c0d7531f90c61dfa98ec1011b1d1cde4318736a6371bc43778d4d249a352a98cc06501564b7c0835317818602aa98ac8750f5d4c4e37886ef26234934726530f826634f2986cde10b86392a39fc8710e7d4c2e37886ef1b4e36d42e1924d1b654c263888bf4a60f168c95ec689257a20ca982c70919dd4c0e438878a9acb117c6b253018c7a33aa97fc74910de1cf297ec059013d4bee042804d01354be637986ef17e218f45f552f788a2115472552f58fb21cb6055872d0ea51c9639292f38e9a02aa977c0ab07121d3496ec8630fa54b6e7008dfd0dbe37c26b4c32f098e0e326b2c6f1248d357e707924d1c1906a604381a88f3b4934727472b8f3a08f471886f30e5637bc6b2822900fa02ec18a8291055a363c43c8d5f1ace4aec96d4d6780ca1ca26afc44b1bf521e606280cb252a36a2395cd671c621e7418e92cd047a01bc379831505220ab443c8d691abe1cac0fe8d6302f206e496e81e11a5d4b7637a869d0d2a1a3402880790346176c1ee85b08e570194117808125ba35c4061844b0e55092612480aaa5bb059495d8d6090f321e444fcd9303c6368243cc06f25ba02ec0ff822f01021bcc37892ef016e227c44d814310f14bbe065816500ca110c39452dda5764bba6b3ce310f3a08f43798d67062a0a441568d9100ca08bc0408e11017a112c95d8dab25ba4bc60658728a5db1c943b18100a5a30194080479d847a01bc6e1817925a21e72394c72901554b864318762a5bf1d8c431874c8e531ca43a7479d847a370c0bc8057010a01bc71886f3062a02dc15692bb25be07ec97181b925da1e749708e06a5d3030470852e18d3a1a542ed8e17072a079c03c8d408f3b110c037869d0d2a176c1ca807925d201943ce81e103ca38ba3cec22925c2353c395c0ab0cde09263a882490e561e72977cdad1b56078c6dd52ed8d3a1a54973845f0bb54bae6d681e11a654ba66c981e11a614b9e9728db902da362a972c16502d23672971c07f010236a2970c0c3017e353a96fc17900ae1be4350868d25660a240cf52dd9b5605946c852db9b5205946c752b3810a4aca95fc86f0ebd370e11e86f3062a0a8495f804d1b854ad695a8732a5b3131c08352d3847a01bc968c2a1036d1dbe42a876e9b874b446e18dc703c234da968d2d11a82076c70352d183ae07546a152bf8df21bd404292a7842e026a718c6f90dea4a9c718831f042d373e7188dcf1bda070495f47298e521d9408052ad836e0a440804e31a5a24a9c1068e191c624ab46f64e31a5a24a9c1068e1900de08f40bc81b7054238c40f092d31ab14b5e0b28100a5ab08f415b52d3a5a2015c03580850d3a1a5411e8179016e01e40dc83950bb51df6437877ca5a34a9c18f92cca59f21c43b652cd8df21bd410d52a7a54e380c18f8e1903fe35d404281fd1b9e4b2e02b809aa593116c2b847cf90de1f3a38fc44700d205a405587490e9a1c7c39287f90fa611c42ac8386a58f1db4962c8710e9502c6350869500da01bc15b80b0a5871d9442a8780a58321c43ab52bf863e386295ec87510b548ce0449232a56f1cac3c1484b90e6212a0d4c6f30de24ada0d0c1a1003e06a295dc6f30de24ae60438152a56f03540ab52b590de1d22959c05501354ac637886ef08a6113c957ce53249a3972058c6f301620c52953d2a7047a08e46f68e19255b073473a52a7a54e1bcc18a52ab80de08f4954c179036d4a9e95186950d1a0b4437352a580de08f40bc81b8a5474a5c950c711253f1c6455d529d8772399294dc021253300d40cf529795921c5455c4ac595921c4c56252958de61bc4949c08702ad4a4627384e9251f117c2b8528d88be15d2945c6af06c6154c258418182fe060435452898d5614643725287821a0ada942c14302b94a0e43287a190e61e8293fc6b124fd4a063608383099149fe12f8288a4fb02d42b9527b8d9649e635582cf0dd149de91b80368f5721d43d552758d5e098407c8288a4e711f4250527184ae06b414d485f90be1a2240dc775100b21a44024773903621d43b947318e62206c293526f80b6068a936c82310621ed2935c80124d321d440d526782860b8a932c6ab0dc91cbe26483f11022149c397881ea4c71324400880d90ea2032175c6f305d549865588715157d497e3ba87a390d21e8a92ec24f016d496e2a9863306da10da241c47d09060d4400b87c510de1c7292cc6ad0b621c04258525789e6495623d849ea4a700740198376a4a305ec924524f89ba135c06f44eb867213aa926c08908b20ce420a524ba4963d641db8f48a497490c7ad83bb1e8d0bb637982f505d9492637982eca48f13742b6524585f21c1a921c3cd076a3d32920c07107461b341d04001800e000c0008447076a13141c38103247f1f5491ec8550ec948ee1798261050d48e605780b3006d48de0bd817d0d5148d60388459074148ce22d8414a4631b242b7522f8cea19f4916c23b2457118c05b52298d2e1a8c27346eb8d8e1baa413c86f104d1bb635586eca44f1bbc3798bf6a44b01ac03c52238f9e21bc3fc522181de064401b44eb8112116420644e589d61a64272521f9a9a14946a9521d833a065401b483590e620d290dc0dd02a1486635186990bc2176c11f81b6891712242458036a42f156423f8526a42b13dc233838307a9) (ReplayFast.packedGroup 6 0x3041dc871ea767088405b53b1a6ca39329d7c4c717994eb671e93aba60a38da9d3cda3274e390a9d4cd971bee38d49d3c0cb05ba052a9d2c00700ed1d4e3a980aaa6fb0b7437786f326f94e8e6ce85251b314e6e9b1939aa7431c3c18352af8de21bbc957539f8de21bbc71a8e3d249a149471b539da64614946ff539b9be608bc7215389882a4e241998e32a733131c08148f1a5c61bc4379939917be052c06588f0a7334d4416e8d8f1bfe1c3c2638568a72f105c2085395882e11c29c9c5bb037a0a4418253918d3e155c34a838109da1bc43798bdf17a614949c7c4c71b314e365898dc31b794e2e30683fca6c708b49b153898e9a218c3e98329006a018c1d9935b07114e1e6d88041076601da9c2c4bb2707032c0815381882a37e29bfc7370ff94df6306870b17ed4d963779364a6f708b416e8013002a052c1fa81f8a6f3131c98c52f7a5ee394c2268e5ca6ef1d240555375a6ce089c6f95373a6e608cc11a8ddaa6e737b41188e428f3b1e7472c535d8b864d729b8c5c31bc54dbe38782dd060d4db63068bd8a60b1834982485d90e62174344536b82ee0b740fd81f2a6d312ec2b75367845a088c70453658bae198a9b1c2351c054d866f982951be14d7e71b82951c454d761d98388a6b716ec0dc52b188ae4ac29acc8550f794d5e11c8314a58b005c05592c50e414d564168790a6a708ec33153519b7a0b7470147c990c61f223ecc7c10fb11efe3df882d0ee14a0e9419338a5ff4bfc055534f8e9602aa963c2dd01564b1c0a3534d847619d29a5cdef05ba3822969c17925a54d2602d934782f2067a997c0630172024c03b93098e6e1d02975c0cb02014ad616e81f2a5531c64616522788fe15642944d778ab233f26b1c06f05c12dde04081f29683195437a867496274aec4f1cb131b56278c6bb8129024e4baa589c31f02a61a8434a8b13059a0ad2589c9e3022635da572c7ff0f821d1a3a2c791105a1d124f1c153059a054c6d689e3058a2c4c5724b21810a08349654b139b5a1a8434a8135023e34cc15a81e1063e36aa572c0e10dee1a3434a86ef0d3e12cc3748ca101ce297a4f1c0e10d421be434682890dde278c5a087111685278e37886ef16422d0c34686950dd2145c589856f0abe36e2396c72d0ffd23c66ce870f1b451e1e11b81b6860707a43d2815590b21e1a0a9c30311e2054c95d8d7682a71bbc572815505fe279437886f302a62b940aa82ff11e22ddc4f14ccfa66e34aa5bbc6f70d1a1bbc34f8a6105a604dc5a184b301ce328a4f1c6f90d1a1a8437782891b5a0afc5a148f38d2a1a7c477c4ed023e138a181c8f115ca055437886ef0de623bc5d688f3171e23d4180830313c6054c5cd8d770ab600f46dc85710886117c6db8db301820ee456dc0ab256a01da4f1c9e30dde23d437886f302a634ca4f1c6ef11ea23c437c86f70d1a1bc435086f30d3e04cc09a8a1502a60a242598d7715b6039c5bb48f18de21bcc4788087265d23c60aa82fd0df223c4094832691e305540938d3315ca23c44f181cf03b6333a4f1c1291b5923c637789e305fe23c2667cda505c2369a572cccf1ac6362c0898ae49ac71bbc37989130de2054a572c6f30dde1be434686a11ac62b9416982889ac7333c37786f316b2489c15f93091b25333e37786f316b2489c4898155052a4c2437886f302a636b2170c2372551055637786f305c2489c5ac8155199e358c9a38e1a9ac7358c17093478dde1bcc913930985b24c220aac2e10df21a3435082d3051205546b18dae82ab1bcc37789130de20552170c2e10dde2eb438a8b9a85c30b8437c868d0de21a8437993471ac636bc70d8087199e055c06782889ac71bcc18f8315047a4aec6b18daaa68f0c74994d2bb1b5d05560778154999f1bbc15f881d8e2a2cb23d7c87310390b8612e868d0d3a1bd43778ccf1a560b0c9948b4305c21ebc43a879f04ee06140c685b31a2d4ca616986f90d1a1a849944ccf8dde27943788cef04ba1be434686a10d2a1bcc9a382bd057e1ba45a185170512333c2b78d0901de15640aa8db8a65336b49948288a68f1bbc37c868d0d421bcc17087af10ea1e7c16c8e1b1b5a4ca418a8289047a08e45a18dd91c0e070413b486790d2219a9a2c11305694d0e3a880aaa68336bc0d48d949b27364c0d48dac900721cc401533f84b209e299ec25905c14cee3378bf2a673096413b53378e32342299ac0870de21bcc01e8d81265f033c0aa521f84ba0bfc17047578eae21c439a4dc39b5218346da40b1848602c43958dc30392078c6f54dc3848602c4395831d1bb2073471740b1863a1a8434a86f304820c5405882b71b8637640e5811b1a85370e0e481e1023634ea6b1cda7039236b244fd21f1a65092671581c91bcd02c63798241062a0c7405886ef055a4cbc32e8663037219942218463006205e494a92e325ce1bcc18a82ad0486227c6e180651ac607546f88e270446030c1244d639b7e358c6e58223017a0922997c2430d2a1a7c2eb933309da227c9979335154e131c72881e31c414cd61219333265e1a7c34a84ed0d1a1b9c3788711155a157c55253338dea1bbc23193318cfa197a997ce2b03c639c2996c223044a374296cc4630ae121e60328dff1bee21e40b692d8a6571bcc1518314a653033c94a53278dde1974331866508860922992c2d3033d)) (q (ReplayFast.packedGroup 6 0x376c9eec31d03c237629e6c71f256201fc0b4872517a6390c117806301561d34431877f0fa61d2443787f90dde1bc45e3924d27be4f8403f8169045e018c05593cd27b94f8637786f1249a4bf49db53dfa7b639329e6d3cd276d4f7618f8ddaa79b1d444168857045e170c9e653db845e018c3798de31c7205dc2e18315052206ba9dbc31f1c692f4e38f86950dde1bc45e3924d0d3a1794392816900fe1bcc16e822d27b61c3c5f88bd301824eda5e9c70f2562018c05587490e9e21bc42a87f90f7a0c2c38786f30dde1a54378924d0d3a17945f892b127ba170c5e98de2a7bb06b46ef4bd38dde1bcc5fb863b077211dc2ac88f317a54f6e9ed80c11cc94f6e6f6822d0d2a1bbc378924d0d3a1794958806301561d243a6874f10de218c42a87f90fa61ef437786f1249a394c95893d91cca4bf603183b925f94f663798bf1035a0c2a97ec0890de21bbc2af855b070e11c4194841708251c9638f92fd0e4a37cc9ebc31f0e554ee66ed81cb1c114ede6f185c31c99390e7188e428e4b4bf437786f1178e493438f92b102d201fc0318e031ba237cc11993b727721c949eb53b78e3e380c6e88233273a2f1c04486f10dde02d42088415082e0ca49db53d78ec61bcc18a829110f2073c6c7932b1be14ba605f92e8a5fb2f1c04486f10dde4bf405a84150652104420b8221276e4e7297ec71f27724f3c97e53d1a6c60c1a9e7cdfb256201fc0b4806326c602ac3a8882d10ae1d3c42a87bd1c061c3c9e685bb00de06f41488308a79b19ac32553b9818237ea97ec71f25fa380a9b7c03b012d4bf6387871f256201fc0b482fd26e6018c0558751105a215c9ce8dd10b86192c3358dfa9c8f04741594bc78e3e1494958816900fe018c72a80c1178e0884055874f10aa1ef46fc8e471c6e08f411c8d6e978f149472a80c10e3e3974958816900fe018c379936f1bf208bc055874d0e9e218c42a87630f7a2f1c03793b91c6e0c5414892fca773397437982dd0e1e247405b4bc79bc22f1c9118e36a6df149472a80c10e3e3974958816900fe018c3798465070237e411780ab0e9a1d3c43188550ec61ef4723939f062a0a4491192fd1bc1488e0e781cb1c460c6c7074e478a4a39745e3c169045e4dba38fc6f10dde2f1c38f8089249a117420884151c9e105c19483331c8e0ecc72f93b9088e0304377865f0cc619942dd84732446382a38fcbc70e3e4ee611d823f27911c7e5e38e5f0de61c7c6ff93b902ce4b949e68e3ca793384c0e58de6a7731bbc33185bb178e396437993cb1c7a0c549dc93c91ae71114031832f1ae54f2e37786630b761114060807f00c608b4055874b0e9a21c4431876d0f161f4c9bd8e0b2793393c9b28de703a639c2705c0631ae70ee41c4471f978e396472f86f3015e11847278e0b1c7a0c546ff871f25ca4cac9e5471f8de60c541dc8bc71cb20cbc22280c10e3e01fc03186ef27720e242dd865d0cca35cc11193c89ae7111405587490e9621bc43887f90f1635ca9dcc2911cb21114060807f00c61f4c3ea886310aa1d343b280ab0456379c97ec2ad25d64e8a705cbc708c2393c1dc832f015e1114060871f00fe018c37781671bfe08b405587490e961d34437887110c61fe43c587d3071216ec32e86651ae711cc20b83f10832106c0fb8e471ae607ec97e4ddd80c6114c39280630fa60e241d98ddd0396382a5e3cbc7047e08ec11080b5015a149437886ef1ade49342088415082e0ca49dc53b582d201fc03180c108924ed40558e450e920f1443793c58ff211ca9dcd3b9277b378c0e58e10a7734ed49c8cddf039638326b7d3911c1d2f1e37886ef1ade2f1c04493ce978f1bbc6b7865f178e149471b831f27671bd433e5391839637826b7c71f178e149434a86f30d3e118422e8e4b277a13b49d19391098e156c5e74bc78de21bbc5e3808927a12f1e9d9822d277214940b4871f00fe018c37793a31caa032c060844901561d243a5874d10de21c443187f90eda1e2c3e9877f028e2f1c32f86630cca16ec9e98e4b26ca378414c8177035d2f1e72a8449018202bc05984611c960ee46b78bc703e54ece29286f10dde37e49d9808908ba00a420a53b980da1c7c9d9822d278a14940b4807f00c61bbc72a80c1089202ac3a4874d10de218c3fc87d32772197c33186650b764f4c725936527ab37840e98e5aa7a711240608063077211dc2ac838aa77301fc2928e55018205a4031844901561d3443187d30e9621c43c5876d0e9221bc3fc873300da02bc2308e4b077235bc0f98bc7028e4d6e00180769adf018c0b8801502ee0e249ad8de0978f1bdc37a81fb178e026c0508059086d2f1e72a84490dee1bd4379843d1ade02445e3855b08e14ece29293b326451c7e38f93c71c7a0c7c18e8e1327030784715471fa70201fc37886ef2772022422e8411082a105c19493d30442090471c871f273d4f4e37793b901121bc49e8c45d279f105401480b6a7734e042928e37063e0c7470781e11c454e0629286f10dde0b749dc8023005202cc9c053cda6560c549e5c2ad1bce073c71553c9863e384a9e3c2dd1bfd4f1604493c388ba02da9e0c45d277f01b405b53bd8de638dc120932b062a388c15681cf1bc14eee12080b6a7730b749ce82dd2767149437886ef1bf2022422e8411082a105c19493b3276f37ec9dac07f0e3f) (q (ReplayFast.packedGroup 6 0x1bd437786f307724be411793d70cf22fdc3958e371c1218343378bf31a520514055874910de1fe49f0c71508ed2fde03a84630dea4f5c33c929d1c864be4117845b08be110c03f80630d3a1a5437786f30bca35bc30693df015605145f68bf70c7e2fca9efc74d10c61f4c97ec3b900c64bf29ebd29d00ea116c9ef93d7253a01d42318e4325f2117c37a86ef0de618345fb93e117d618fc33a8bf2a7c31a7434a85daa7af01d422d929d27ae4f7e18f8e36a7af110c03f929d00ea118c72192f9045e018c0a280ab0e9a218c3e983b925fb1bc419792fca5f301d4231929d27ae4be43958df2a5f34f5c9ee4bed8de64be45f64233845208cc6ea53dd9bde4f660e58dd0a7af4a7418f8df2a7ab116c6fc535d80760cbc20d80950e82218c3e9935ca7a3117c726529d80ea1bc494e8570a72b01bc11b80b6a53b01d422d929ca5931a7434a86ef27294a7694e80c100ea4dc472a937d1bf54a7603a86f125924a729dec3c508e14d9611f9364a53b01d494e92f18de2110c2b852e98d3a1a54377823b0cc64a3c2f0529da5d208b40b3807500fe018c37880ab0e9a218c3b1929d277a4df47258d6508be4bc46cc53bda53a4ef29e6c6f10ae14ef63788075272215c270bc1cb03a6385a124c16700fe09229dac1d31cc54e4622f84631ca54a7603a86f10ae24ba4116929d26fa4e4416e8e55077202d4037807f02ce018c055874f10aa1ef43a688630fa61d24437873327424e4e9c98e0aa743018c9d25391a53a4ba49be93d4a53b01d437a86ef27224e8494e8e5d08c64e1611f9330a53b4ba4116807f02ce018c055874d10c61f4c3a588710f161db403a86f126f64e1405a823f0aea12ec94e8386a7434e446b792e9045a01fc0b3806301561d3443187d30e9621c43c5876d00ea4dec9ae93bca72301d43789391046e4e1496c8e5ca70b4ba4116807f02ce018c055874d10c61f4c3a588710f161db403a937b26ba4e129c8c38100ea1a7434a86ef272239742319395847617843315391a5d208b403f816700c602ac3a688630fa61d2c438878b0eda01d49bd935d270a08ec732538580c61bc437793710aea12ec1c685bb0cc639929b8c4631cc94d7603186f126b94ba603a92e90de24b22974d2e926e2112c2288e54a6e34ba411a816700ea01fc03186f101561d3443187d30ec637e49b48df71aca117c9788d8ea6d30cbc03186f11bf64d761dc92fda6d20e1a978d3850ae94a3e378928ea5cf08d403f816700c602ac3a688630fa61bc46fc8dd125e237dc6b2845f25ce363a978c5c31ae637ea974c0750e3e380a973c57501960a6425d931897e311147264725844e08c46ea471f8de24b62124c0cb05324c6203ac71f00ea1c949738bd31c7a0c7c18e8e130e5609225e9cbd300fe059c16e8bf11c2607947384bf18dde1bc49268bf11ce6393c22a822f00c602ac3a4886f0e661d3443187d325d201bc3a788550f7a1d2c438878b0ff208dc72f92f11c1616ec0dc81bd02e20a440fc864306154bc611780890de21bbc1948015082607e420b93d10c7a11ca974ce731c9e11540318de70b864e941c452e780ea37fa5f8c6ef0de2493472783b91cbd1c9603a872517a7030472f4bc78b862faa392c71f00ea39cc72c845100fe04f403186f3178e38f46ff822f0e4a379c11e831505220ab497392f127451c9603a831f0e492f1e38f80751ce64df46ff47258396384a03ac71f178e1c945e9807517e203049eb8e3897e31c9438f8bc717a601d4721822f256205a403f806301561d243a6875110de218c41687f90fa6215c5f8872b1c124e7c71c8649a5fa19bc183864897e31c7c9588725178e2f4c03a8bf11c8537769758d9a860f022403186f10dde0ee46ee863b060d37761dc808900c61bc43778ddc97e301fc0b4822f17e238ce18f8e3897e31bbc378924d276e018c055874910de1fe43a688630fa6022437886ef077219ac183c47708e6156420b83870652104a03ac16900fe0b7403a823725d22fc203ac22d0dde1bc49268bf1018239943878e4d00ea38cc3e988630f760c1a03ac0c1017202240378d710dde1bc492680730de616ec0dc803502f201d42098dcb177e10b40ed83e5026e389a719d2b100c61bcc03a838b0ab22f925f8c22d2562018c055874f10aa1ef49d08bf09bbb382c1c583290ab24e542094bf1a56208b403180ab0e9e21543de874d10c61f4c3a4886f0ff21bbc378924d1ca6399497e830697a71c945e3871f17a62fc46ee80bf018238e411c8e109bbb1c7c5e3872517a62fc472180890de21bbc05a841506660ca4110924d256205a403f806301561d3443187d31c6608e49c88ddd0b864c4e9ee8dd49c671c7c7218063273e376c9ae8e3297e3022437886ef016a105419983290822105c1108695249a1a742f292b102d201fc03186f305ba4ed405580c126263994387937117e14ed611086950d3a17940b486ef0de61d3c42a87bd279a1c3c1858bf117ee18ec9da81ad1bc54f363a788550f7a1d3443187d30d2a1a742f292b100c637b47298e4927b20ecc2af838697a72f4c9e693db817e030471c831f1c214f36392871f17a6390c11786ef0de22f1c92692b102d201fc03180ab0e9a218c3bf93cd27224f6c958807f02d2390c117806301561d3443187d30e9221bc3fc93df0b8619ac9e953df9baa) (ReplayFast.packedGroup 6 0x18c055874d10c61f4c3a4886f0e660ee49d28e0aa5d3155c1c086f10d2a1bbc34f84ed1b2a131c658838b0c8632da973c07f00c602ac3a588710eda1d244378733077201d49ad8385046e4f3a94ec23700de0a943c381bd006216ec08884bb0715391e03a86f10de6118c2308e6d1c8e39c671a8df71bea393a736c16702d238f2723c07f00c639b405583251c8e08b494e4e47864a391a736c325077211742318385046e1bbc3a48e4510de16ec3fc865d0cca11dc7368e2b03ce39c2736c45d0772391c736929d9c82079c70d4e6d80ea1bc437993e905ba15745ef4e479be2079c7004e458e9a218c3e9874b10e21db46b98e0b253a38da478c443088e4f344784385863e0e149da8de29beb0b743868bde8acb17047314385870a4bc42b28ddb070a1bc42b8807500fe117c231845b1c6a390c71b85c3065e35cc9b58deb8fa2379643887e48acb0e142b28443088e112c22292e9255d15961c286f10aca15c26bcc089082135b616e890c8acb059c1c2807f00c6117c231845b26e602ac3a688630fa615946ef92fd1bc1159603f816700c602ac3a588710fca1e2c22d845f00ea15941dc93911c9635b41fd860d1bed1596231845b00fe059c03180ab0e9621c43b6874910de1ccc03a935b25ce380a1c2c38511e215946f28dda91e31bc43778449088a1e722b2c8f1070a01d437886f31bd64dcc6bc85651bce37b43878bdf05ba37422b2c6ef0de2493403f816700c602ac3a588710fca01d43798565079e391472382dd17be37d40b3807f00ea1d2c438876d274e047c7364e478e9e2154415874b10e21f940b3807500fe4fc47014e45875601c403f816700c602ac3a7885510561d34431877f0e9621c43b680750652004c00a83a30742052c2dd84bb05ba06bc1248e030526391c6f88e67024a36722b2c74b10e21db43a4886f0e66059c03a807f00c639142b2935b85ba4c169ad814a9beb4e2c9f945658de21d3c42a882b0e9621c43f2816700ea01fc7018dff0e1e15946108577264637f41fb83db083237d26f5c16700ea01fc03186f10dde1bcc964823b0cbe198c33293051bce37ac6e883d1045a0b740558bdf176a1d241cb886f179a1fe42ae8476a6f70b7448680b6a60b074c0e783251c5d23c61c280750de21bbc4788e3d1c6a49342308e371c864c146f9536ba71637ca6f2c1d31c8123c6221838500ea01fc03186f10dde1bcc0b388f126e602ac3a5874f10e221543f2882b1bca49349b58e4926f64fc416e938b17be4fce3878e58a7e337fc387856508ce0fdc991537b870a018c03a88f1088601fc0b3937301561d2c438876d0e9e215441593f10026052c16e81cf064a37c2724c74b10e21e2c3b6816700fe4abc701937b1c914fc60b384431bce4fbc6f6536b8dde1bc4926874f10aa20ac3a588710fca059c22180751c8a39249b593ef8e1e4e862bd8564a6d7110c03a807f26d539263a588710fca110c057807500fe4abc1fb84170832106c7248d7500b202729b5ce59271637fa723c70f0ad139163a4886f0e664e826f2c0751af31bc43798e4f1ca61c3c5ef82dd1bed23c60b3844300fe11742308e4b1bbe08c4055874b10e21db43c587e51ada23c41fb4d6d846202bc03f84170832106c7228d6d00b237dc9b5809e91e34dec6fb438580ea01fc03186f10d3a1a543778381088e0ee46bc92c926e617941c28e3d1bb6390c0b485c3015633ac67387490e9a18f443788630ff21f4c23b855d1bc90e161c08d7925924dcc1dc844700ea01fc09e80630de21a8434a86ef02ce02ac3a5874d0e9e21c443188550eda1f4c4158de509760e140448415005200cc4788e4702210e163a688630fa61d2c43887e50d2a0e0434e85e5088e01d403f83851c164fbc98685c3271637429f7c74d10c61f4c22380750d2a0e0434e85e5070a382c6f693e38b8239d21c2c6f1065e0e1472c8e5d0e1e33aa6f2c381070e0e2c194832f276e4c3472e4d798772111c1c0807500fe018c378869d0d2a1bbc6bc8e3d1bb605a46f28e4326e617942e180ab19d6339c3a4874d0c7a21bc43187f90fa611dc2ae838a9bcb111c03f806308ba38dc6f28d730b8239026f2c7d310c61d34055822b1be535e61dc844700fe018c0b38de526e602ac3a4874d10de218c39987d327c6044c03b8007007a382c6c485c31af14f8e03f816700c602ac3a7885510561d2c438876d00ea04f447853c780c64f8a6f2c167088e01fc03193ef278e02ac1188de7098e12fc6c6811f1bc94f1e9f7845d016a0ee4223838100ea01cc37886ef0de61d243a5874d10de21c443187f90eda1f4c94e8e0b0b761974332847727b6047c1f58bb5184215749e353ef88ba059c1dc844700fe018c9f480ab27db08b49f5c2311ba14fa6031874b0e9a21c4431876d0fa64a741c353dba7b617046f384c71b194f6e73884c71b414a760b3807500fe004c197814b05ba37e203ad29d27b601d29f3c0ab25be040a9f2c6f50dde4cc61209330a7c701dc0038386a70b1bd4377938497e70ca419793b71ca901d6378807517e615c29ebc2ad06294ede37886ef17ef022420a4bf3a53a01d422f846317e638d45fb8e0d0e564be60e58dde97ef4a7403a845f276e2fce94e807508c62fcc71c8bf71c221cac694c1cb1bc52fde94e8e3317e74a7403a84631c86116c221807f00c6)))) (q (q (ReplayFast.packedGroup 6 0x18c37886ef01561d243a5886f10e21fe43f28d911c8637cc3378e49133a11cc9cb8e369b230e149cd807f00c602ac3a588710f161db403a80730dea19e443c82331b22377616e8cb09b231bc4701866f19e61c3c2b88dfe9adf19bc5eb4385846601cc37a86ef266201cc11993850de20e141fec5711cd90e161dc807300fe018c6ee936701561d243a5886f10e21ccc3b6838507fa0b74676c1cb1bb50ff603a807f00c64c121c2c07f00c601cc9b380ab0e9621c43b6874910de1ccc03a934b260908ce03980750de21bd43778233070a1cac33c887907fa059c7368e431be6116c3378ce99c6e183467643fd80ea01cc11983850e561bd433c887927360ee403f80630de202ac3a4874b0e9a21bc43888630ff21db43c587d307fa32c416e8e430cde4f846794cb180ea01fc37886f302962f6c008824503e521e637886ef0de64d2c70c8bd917be18f45ed43fd8dea19e437886ef1be637bc701866f19e633b438786431bfe35cc9ea4385846602d43798463070a39b49eb92e4870b11742318233016a0ee41c0807300ea018c37886950dde1bcc34f8385062a0a4415082ad09da21e41fe822319d232c40f78bcc87fb0ee4039807f00c602ac3a688630fa61d8c7238ce927020ff49c74ce99c26131c6c84879870237fc6fc8d8f065e21e426387690fb20e1a1c2c45d016a01cc03f80630dea1bbc6749367070933a622e80b500e601fc03186f50dde37cc6f78227070b02ac72285bb0cfa1972119c38100e601d4378869d0d2a1bd437783850cf21794119816702d2390c5eb866f1baa384c6f785c308b6339c3068d6e97af1bc43778cf319da190c674423380e60e1411980b500fe018c37980ab1bba1d34431877f17ae0c546e7829126424c4a5ebc073070a08cc6ee807f00c602ac1c086950d3a179437a867900ea381c5eb81cb1bce376c6f6845b05ba4f7c9868bec97af0e0434a869d0bca1bc43798dd5269638642e18bd69c0f01cc03a8e070396376c5f98dec9c0f38245f98e1884674dcc1198dce870b01cc231838502d24f221c2c46300e64f240398ddd070a4cb41158dd4870b377405a838508ba0ee4039807f00c602ac3a688630fa6381c1fe92231bc10ff603f806301561d3443187d30e9621c43f283b900ea0cbc6b983fd070e16ec25d932703da382a703c0b500c63754707832f039e0e1c70384c7265636426eec07327b90e1623180732792117405a807327720ee4039807f00c61bbc39280ab0e92391443785bb0ff21974332857b08ed01ce1c2823700e6110c4788ddd27624ac43de4ddd91e2110c22987bd8de215c472f407380e61ef40b38e328f7b01cc1c2823700fe018c37987bd253a0c5414882ad25ce4ec47188ddd1bf54b9e03f80631bf62f4c6eec22f01561d34431876300c6377294ec7bd00e60e1411b807525ce4ec471c935b1bf61bc4379929ca5cf4f445da8dfb17a638e49788bf38de21bcc16e870f17bd2f4e7328bb588c239323dec31f00e60e1411b807f00c62ed45f9939b015638e45e9807f070a08dc0398bb517e601d437886f30f7a4a7616e8bdf0e1e39925f9c0630dde198c6fd85bb1c722fcc731822d077e4bba5dac07300fe018c97392e9273602ac71c874b10e21f9403992e900ea01fc94e8bb508b64dc47248e54a5d3118c72f52e780e638e403a86f10de637d43decdfb00e70e1411b806f00ea01fc37886f30f7a01cc0b38165063e39b46ca80b70aea13740428089121a38d46b58e37027e4d72039c31f0f7a0e1403992e725d24d6c71e928f1c694d6e03a86f10ae24bc297ec4bb00c637dc26e93831b1d4bc637886ef0de6393c6ff8e73249a0b749b68e58a5d34d949e68e4ea5cf01cc03a86f10dde4b9c9748df31c8638d492693aaa5cf1ef41c2823700de01d437886f326ca38d49bd8df680e71ef403f80630de24b9c039939b01562f4c2b88e3c97a71d2c43887e50de215c45dac07500fe39cc6ff8bd31c923962039c3b907020e1411b93cd1c7a01d403986f10dde1bcc6ff93cb05ba2ed472c52e78f7a0e1411b806f00ea01fc03186f10dde4b9c9cd80ab0e9621c43f292e91be6390c7248e3701124e22974c7bd070a08dc0378075027a1bc437980b7121a26943879350a5cf1ef41c2823700de01d437b86f10dea4b9c05b8085011235ac21e8e371283106c4a052e7870a08dc3de86ef0cc616ec037807500fe018c37886f3016e022448689a51c8a0c040554bb5921a2ed4208841506ae0f9a3dec31f0f793926197938a9c8f0e1c009832f020e3662705c6f10de62f7c5ea855d17992906128809e8f7b1ef452081671cda117c71a4a418f7a391c03a86f10dde29046f98e351c86493422f93ac9483391c9cd807f00c602ac3a7885510561ef403a86f10dea1bbc3798e4927de290416e8bd917be18f433a8bda948337fc22f8df68f7b391c03a86f10dde1bcc3de81671cda37cc721845b1c6e18345ec813f14811ef6723939b00ea01fc03180ab1c161d2c43887e50f7a38f4721845b1c6e0cbc9b547bd870a391c9cd807f00c602ac3a788550f7a1d3443187d30e9621c43b68e0b046e01bc03a929d05ba052c0099392a53b37fc22d874d10c61f4c9b48df89c170ee47238385046e01bc03a807f00c602ac3a688630fa64b9c72192e9253a386c70585bb037205e40ed8dc89c17) (ReplayFast.packedGroup 6 0x18c6c48e75007a0f4403b4ce78dea19d47018dff1c021c3c33383d1188d2f36039830717e623c4180937317992fce0398b1327224a3c22d8df70c1a392a5e6c0c1088602bc03186f10dde1bcc5da81a902ae03142b283ef249a4c8c6ef8d9701020a643944565888601cc5898063179a0204055874d10c61d8c5f9860d1bc215946cc4bf380c6368c2b28dec979b110c0318df91ba2363c041829901564b7c98e4bb580e62c4c37886ef1b6636f49268dc2860f0c0495d83068e4318346c7456585320402208ce030b863742183c0c1088601cc58980631b7a08d49718dc308b623c46dc80ab0e1e1d243a6874f10de218c42a87f90fa620ac18393a0860301cc99480730e420c04208807314822ed4377823b0aca197a5dac6ef04760c0432f92c900e24972520c6f70de21bd404380850112358421e89411b691596037925c8603104465880730de21a54379869f015e110c22e846308c223c45da85651b6e4ba472a81a902ae020c6cd84ed018a131c65b8bcd060229025dac07308c623c42308443016602bc65880630de21bcc6fb8db3010208b40d481570156365c062874d10c61d8c0808ce70532377a2b2c07308c623c4230845d088602bc2088cb10de21a54379869f0aca37e46da8e59010208b40d481571b3213b406284c7196e2f34520c2ff263115962b2807308c623c422180b3015e32c411d80630de21bcc52081a902ae00c406281b90b7635cc03a87d5045a21546ff8d8f0eca4e62520c07308c623c422180af196208ec3778da9045a1ef403a84170832106c2dd8db11ac2197402c8a408acb01cc23188f108ba110c0578cb10de21bcc2b28de11bf236d472c823101022fca2b2c07308c623c4221856503524fb41978083077232c4031807501561d3443187d327b60e1a2b2c07308c623c42218cb11b4e08c403a85c11b751046039932900e61c84658856500e610445da9365257636ca5dac073176a021c6d381d31b752ed66588565259201c4479c23b016d1046377823b1962159432f86650cc616ec5da822d010201cc03186f1088e0ee49e688f1015623cc3a4874d10de218c3fc87d327a611cc6dc8e59082e021c2084cb180e60304390d2bb1b6d1596039846311e2118422e8443016602bc5da822d010208ec03186f10de602ac3a688630ec615946738cb11b6e4ba40d481570e42366a673c07300c61bc43798db30352055c6cb8031018a04041488786996301cc03186f10de623cc6da8e590352055c6cc8721818a4e622b2cbb5010208b4039846311e2110c03180ab0e9621c4390846108ba02bc11d8ce71962378c2b28e5499cf02040398b1300c61bc43798db31bbe392c0ab817707ea03140678017007a360a658c07308c623c422e8443015e1bc437988f31b6a39646f08bf38352055c6cc80c505324de25dac073257636a2485c7cf0e6515960418443047601cc03180ab0e9a218c3e988f31b6e4ba42b281a91ad2366a479c07316260fc43de48f182d605bc6ce81a91b711ef604183b900c61bbc03a80ab0b761d2432e886f0cca4f1203ac06301064bd46b9407380e602fc0608e11063e01d2119cddb1c861bc434e86950dde179471a85c319cd01d603a8073018208cc37886ef0de638e47328dfb05ba2fcc5ec8e5f0c1a395422d87bc8edb4b3c3e8423380e6030405c80bf00ea1bc43798e111c7235c46fd823b05ba021448580b708c61184974807511e6382a039c8f100e608cc3b684431c224e14694479d8de21bbc3ce48f18eda08cc37886ef1cca115422887e59c9a493472a476d80e623c43b68bb50e561f925ebd24d0bc92ed63b688f1046601cc3798241062a32c41118bd7052201fc6f182ad270a366c5da92e9019605949bc4cb1846637ea4cec4bb0ae91db6119899d00fe018c478807326ea02ac3a588710f161db46fd8e39046601d403f86f10de60b74486814b002203240f981fb03fe07f46c28d711b96016c04d4bd7839623c24cec1671c7123c611980731c2108ce478823287fb0b7414c8b50870b1bc43778d5e846701cc1fe82330e560e143f2c1e103960c746ec438580e60ff4119872b070908ce03986f507fa19e4119807500fe018c37886f30fca26749cd8cb102ce02ac3a688630ec62f5c337887917b64bc416e92fd0ae92f5e1fe939b00fe018c03a823300e61bd433c87e51962059c055874b10e21e2c3b6813d17ad26763f280730dea0ff433c823300ea4e6c6588167133932c637886ef1c8638d46f9866f249a33a24cec07f00c602ac3a7885510561d2c438878b0eda01cc37a83fd0cf208cc03a813d133a117c97893ef17af380c9a88cb0933b1bc43798e531bee19bc16e8bda90f31bc4337870f19e51f9603986f507fa19e403a887887fb08cc03986f307fa090418a899d0fca4e14150846103c238823f2c073133a1f949f2499d9c1a11849f243fd846601cc03a86f10de60ff49c2846308c239c21fec23307fa1bc43f2899d02ce05947368e35248e36524cec23307fa33b403986f50cfa01fc031823307fa089c055874b10e21e2c3b68ddd04664f641fe47e588c24be21fec0731c1a11849b283859c2e3752119c07300ea1bc434e86950dea1bbc1c083850cf208cc3958dcf0bca35bc5eb8dd50b864c04673423384661bc41fe8385273601d403986f50cf221e411983b900fe)) (q (ReplayFast.packedGroup 6 0x1d49c6816702ca39b471b8ddb1be6390c6ca8d650c1a179471a82330b8605145f54075849236bc0b588f100ea362a124c16702ca39b46ca80759aca01d2046d2e300e61a8434a830705760e149c683fd082202346a28e371bb6390c6ca860d08ca1bc437786f316b22e3c0a18a14811b1a8434a82bb06021bc437786f305ba02346f08d991cba019c0bb80cb05322d7c5ac870f0c8639640d7845f0aea1e0c25d882d0ece041a046c6a10d2a0aec1808381011a105414c937d1b45023616e86f10dde1bcc46b88db16a22d641f985250e4218341fa80cb1bda39cc9c881770aea12ec12481070eca2154393878f002e07cc01c808d03f6026c6ba441187fa0e143508695060e0aec039869d0dde17942088d451c6e376c71a8e431b2a170c3068ba708cb0a5c0998e1a88231a541c2869d0bca0ff49c686a1060e0aec37982dd082237846cc8e5d261a0a645ab441187fa0e149c686a10d2a0c1c15d82dd08221a5434e85e508ca363414a83251bb1119637786f30532365c6d18721178d10569be8dec88231a5434e85e50dde1bcc5ac8b570c1a37b49f18e5287fb0e149c686a10d2a0c1c15d8df31ba2363c701829907fa0e0494786f11bfe4e743878b9487fb380c34e86951bee1794208870b17550e163508695060e0aec03986f70dea08ec1c289e31b5e36d46998da71b1636dc035829907fa118405b8085082a29021fecda71b160a6434a869f00ea36cc2768db9098e1c345c34385860e0e141fe807107021184947823b0d421a5415d86f70de21bd405b8085087a119471b939f1c7225046b544658de21bbc37982dd11b62434489890127460fc414c8de087fb1a8434a82bb0de21a7c03a84ed07fa119471b8ddb1c6a38f46ca84c70a4a2dfc14b83251c35119634f869500ea13b437982dd08ca4e8c2b28de11c96396414c84c7169d159634f869509da1bcc9d185251bce393c14c8b4f098a04d473344658de21bcc5a88e0b1bce0a646ce43fd8d421a5415d80730de21bcc69d8d311a8a227c1fe438584761a8434a82bb00e61bdc37886f50dde34f46f98df91ba2363c0358299070a118405b808511ea238c20ac43d07e223721c2cd8f0de21a5434f80751bee13b46ff84c70a4a2dfa183c307070a4e3408d80730de21a7434a86ef0de634ec6a28d4d1ab20b743068bd9113e35942f28bc71a950e16183806d00e608ec1c292c9016e359408d8d3300e61bc4379889f1ada35121c2c073070a046c699438588c601cc20a83850236354a20ac073023635321c2c3070236149403986f10de637d46a2430780e6046c69e4301860208b41158dda86034fac6f941a990aa1d6a03ac463259101ce95d807503521bcc11e8315054201cc6d6830103c236aa180c31f00e906a695d846500ea01cc35086950de608e418a831b056e03fc0d48d93039e369a0abc0630156018c3a688630ec64ab203ac07326520c0403980750f7a0c1c32585650dde1bc4926808907de01cc03186950dea1bcc34f8649255e0e146d99323017e06a40ab808100661054209844308b6105c0558e4d0cf21e7427687490cde21e4387886f19a61fe42ac84748c931f9495d86488ea319bc239464980e6018c3788dab1b164b8c6de80bf08aa02ac3a4874d0ea221bc431882d0ff21f4c42b8649276e0ca41998db107660e1c25d84c70aea36e23f2c07300c606a46d592e31b7a02fc22a80ab0e921d343a8886f10c620b439987f90fa6215c32493b706664e1a324c0731b7a11546d580bf0dea116c6db86791b72192443c464b88ba4e122b2c8f108b6159203ac0750c951c863908da28f7b0c0495d846480eb4aec03a456580e61bc42b888f080eb01d41809385060211960398dab00e6072c6d34307a6ce4dd46f7407586024aec039846311e232c42308443016a02bc0318dab1b6a36dc6d9822701061ef403a84170832106c2dd8db11ac2016404f81fb264d0c060398b1300c61bc437786f306020c1c6d793411c86021c0ab933500661194040822f0c1a38dc92684151c6a110c22d8cb11c7238f41dc816d15b511966f9830786020c1c2b292bb08ca02249ca4565860e01cc37886ef0de615943f28089249a10546d9803302ad1f96180864ba57611922b2c3070de215c434a83010d3a0e042f29373060e01cc03186f10dde23c42b283ef01121054019832906664a546d88dbd1b724c2c1d984550e1e0e244eb87d310c61d3465880aa8acb192c95d85648c970c0403988f126e64aec060838125ee01cc6de8da71b6a170c03a446580e64e32183c30100e62c4c37886ef060e192c478846526c62ed45e98dfb0c1a1f925dac0b30aca06a437886f3015e055c01880c50c96110c3c382911962397c6cd8dfb098e020498c456580e636da232c073060e192c47880af06021bc437786f326e611946db81a902ae03149888cb10ac9192e0398b1326e2116c72a860d1bf5119634a83010d3a0e042f2830700e61a7c7328db71bc6397c2e181a90e1e366c27684c719910c1e22180b5016602bc180807300c61bc437786f301820c1c5f988f1179a4d8c5da81a902ae00c406280cf037211941f7924d2646365c04080ab0f0e1d3414892ec88cb16ec9b1807311e203042218b1300c611941ca8ce7010202ac3a4875110de20b4399885719d218343ce8e5b0e1e199c3254ce98182) (q (ReplayFast.packedGroup 6 0x20c643488368fdf21cc3f7472390c61c8a40ac86310291d6643187588fc721bc9bb471d90de1c723e1c86f0fc51ede3e187b68f531f0c3d4479b8f861e6a3c4c7c30f111dee3e1877a904720c44114809906220223fac8310fe91f8641887e08ef320c43bc484790b2213a422c85910891fce42c87f28fbf21643ef483990b220e2393c8750e4d20fe43a8848905f21d441f47c18f8220ba40cc7c110311ffe3e087fe8f9b1f043e6482d905a215a415c82d108d205e42a882a8fd7215440b47c790e21f1a344c8610d111c9e42d8688802f1c9c00b47238e46005a38ec71d002d1fa606587e580ca4b5a3c3c06f0f0d1f4e36392888f7b0bcc93a46eb8d561baa206c0890819027e042809e8b671ab42d9428b8d620a2a146c6b1051906de03781b6881f022420744138112104a30ec6ef0c3906fe03781be837701bc0dd41b980de06e20dec06f03790ba637982e889671abc25945478de2151a310c6ef0c41152637885488a971bc42a545458de215121d1c071074504460368110813b021404e40a1810a02822d8c6ad0b6116e635685b88b6b1ab42da45b78d5a16da25cc6af097112d635784b489631abc25844b78d5e12da30fc6ef0c3d188e37786228c371bbc30d42898d620a22147c6b1051d0a1e35882868dcf1aac37346e98d561ba2177c6f305dd0b9e37982e68f77021c90d4151810e05420a7c087029d1536378854c874b01c41d243a780e20e9a1d0c07107411ee61f781708f3b01cc98d47978d8e49923c8c6b124751e2e19c92348f0701cc6ac477f80e6354a3b5c0731aa11d9e0398d4e8ecb01cc6a6476380e6352a3afc0731a8d1d6e0398d428e9f01cc6a0474d80e634f23a5c0731a751d260398d368e4b01cc698472180e634ba38fc0731a891c360398d568423084438346e58b2e00da346c6290e0d192610485658f4a105642c879687fb0be410b43f58a261b2437243a98f1a218c3b1816700ce0a64975409b810a026a182c1590252402a180c07107510b862b88573091a152a119c1c904650a96382832684931dfc43187ba8467073c78941f383e6414414a912c83e70a64149906682e30c7c023410180e634c46a182971a7502ae3e087ea80f31cf403ac86f0ed5011e95d80470202011c03a80731a6636ec1708da5026607746d64047808e01d403c8233008e105203cc0731a8a0b846e4806f0df21bd42b2821d009a04cc70d81271b0209d411b86a10d2a046c15a81bd0d1a0a1c09a86e91c76365403c80850d3e09449ca83951c6a13a42628b151c82180458b40478156011c12440ab82e20b7402382a500ea1be419380ab003e07ca152c0731a82353437a8d590cf20ff20f9c1f3010a1be437a80ab02f24a9a055c0730156352c11f806f0de21a54379869f036e0a949998d31113e354c27693ae83e701cc6a08d4d0df21bdc37886f50dde1bcc10d8d2f03fe2a0453e843d060105c61fa804780ea4b8c0f9939b02ce011c324856503f601bc3508695023604cc15a878702e24ad43c588710f720b74386830526be3662386c07500de07cc0b380470c921a8434a86f905c21bd42b2821d009a046c09982b50f0e05c411b81bd00f2021404e9395082e110c1ca87208acb08dc2b282528c9301cc6a6937d1ab1011e03a80730df21a3437886a10d2a1bcc69e82e11b7e046c6c78133024e0194065936125d637c414382b51af61d7c023827510de2b2c5698755028603a2170c13305c11596192823700de1a8434a811b056a1e1c0de802d16824e520f9c0730d1a1a8434a86f303e6396c6a68df905ba046c6cc81350266395c3748e2326be0ad436f8b5c83e701d4055806f0d421a540f985650c921c7c026811b02661c3415a84170f0e05c4390c6950d3e04d4274813305ba08b40b392e30de215bc97d81fb256a1e2c3c88871105a1ee43b887e9060a1c849d4832f07ed1c8629293a3052a38aa38fc6f70dea10f4099823700de1be437a82e1043a094c386801f003606e45a080b68e1b1a7434686f505c216cc055806f0dee1a8434a869f023601e415a8135024e1e1c25983e30c9700d41be42e180de1a8434a82e102360ad2324c2dd0c9201cc6ab83251a8607745908d368c9301cc6a786f70de21bd43798d2f087a106c4808bc1113e118c9ca456580ea01cc69e80ab1bee1a3435086950d3e046c6c7813502664d846fe86e909d20ad426292db170911960bc81a2860f0e5c27441f3889a2fc20a2c3b725dd02ae230936480eb1be403a80ab064e01cc0998d32820301cc1248d32815701d403986f500fe07cc6a28e371bb63824033822508ca02ac71c8679028a0c1c20a874d0202386a0a2ce431bb61a7434a81651b2a35942f28e351ade170c0a28bec88cb1c7c055ce091bb6105470d8e3d1cda01cc6a2822500ce01fc71c80ab0e9a040643187630236365406582970201105603981331a891046035805100f10ff603986ef0de634f46a782dd0c1a4cea1c2c45f0bc907ce03a80730df207cc1c28d4c8157030c22480aa87eb08cc039930e87e71d3c055438582660c9a0f9c075049207ca183c445262d0c061f88a7a849304cc119c6f9064d07ce392816700fe01cc69d8d4f1a7a350403380c3088a0b740bb80ab0e9621c43c581f303f607fc0fe8d2f1a6e025e04292ca811b4bfc04b40758d3a1a5437786f3011a) (ReplayFast.packedGroup 6 0x21c0a188b49c8b02b401681b7010e38e417f88b3058639144ec864f12f207b4726c11d2155392e0c58df09c9304741524e458be606b48544e23910e388c4af4e438e2227ba4bcc8f505fe279245ac8df116a392c24684d10a99237e4d282ff11c522d62a788df05fe270427f897890f7390c43d488b916a222a711c7050e0202144d9c251043522d64438e33015a0c5445a49af815a094a45ac1130e021c144d7811d116a02140438e22935f02241698327023e044c144828f0d4a18844d789b304a2257a4d9c01b005a068a4d7c199114626cc38c89ae936707b48b986dd22cd228e38c88a2910f047c443495f8e321c5c4d948b585860b1445a4887805604447208e33015a044c7248887062a00ac0888e4111c636a4722895e9c97021416e8fbf02b2403a4afc0851c96257c81381591fb5392e043895f216d39260158111022636a47198085010e046c08e888b0286392446f8e211d9a02b40168087039e06dc8524e49810e046c08e888b028602b40168e490dba3b0c0db909d03a642d2724c085010e0b0c7104da78d62369a723c8090941391617f89a49c870bfc44b488b8e32222a720c089010e38f6246854a9c7701dc984884e92bf257c27f899691bf237c27f88e89c731c4447e4e378d921ba2719ce33005604447158e359c622462719ce3105b22462718c711123938ae36485170dd1388e8568fcf02b2405a710d01f216205647ea43239c3605e43c386cf033e0c7c191825f268a0a2270dc2371c2d386602c809e9c2f05e40dc4e13819637fa708c40f17ee15444eb4e0fa3720f148e543a788c20e9a706d185063e46a2705ce0b1e36073c8914e0b83c607240f08efa928b16042d34929810e492248fc929123e0d344a24929869e0d244944e098c4618a42064e078076380e20d809496ef14941fb474583fe024c3a28b769c0305940658146913f012444f47578792127403b875701d537fe03293e69bfb017c01b4dfb8b260c2636786a8849308b40bb8299035e09241844df988aa16f41c44df781aa04426fac4cf08be0e9a6e5c4591b9537ce186826705cd37c62bf85a29bdf11ec27884a09bdb171c6f3c82f1065378e41a85a29bc315fc9834ddf81f2377616982889bb71b2c37349d7891a151a4d5c9ab13ad3756243928a9ba3121c2584dcf8c4a1c1a6e5c339074526ae38a89aa86ff18b433e437586ea00841bf4dc980b210b46e1c33306ed36fe3d482769b7b1a942db4dbb8fe610926dcc54f090e12ca6dbc261249114be2af852e9b6b121c25b4db385a60a3a6d8c36d096d13b608686d109d936be36882b49b5b0d9c6d5c48509690cd635185b30b62017c19a83769b5312142594da785ee1c1a6d2c2f70511368e41f87929b3b0db42db4d9b8da2043415a4d998c7a18526cbc58b0c3536562a884050a89364e368810d0a22139a6c8c36724b1363e2c780368ff70d4c3e387fa9b1b163c2c680369b17121c2a2424d849a02da6c4c2f50e0d361607381609b071e6c1044d818fe620826bdc2510cf135d612c82e29ae31b9c18d86769a8b020c0408d6e9a87219c42641f39a8a07cc6a191389adf160430b4d6d88fa14b26b5c085016d35a600e819e9acb15442a54d6186620f6c1d04d5f80b20272185c2dd061535666af81651ab1357e6af903f02da42e26afc16b02ce05bc8204d5982d2059c8394d578e7e1f426a9c0c1017202fc7e44d5180ca131c42b923f020d1cf695f873c9a9f1ac435681a49a9b164430d4d4b80820ecc1c4890b00ed351e026809c9a8b07cc8384d4385320a5c8d54d4181aa053a69ec29525a134ee06d8261029d34de0b5829925a134ce067814e9a6306840d1826305112b2e19884dd15952c563138b148dcb166437245cd8b9a174c3544d2f8b361aa219ec7030ce90cee19e833b0d5134a6040822d258d33b619b837699d30c8c3834ce784be0a1a658c45f06012fce38d89ea97e30c843834bed80760f1420f807717d74c2404a4bd98c5218825e9c58b0b612f362bf85a6978f08bc9794bc185ba059c0a34bb58b2218825d3c50d090a4a2a5c7c32b070d2d7e32880b696af017c1bb4b51866e0dea43cc46310f12d3e120922a962b162c3104b13812603a43ac874095b718943104acb88be0e82540c25905bd29f620f809494f7154c2594a4182064b0c0d74017a47a005a50ac33106ed278e01a8378928348dc0d148f18d561c1a46ec103257e1d5246bc4c7020d227e24e80ea90f3090433041a98352005a241d31f090521d625d85bb060121ce2a9870690e3118419883a28433118405b421584321c0c10a486f86620dea434c62b04350cde19b83350d51218e02b8213086a027a108c2130421120e0b4844925e50ae613b829b0f561e7a158c2b10d360ae20abc06f02ad023603e808c89031204241486181ea488242fc0812569216e06093bc90b3020c7244857889e35a242ac07d265d213e03e936e80e701cc44f4849879e490a03bc06300ed051e03f814683eb02040fa414980fe05220a5c07f02950e260348388812701f404943f981060fe21c3c069070d0e36034838c871701a41c541af80ce06ba083c065020d040e0328102820b019408243f781060fda1fdc08307f5025603e809483f302040fc41f7810207da1fac6ab07e9210e434885e906f21a4421481190d220423eec8690fb9))))) (q (q (q (ReplayFast.packedGroup 6 0x42ce038806f00d60ed41e78ef0921324246f85077a15a02cc038806d0ae641dc2b850b184ae06342bf8df10d864af2856c0b30d9215ca853c7c706a1429647281ad1351424616b81a4a0fb261c0d688e0a0ef12342745071816638dc2b950679bb6419c472871511f5419e05985170ae6419c37386c720e641dc1c19070a0ef147c837507393221c544bf507193aa1c544d4506f926e1c54492506780e201bc03691c120fa0a5c8a6505d85e61c1a452c189031a229282dce33267d4146128819ea083072c0e290dea07f18d40cc8dbd050d409e037806d04be0ada80fc07100de17d41c1914ea01f16242f0500b80e201ac79081cb230925e637f89789fe3007c0db4fef8e721f541dc93c69fdb1b4419d4079817a05a40ac852514fa01e43a14feb86560ebc1c34fdb888a10641fb83510fcf1f243f34fd5a4720e8a7e8c46107451dc611e93d68e8b0ccc2064743819205640a4453f8a7e4a4a0a3c181036d001616e81ff000a051c00180110e8900163b8876f26aa1d0c42f800501253f3e292814a8e8b088c3a24fc982ca032c0834fc780ca05b49a14d3d82d6031c69e4f9386821aa27c6c22b035d3e261b9805b0b6d3e1e42386109043211c4104e75907e1e7a6f9c2f11be538d603781b9005a02da3b9c77302bd370e37982f10e0d36fe2428bb58da21aa24f7c519251527762c085a08cff19fc3408e4493a316242d849c98bd615fc2d089a5884225be3fa883a929f16cc2d8805f1b8524ce2c5861c923b1b4427148fd84ca03cc14648f78ab6149a465c35b06d600da181c089176907ce451887d112e07cc48e830311961c4c47e48cb914621f444b81f3123a0c0c465871313b1232e0d680ad112e07cc01681b7062a021c88d90a905ba44f2181ce6505f223dc4e881ad0606232c78986e6919739944e489d105f202144ee8583134a20cc6f885a1030a063410e88cb0c6e0a1c4a7869b069e0d2c374896f0a3224ca4d2c9d113ba160c36181ad105e171c32189ee8607021431a8901043608744658243030a0afc1819338932f445c896860d226d24760f980ad005a06dc43e8e651146247447b89d1132e27aa48ec7171239265e16181ad226924760f980ad005a06dc44b808713a623e40d6911b21520b7418a913c922b17bc4e941f383e621f473288a3122a27442f985f513d6241449949158c0207cc45186030bde274c482892c83e7225c43e8e6505f2228c43d80af015a022448a86c7062a07cc30088f913ea17e417f89cb162a24044f0865f119e18f415f91b283e702b401681b7015e02244f588f713de07cc16185fd05fe27244d28b1513ba197c30691b2922b02b401681b710fa399445180af01121b9c48e89eb0bfa24544e4491d8e2e228c37380ad005a06dc43e8e65015e02242fc89cb122b2c542c4865f0bb9243e2c0890d8b4624266df883c920b147c3764901810a18d40cc821c91b71474374489790fa399448a871b121d21f644b887d1c69226e306912490fb225c4518f8d10fa226c37348b7852a432a44dc8db10f602bc05686c90d8e39d478992311212244418a891d132e244c33186431f360a548ea487d91463e3444b88db10f602bc056887d0dd21b1c7898911062a247448986630c863f1a43ec897114621f4715890890fb147444b887d11b6228c7c6889b10f624140958085026a22dc7f48f671fde3fac14981ff1fe20c7c7f648b78976243c0578089010a021c07388b705ee0a243538f87012205644808d65121a15b42ac8f929f0f3e247c381cf1cf13f1e83b906f0526416a789c0af015a022434b86c71c45269688c905d052e459a4c9c2f7050d225e72a8bf3114638ac44b497d831616a244bc89713061c544c948e992fa260c2ad899291bf1b1c3734897897623a4451887b015e02b401680871e2615b44d286c7037e0c544cb8f931f360bfc46f8143112d3e6e8d79073052e44ea7c9d0b320820a5c85349a591461b9a4cbc9a5132e157c4e049a58ab215744d24f8d815a3c6e01681b69e27228c25d86e71ceb02bc04480870d3215cc2a648e991d21c5447e4e73869e3f42738c62d0e0d388e31086230c4a1982451c2d917e6388c4514e439c8e1e9a451c8a30e2e39947214e6d8b46399e41c87a49ccb0be40428251116538c612b82789c470b645f98e231c61397e36683069c47388c01681fb00364c9473280ad005a06dc86283251cbe4352732c0ad005a06dc0998e651dce075c19291149ccb0c947334e5f839604cc76a4e23864a07ec042801b005a0c7471182dd1cca4c9472f4e2383f6006c0168e229ccf07140e08efe9ccb08040fe8fc69c8302bc04480871c8215cc2a44e239cca4c947114e65810a021c10081fd1f25397e7cd81ff21c139760c4818b1189396e0c58e598b02168a72bc085010e050c0488e231f2607f47c84e558e32394e38889c09c9f17e42d14e4d83da184a724c3f10a4d353e04480870a9e353a722c4a11c7309e4719c7a91015388e04280871f1a423c0ff90909a9f121c2a5487b90f600ac088811d1c562fce4dd871513e925e66a7821c916718c410d488b97e626ea443c2d91c6d21ee443888b1c4621ec45948b590721682459c2fd015a094c724487b9c4638cc443888b10f61c040448113116a38e417f88b3058639340f689791c8a187a726c0871c9922d601581110112) (ReplayFast.packedGroup 6 0x185442988510f361fd433982068cdb01f4040889d0cda081a44ec08300fa1e643fa866b0845091604180811186189c31a862d0c66252c4a6889d048a36644aa424580fa0204429879b0489230e461807d0102251c31b862f0c52229c4e389c51192091612282069193020c0408793107e36644e648c380fa020446188c91b4618bc31489db115a35140c78d8310a5368e464807d0102253444e8625031e252c1048da31a89232631886371299230e4618e4f0c5618dc464894a9c9f227431488ab119335142c0884d1062231e0c68e4e918701f4040818f04121e4c41f8d450e36250c31489ac9133226496f88c88ce719cc21148bb8a1a12c244cc625118e18b44618d4510a21fd4041807d0c5e22ec212863111320204429879b25c6167c10452e38c62226431688c30c4a231c6a2884d1062396a96fc71311a54b6e28a84e4a5af0bcc1734e4b8bda392a965c23703794b2624e80eca58f00c400e81a4a58705e40dd52b58d4a1782958c58b0c4e16ca704ce090c394abe35382b6a51701449a34f8d82ee3e3292cc05b01f9492e8e491d70c1a45c291dc34f1289479e1dc8906a38330dc61e863b188530de31f863d186d46e636785890bb52bbe8dc924a909346e47ad88491ebd288e5778c0901ce288a8dcd28b247546a63018601186514fe06e853ea33701ac5a751858e0a1c0410e514d890e151a859c6a9066e42162ca8036a0cf0cb420c83f6a0cb0c5481fc2f12491012e02583c30b3e0d4a805c45b141315042b849fd85f640fa16bc2d70dcd27de50489f7031a27f2504c1890316282232ec179037d196e32d80b50cb937b62bf8df10c7e37b2706c2370371220602c809a80c301b444080611c1a402c1de83b92109402e036806b1d760ed475c4eb58aa612da752c47d093d01860308e0d826e38324b0c54102a121de0cf85b68e53125c3544061910201841de83b91c1a01bc8aa832503964682030c8811d4a03840358061076a0ebc2628f3d0e5225fc28188768e530eac059807100da00a400c84e50e5246e41bb48779c1a0b644c6472980e201b427292210aae221c4b084fd0a0226da030ce0d11023a94063806b1eb2111c037806b1dee0184192831d1e2e3ccc11280c3053205ac39482cd10ed38360358e0d20ce3c92706c881077e0ee48e6495d80da04ea4a8c16d098e040a472cdc3029d22064ae900b12ba2204752806d00e2419406391bd018223948e0816d08920c7c036807120ca01bc8958061056246a4118829910ee1ca2472c95d00e201b483291bd00de44ac2ab89511d6a383417e829905622392706c0711c193ad6440807112ba01bc0e5912a9d17038409d495d910201c4192813712ba466c1e7919892bb04dc4ae88809a9336e41bb495d839642ca483c907078a0f2c8fb4907a3c60f448f34903805200642a884a906ed237639f8092910301c40358ea51e424964038806b1102461215dc6d10575220644084fd0a020b644db488180d601c40708025255e22040a88ec6910301ac03880e1255e237474584ef1a921d8c00c809d013618dc4408eb5120625ec0a18d89120d240e31b922112ba050c6c489029d6b01c403584331e8e0f0479c48819106488444048dd80d601c40368eb5018e4534763816511ba4ab2957c4ef00e201b46dc895709ca155c443896192c2140c4b852ad808605640754079809201e2953c5b1253b1a8c25b528f90d61b8292cc06b00e23c840368eb5230a130427b84fb110e26da918c07100d648c479c8f4707863d32918c91f1e860eb47ad502f80e201bc36685e0923f0edc91847c18756247a396c5630f821da223ac72d08e93a9681781371d4945ce40587a904fd40be752902f02564072817d17300d63a941dc902e8acf1da43e08566a2e73a940389172a05f04ac750502d82524022752d25900e23a94947902f079e40b2947c3bd077240d2752c07100d63a947515259825201c492c928f077a0ee48e5528fa37e0f3c8de528b877a0ee41df920aa4eb399c2d4525980e201ac7908f27076a3c927a8c7b90ec924f67a8841d1d1d247e48f893d0696259a923c02900320dec3198376a4871c444de50b380e201bc8a590b3229148ee91d83cf07a247ea91dd1f507a647da752cea7076a3a9291ac7d525ba48f4979800b020548c61d88f3ca45716242d952238d461a5c27445e38e2a27c22efc5e30d2e177a910c5531b51486e1de91c2a3670ecc8db51738256406a4a8c95100e245cc0358f2107a246ca805c07100de402c89551b380e2470a4a8c95122e646ca8dccdb90ae146ce1e883cf00e204dc8fd51af890a36c62a98db0a357101430d495188ce221c8d584ef0a0613f427b8951131a25c42a981291b5146ae8b9806b00e2461609b8f48a2e70ee41db806b1e560edc1dc806b076a04dc7af5167816600a489c515b865e0fda709c1651c2545360128150a277063c2d451398c5e18942075125a18a3c82833c07100d63c841db8f2a910f0b648338886a23318b42d850e1808201dc1a987c70e6943562bf85a0a19711ec94050c587720f148da50b98aa2369a6abcd57012942de3659077859e1b9a838c3b9076e3d8a443d077110e01bc0358f5d22b6074c90850278d960b2c8134887910e0af4376488780e201bc036927b110e0b6483891330dd2470483586c7098a41f26a5c32b1a95)) (q (ReplayFast.packedGroup 6 0x4e663558dc28fef039c21287f10fee20143bd84a31b0a11e409e854695232a5438a8a90a72f039c38c87111f9e4e5c0488cfd266b063c1a79334a72f31946f98581031e2dc43d28839264717f42d14fcf8e22039c55f8a951be616041a78a791f9e1e943d3883910124c8a9c9c4f509fe32e26b8d32f1ae24e4643b840f271f117433a4877806a008443b53838b06190c3084d71a65e0fbc9c1938f0e0a14ec17592490d364c749ae8af90b020d3c9af8091084a1fb441f86110c7235c29c7d383265e1bcc1f782f111e22cdc57e8a6f271b0d3c04884250fe220c40c5923aa7171c644f653898c72176a9c1d32f07de4e0c2c0871114e22bfc048834f084a1fb49c3c83f26774cec30853838e222ce29c0c2430cf14df63488706a6f728dc38a8a309947328c38a8c88a6f3313c38a8c4aa6ef2a7c38a8a96a6eb325c38a8c84a6e71c445864a4b94c21c54525537193ee48ea514ca2d0e2a28a29b7ca570e2a291a9b3ca0f0e2a281a53ec71914f936ee5618bad012236ec3d24c5d98ba1c546354bad95864d9c5d6536d8f5209f29b5c18d24754da65b8871516d64d9c5484b71952a2dc49b3c18f26cb095c13e536398be1c5463853619a3a1c5467d4c5998b21c54632481d903a2d0a9afca710e2a29aa57ccaff0e2a2be29aecb390e2a2ca29adc2f105d3099c18682e8a6ab04f40ae487786820ccc43b53519cce09f29a0c83b107a1ea4404934104f94d2e10b934784364d1602b809ca6831a1c251533b8c7219d299ad23b266725bc2124d299a524cc638a871919514cbe128867ca65b12942be8420a6574c94994cd2b264f1c5468353258e321c4468453238b421b64252532194ce1c54527531d96921c54598531b831a37c24d8c4671361362636685da81330ce422c840e804f02642a88d890d5a009a922c4f51471026617a86f304a2085c10d9067085e08445fb86930066054417640278aa20ffc17a86f3011249141288693042e086c1738099061e02dc01381a49b131bcc6c453178d9a1792989c831128932b62ae8caca61f0ccc9875311909a20c44ee530f8a3a12c265ec50309f632f2936d26d05c54c3698687130e223292986cca70e2e32a2985d30b0e261c54645530b994e1c6c6475309a6124c2c38987111a154c2e9848d0d0e2e343a984c7150e361c646965307857e38c25a3cb47165e4c163898b32968f1c5438d8b46a6031c2429352ff8042069297ec47b10854bd601492f4a5f3123c01b52f7821a4b6a97ac0b317ed4bc636484e2a5df202441d52ed88ba35ea975c341066616c2974c491006d4b9e351869709c54b961b289d0a5c703540a852df90ca1e8440182790d0e1282935d21724d637ba96bc5892591208641088f68a271b2428984e2a5931b1c2ed4c398c7a190c61c52ad8a3e0f8a602c4f90a06301247bc47d11ed2bbe24886a890932bbc424519b88fa35b4935849ea2e7157c65d506788ba19e2820c7150e322fea812cb0d0e2a2c1280bc3830b8918662c186430c3130fe1a69256986f30dc61f4fef86ca16da7edc58110b93f3e1608e309c9f0dc46f6c19b0b6d377e80b90250e1e40826dfc257108621325a2cb450e261c5c5a44da397ca1c445f14d998d5649126cbd25f04fd360e40d815c9aeb45cc2524d618e2a2c325a2cb470e222d126a8c0cf01f9306627e84ff09e23062694cc8d0e22323a5f6ca4f14fb1c4452849ed8e222cca4f4c4ff09e22c5a4efc4fd09fe2bca2f3c5e712110016113800493b7059c69449cd80924b224e4c5e71bd925e637d8978938f03047f749c5865a3f6a4d8c34b139109260b58248933705b46a8430b845a0c2a4ccc6a505dd2626042919a92db0324956496b839e410248fc3bf123d258e0b48fce92ab1abc6df494d817a29f24a5c239016d14be23f852e928f18bc33e492f817a2fb242fc22d10bd2166226885890af01a442b485580762152480c44520cd23263158932915b0b6446d489985ee377a427c0b9109d223e13092d68f33189c6cb477785f62402336c04d2449185616c8e2a8a5718c431780a0848b015c04f415f848a189430a8627138e226431588ad031e01f404088ad04121e643bc815e848b226430a852b048a22b4464877702bf223c03f807d02bd0916122807d0102226430a852b0c5a068433648ab86f212c2336c66d1f2d229e05a840e848b226430a8245082e14ac05048a18a8e1a9c924466d831a0624453452b8cda091431889b1010601f43188635138e351442887f5084615ec295466d848a1c04041807d0102276c455862d138a063c10487930f3249a43fa8425068a0d3c1a5896b125e19b44a384b1090a121c45049478a321c644ef493180fe02046ba48c980fa020420a81890411230e22f84cf1ac122c64d8871513d914ae380807f010601f431a8631138e351442887f5104610942958345069e0d2c4cd896d1262121c258851913621c644f448ab93b618c445548a18106262490b89988c2b226430a871b0cd919ce0c782088cdb0914380808300fa02044d6862b0c4e22844d3818f04121e4c3cc92690fea10941a2834b069e249c4b1866d0a3612c2336c07f010611e4243852d132918561228615010602043368d451b3219ca44ec179036d19ce4588635139919b61228615109a20c438988b10c6a27342c088c68c2b020c03e80810cda) (q (ReplayFast.packedGroup 6 0xd3461586750c72184442688051b761282553c1631452319c47b80e707de38e46f98aa7155e16040c786750c7211743088bf7109a00d401980210f46069c07e827d20063ffc12b857b17412abe1f78cfd19ca49ac30a8cc6954f0fbc5578abb24d618545534e3981ce49341f78cf5252e4d84687818f24d635c466a8345069a312428a83e298cf23dc0b18a29272e292643b938f17ed28a60b1802725da35e247bc163271623dc01386750de60fbc31c845d17ee0cfc1a0887726ba1604308884d10a2208c98e86ab1be628a438a8ad516361afc23e85271086157c12a8b110d921aa2514cb271666485c30a8b1893ff06b486948f782c635e4209906700660544178831f05d5144e9c18b1f11ee2caa0b1c1631946058c9bd89ff0a26058c1f78a290b0229240c78c6701224e241a58d291be639d438a8c07012233e45ba87a504ae38e273ac09118222df412b8cf90f4a38e613b82bd120933e620a88470416184412186390cf5319e3179378949318c49bb4a298c5a4dd24ffd02502c7144c1f78163149618bc380881d13fe28a49c38c5c945318b468b8a0b8e2a33e24ffc63118cd058e1f78a0b13fe28a40b1818f069e48ec6b88833107620fc3fa84211c721c549c18f93275e292271ccf9314a2119c5138c5985b224120b1c5130c5a058c9b747f79c7212920b1ca29141627fc289870107de02443fb834902c61c4438a8b711be64ebc3168b9719ee308c12b86bf0b064e0c1fa884d25fa32e2629cb9718a633da5b8c62d26c1058e2898701141627fc51483ef01221fdc1a480e70c5a30d45b88d1d07ea33f46638def10161dec0b14b718a2618b4548c71919f928a6289862f1452282c4ff85130c5e18b41f780e7152231645b893af0e224d8a5b8c62f0c6237cc5b84c5384ae4ccc9c14b718e2a316c9b48e7527052a46073862f0c5a18c4632818f16e231c46b8834d18060fd46308c531bde2a444054d7181ce4d044a24b718b024c8c41e8a918f5237cc5b849ff8a2618c46b88513141627fc5488711275e2ace318929695232a442898ab3069e282c07386310c5e27fc3168df314f23f3c564879709de0afc0c68d7495232a442894ab3a4c2144a4ffc62d0c620fbc9308a91156627fc9b88a02956718c41f793070e2a4dac419883f27062aca983c0e70c6237cc53c936b107a1ea49834a918c5e18c454852618c5a18c49304a0ba6ce0fbc289862d2756282c9d4938d27614ed600f8786a7630fbc505862f15fe1c449d78afca7532ce438893af166d282e316863127524ec49c68a0f14164dc69c1884d10624dc29d8c62f15f14eae9d58512a75f1b1c9d6c2d90dcd4eae318935ea75318b49ae4e4388f6390a9cdc1ad21a1405e59b85eb1679363e2c18643202d23c62dc85b306e2363a289c8f10a261544379939b1a514e9e12b827691e3144c2a888f10d5a370a9a6d34d0cf94d4e9a9867ca74b099c9d1c6cf056d4e8628b9264a653390c71848f18a26154447893991f2523c6289855111e24c949cc932891e34cbc28988f1272e15441ff808927324e8c38a89b727414e8e4f893a1a4ba251a9cfd32d04fd4e5e07383ef0e221c6467e85811576063c33a86390c2221343d1883104fe1b6c2d148f1a716154437982f111e24c729c8cb330c862caa9c4c42512de169a9c3c34f01221fda7c3c27d0c723e1c3d25333909a1e8c13e4c4b884a25bc4ee45138a264dec2898c4b194536ee27783e298974cbc9c88513265e1bcc1f790251b761c546f982f1190a16049bb818f1896024469488f10a762dd492482570d364ccc3ca884d041618449b2c243266b18e433c53338f4609dc996c2bd0dcd36ee28983ef265e36ec81286f3189e32a454f8c970122063c17888f10a76492434d932d18220d2c9998944a65b147c9324dbb8daa34a2289c5131b76292a990c4ef0f2d36ee99793911b753e4e53e93209b774cbc289936707de35c4514936f0b02063c91d9387106535c6501871513f5228612b82c104ed144e9979391265e144c40e80e707de3174633809111421c546f98cf9031e0d3c21287f117361e8c9b248a181ce2282633cac30e2a2ad2628c47b09412dbe19f8f929143345c6f9834f1b75144e99793910a2514de91585df0cf646e46b145139ae2039c04c932f07de4e5c450932d0e2a2dbc38285370a760bac92482fd04aa1a6c35282670a26024499a8b970d7e0afc13c87a50f3e211c3d59383053633dc0d585e08a271c5462f8c5916d64da42c0818f0d7e1e943cf8727107211ec4a28c51069a144c5fe4b6fa65e35c499688a107de4e5c07386f316de024499a82f111e24d825b7c0990de60fbc9cf8581031e37cc1788dc311e21a2c3478b6f04ae09f43d28847270618449c48c66a73f1bcc9cd8c62a65b22841f7932f1ae24e5c0738099265a1c1429b853b24920954133939d01224cd45d282bf04f21e9c3bc8162a73b31c46328c6116e2063c3d287a7107220244a28def069a314c2898c02a65b22841f7932f1ae24e5c9968091266a4e6468e532da73231c2450c3ef265e35c40738a9111421c1429d924904aa099c9968715156229cc15f82790f4a20e49b5532d957e2aec53c834f057e09e43d287a70fe6202499648a1a65e35c41f7939701ce1bcc6f982f111e229dc4508257027a0afc13c87a70ef205729cdc2f111e1) (ReplayFast.packedGroup 6 0x48aa62dc62d0b71314e23e83f109fa0d24233849f08421fcc40342bb821a0aea60cc01f006a0dda184c6ad0b120c22608cc8f0a063042575cb9f09fa2d9a4efc9df15e62cc427e8b0a93bf30644ef850315d5306657685011609302e5ba850116c9301622d857289ef302c60c8c0509ed313613682e69817314c6268c0a98a731cc64684fb180d313627a85011829302e61584f3198113de63c84f7181d2eae35986b90d6a2eaa5d6cbad164e156458c4bad8aba156c587426f810e0baa136c26d04de00da5cdc0b504a52e5e3568e7096e30ccc2074b43831209da59fc5e10bba2cee23083a0966b18cc9724b2da46e067a584c6f3006e09b48594afb8666104a557c485155d2a56408881e804f009c54a8af98a3a2bde16c86ec952b0d04995490d89f2140c60b43418682009c4868aa9082600cc54a870502a2492434d88ac952b2434013834115522a542094af1974215645c34ab58ab632b254ac33f261d243601384870a9e0d044868099261e103c22e8a49156a147454a4ab58a3236e43768ab3825a0faa557c50f25e114ae11b8676868323dc295890d1af2117441083409453337c38a8cf4868314ac48684130042208c01a81a71af2027c22e834126c24d8c7c992970122063c7d18fa714523e7a486caa9004d179636785950d5115e62af855b19810d0647b852b004e2aa44fd8d7908ba20842098035016a0d0401982f1249a05449ad924904aa1a6c2f287110e3215e46818abb174216042f4818f12192aa6357862f1537154c6e1490d85822432502c55f1971214e35282e690a313ec65c452b91ee3e4c54d80270a561abc2a78ab31b8514ae0138a9b0a9e1abc6e186310a5618b431784870a8e2aa44298581013204f41f7818f26c6024442893830c221c5431c87091a023e8c42681a702f2177a429c54f0d5e2dc46e1485190a621443bd87f514092aa62a7848707de2b246388d1d031e02442c09389068a0d2c2588aa78a36312254dc8f714fa009c388854f0d5e370c317862d0c620fbc2bc85811be61c646308abb174202440c78257058209dc67c87a4952b153c24384b11b720ccc547c05d06f1292e31689d094171b343544a05812210940b0834501c212da43bce6d04fd21362a7848702c7017c02d84b6804f009c0b18ca2904718b443b4163904618bc0b192f5011219d49a693c29047208c0138163249a0fbc6bc8413016a117401a8021067e0d0419992c9141606fc52492ad1042069c502845d104229241f78a950e2a21346488a9b181631340c7834b149521369c1884d10622a3a54acc97189e2a7c5be8c11193a0d2c0c781ad21992a3e6428e4b152d28165838b09140a17ac5754a498c5a19d2505c6ab0de6099c36586a8940b2c345838af716122bac9c1834b262127ee3168d79082611746bd887693631a6c2f04823804e34a2410c6311af51a2613382ee8a2711ec65a4027804e18c40b1862f1af202d42098035004218b40d383330682117492683ef13624b2428986891042282c62e87151be60d3c55a8cff037e063c86691010b8643e2410d2ad10451a2695688208a27058c013862f08260d046bc845d249a26c49648631006a008431681a7066614ac1f789fb0a261c545028df3255a1a240c78a49069e292e880870921fd292662d8bfd0c860d348804a058e2a335c67b8df308fa160c35d93831b7e2e5a289c51310661c549ae935f15f24e441a7923b22ea08047ee49fb8c5e104c1a08d7908ba493496486d50c6202d401a80210c5a069c199833f07de27ec5028df3255a06fc547818f14920d3c87c90ff21f64404866857b0b86340a524d39d01ce28b2502caaf01ce295a4fdd2ad155126c699580270c62058c317862d13f623dc38887151be64d849b1929719be2e7c2c0834f031e11f412b86bf136117960db85e493f7104c01a8021034e0ccc47b85791be627ec6878c7115920d3c0c790ff0af643ea4fdc5810e322aec6708c611742063c23e834f04ae1ae44d8d2bd128915e65488d1c804f009c2bc8a4a90472cd45968afb167626c457848219a2e34246358d211362310a013caa70af2058c1f78a05004e29249b78581104219d431c8611109a21443d1880510462a5438a89fb031e37cc508825715570afc13b4a9594a2291454a921707ea28f254aca51148a289c23e8a0789fa0d3424f4a05954e1aac0b185551b8520865038a0f140a208499d4a8f95762a3c56089b11529144e934883f0a252aa65998b3915fe2cfc4d88af4954f15e47c94aa398921c546154a298af61c2468748f7a7164c722bcc1631452292451488f702c62a9c6f985790e2a282c59680e71546336c5cd818f08fa095c13e87a50f4e20e44048e4b09424c8467f457987de33bc68b8b4308fa039c5d6879f0f4e49a44048527094215e46844aa791ee2a9c3889326954f23dc6674aa387de2aac55a926b0c2a2a8a47bc163145229240b18a2918ce23dc553871501ce49341f78d711be61a240d08aa90b02063c629847d0cea18e422e861117ee2134428803300421e8c402882301fa09f49cf84a10a4e3ff412b86c9097e2e02629cb890cea095c7c34aa999ae11f40c48b9704ae314c13e87970f4e13bc72346898e2a2aa45398ab108fa095c35f85810d12210c423881f260218426b8c71501ce4a5c9b08cdf0b02063c23e8d71068a)))) (q (q (ReplayFast.packedGroup 6 0x131c75148a580c201bc03688a5039e3fa2452c07100de131c0e790088f831f5491e810280531f0401489250e3249944f847c18e2a2492014c9250e3200a2059c143244d00a692189250052233445f88870aba2342014c029214a490c4928887215a02cc28f88a50d161a64492807100d6248c3e0854711ca491c918890723ce247c481c3b323d51f0634b807100d61c0448185510b6248c43e0890723ce247c8f548a5924a26842ae855b12f502ce036806b004a006462c892300c20af480f4029a4861a64492807100de01b49968061214a221c36586c7215a238449189ef0a3200a42ae893713aa06b44d4905480531a2c34c80b3005226444c3907d0ab625ec2a785450a8e374420788e506ce459c3158985131622944e4493780e201bc2ae84c7098227540d6914a9247248c2ae8936a65b490c492932d11f550361b39118a65b263436582bf11c126364f8855d131923ee44385e291cb009447248e191c2157447d5057852a0a4c82b52438d92413e82790a58bc62492827c7191249407e07e813a936f379c2e4497f8a9e1512492d243136e25fc0308c59124926a625f904e92ff490c4db940d18b21854492897f265a1b1c4d490a5203d4cb6921932d136d503615e92431bb626daa05c185042d502617a82e6a80f4a742db54058c5a0d9c4e85403834a068ca00c2fb27ff097c9f1c2c90511272635d89c8938f111c4e3430b82ce0c2a9e5c62527954b962a992e49c9f18dc7274d9d8c6636729e2c63527c548d617993c49ba3153c6e8443b80ca48d221cc43b0e0210e29fec3c5008201da709c07f1c254fee0289276a7f314541f553f7849602da9fac2fb0e0d4fce02e8376a50b04441328288a4bf4a1492f933ea6a74d4c33a53f1a7a2094a21fc085011210fa9f7c0870112152a9f6c10f09d24e5c27353eb821e0ada8fcd21123f20efc7ae5375a64e4dd287bc23f0ced436e34c869b01bd2ed62c683610b61001605d80048f7f425480090f7176a436c88581690f7d4fa6352869705694f9e2ea86a8a21f11f42514b618d9e1782575cb6115d52ed687b8bb5221d4f962098046a7c7163c0c985b2996b15e465a8cdea7c3163c8b153df891e0d0a6b8c6d11ae14f760cf93db82f24a1a9ecc25f1bf54f5e0f68204a7ab43cc7ec820122e11c8602d819e81631d3c0588720a7a70e0c66a486d8f5221b437053bd86c2122425b4aef8d9a2bba8b1c62d0b65439e8b090d704063ee27e5c08927792476378891c9f7f3efc8b18fcb0402439a7dfd3d303fa080c7df53d39f4207fc86d4bb58e1e442a48ed327091a2ed2276c4ed12394f4611d861ca79f162c31693cb8c9e18729e4c1ed05bd4f1e02f85b0a533017c94c8376816302c40ff874c929b01144a64dbb8d4a05ec6dd53c584c20a226b4c0311ad14ef61998036a77306b464353b1818e040a9c6c251043d314e6548d0f1a5631246388c5319e9302e9db8046867f0cfc2064b619816140c5b04d898d5a4e3435693751b11462e793918b039644c29d5c10d250e36bc9d4c23d03714e7e602854aa73b090433147bf81922f043df830aa72f117c1d1520da41a2b229c8c58b0c5a18829c6c25f1769466678a91950766466297acfd10cf5320667c854a8a274bd42898c8096c32d845b284ff16cd4e2636793270d514e1e01e8076a70717cc61e49bd86624dba4b5c9bd1db225ac864537b83124ce29bcc2b701b21aa2906cd2b03da2fea838d1fd20e248329bbc3b707a23c829bac6d115dd4dc62d986a5050d2a1e54484ff150d4dbe1318265006d4c9e134936e951b2a3455c84fd153926f64de9326a6df09ac01b536b847e06e265ac55d19694da647e828d04c600da9b3cc6107e233824dec1d703823baa4d0c9bd134215644c8533b9e5646340e59134a6671b44248826b0d51304699d933318214a1e3689286a6bf043415844ed89da1482575caeb16f54cee6248ca909fa343a999c50109fe30b2993d11d12d63c3a705ce0b03ce078c0e88ee8a647034406986a8a6031acc9805275a4ea44740e98f0ea643096412b8b5298ef119c63b531d835a340293ac1cd03ca3baa63bc34909fa47a260bc30f016d3036606850109ea305a606cc0d09f631da87ad27504ed11d63378474a1df435c87a860d21dd4c4619883a4a61f1b3c2ee53078e262bd2980c6bd0d7e2e1297ec34d0bfe25f297ac47d08fe31e25a1c68716854bc627c8c74a007400c13b52ed8d9a1aa4842c59321094b963178363086d4b2627a8cc2a55b179401b526b86ba12da930c035034548ee2868da8a2eb0fbc2935101872e0f8a87fc48f1bf543ee3e68350a1f32e84866c713173942ce71984a2a04b063c7ff50039cce25126c0cd8108411cc639888328fc31f8441d4fff831a29c27fec6c720ed32ce2ad855d19653f762c086129f9f06b42e34fa788ba2dbc5fb421980e208624eec4a325de27727d1c5eb1be13e1e0c793a69ceb143c3cb4e71a5de16a2723cce10e2228a2722c69b275938e612b847d1c8936fe11f81469b7716c402f819e9b13123c90e4d7b88c615b254aca95242d35e622d8d789ae3123c3544aab84ae06245554d21919616c268bc36b0b6933fe0bc85e099f3116c2074cef8692495a66dc58918cd06a60d480e8999f1c646704cad872e0faa651c5890b6931ae1668d9a98cf0e5c6c44c5d8c5a) (q (ReplayFast.packedGroup 6 0x2b40168087036e1784352903f11450b2e4968f450bda3c4c056801b005a06e477881c7035a3b7447582cb03493d162f689ca9d8f27d44e58763015e0224017801b010e26ec76382e10ae215446a7895306fa25cc1a78f389d8f021c76380891e963d142ae899f131e12342a64f138dce02bc056802d1e261b2c33181bf13873d3c2df8ef0925b274c49686ed015a006c01681b91de2071c8488edc925b270c2ff851f125923c631988f0a53b18cc2d84e6f81e2042c288813a9cc3154c1b6929d1b3938fe0448b149bdb18d41b98dec9927027410e4c738b1e064c6ce4a258802186a4efc087016d25e6732887c92af1c6456a48bf818e05b40814883823e0ad237ec2c3162d04764ab8883023a22fc37e811b1aaa00f4277810d13be0eac35883eb1cc213740608e6f00ee15dc39c87eb0a120b141618ad48dfb13bc15e86fd12f2289460749df8d561abc3588c9313bd25e634986ff005a006c042892912f221f237ec68b0d22139c274845f0dfa1a4c6cd8311016e4fbc948411d92ae0474716488389de220a08ec3250239259e1c984e8917f31cc45f84ff12cd31ce35586af18e5367e2a0856c823b04cc996811d12ae35546cf8e15007a02fc03b8733257e2cf418e8e3ea65b255c71681331aaa0f3c730502f818e041208ec11d12ae38b26abc18d192932e62168d5e994b2ca40c58a6a956306340c48ab092df109c4b785a899371c545d84c79973e1c445d04c7398f21c646394c93857e2baa63ac6ad0d5e1ac4642818d1609242e48588d68b434af42d04c0f8d564c22604c0bd11ae106c6ab4b3d82d64ec24b8c0c127f9259e35586b112e1220e4b3888292e32c5c35586af12e231e252dca4f01ce3232512c6fb0cea4d344b3868b0d2248bc05b846109c5279e029886e92d3118433a49678d161a44036807109d1255e4b389570d561ac44b48b1712e3039c51d49698d5a13fc2fe8cb892af1aac357895718f1259e277896912ce17b42fe85ff0bf2289435586b113ce25c459e80e714b525c637d86750d1e40bc32a897093cf1ab4347868b0d561a444f385ef072e13a427185db0bc20434231823f1e3525c6347868b0d220e5c27485db0bc204344b84a258d561ac457980e7144928e632b867692e3195c78d496989de259c35686ab12d2140427e8cfa92d313bc4b386ad0d561ac44b48b3701ce29524b4c4ef12ce13fc2f989690d5a1aac3578971072e4cb24b8c6ad184525a63568c230d221a2c27784e902360faa4b3c6ad0d1e1a2c35586af0d2225c44b48c9512ce17cc3028601192228e46048c9292e31a3c34586ab0d5e1a442f685fd0bfe17e464d897112e6303c65283971813176c27184630cae02da51cc6ad0d5e30241cb8c9092af1ab435785fd18e922fe35786b114722c440738c7291071abc35889571106039c45f42e384b207b417154518c56164430e4fcf8d863f3aa27d203259619da975d2eb081d513689a906d053246c2a25c18d057e095c4875449899e1e2aa23c23d028d278e00f89e2a88b0aa40db544380aa027aa20c263050d50fe31a85b2a32f0f148cb543d8aa60db42585375a6ea00daa1dc16502d2422aa1cc4850da2043427454378d5e1bc42a78706a86b1c04382821a8fcf0cb41fc87e706a529fe026809e94d329fc0c68a68a867302c19980469b2712146c9473188fa16041a785a107e21cc2a18c05d0961498e92a847b24c550be17f825d05bd392623f8e48a85b118ca1053cb8b224f2aa15c6330b7122ee24288ba9a9b193c6a6542782f20ab4891c23d036d0706891942b284e46340e09134a85750ac0ec81c7223950ae86f81cd2191448e89181e303ba07448635123a84e070c0ea9122a84f43ac86881c921e547ce2a984b8a2a70d2c2d05147a3e6451c2de9152a3e717042df91f28bdf509c2f754298312062c59b54278be617f43008d109a33014459645efa84e34642f78d12a84f17b42fc8d22a84b17fc68c4f1b9e3602daa11c03f00ed5086120865ea83f00bc1bc541d8076024aa0dc7110e2e2992a0cc0cb02053d167a585251e89505e22d8744a82b148c0a8541385aa1bb2a08c32f089a0e22a07c03b00ed502e06c8110a7b700749ed50b980be00dc1b090b8a7b700cc1bc5045a08e0a4c82247cd8f9a1d1a9ecc051034a067c31a85b0a65b33dc64884ff1a25491e22c83390601490e0d0846504be0b1c17b805b051124ce3138932a463115c32643fd8c620ff2913c4051ac9480e11f81bca2cf039c718464b80be192c0d3514da0124c9c943514b888a11ca85cc05f034d42b62879264a14b06cc0cf507da6de00dc0778288a0e70bcc14650558596376a80fc7030b6540262c9839d0bc125ee164825f27b625ea7f5c0f90a3612d2751c45b081927c635893d893df154c22049c98e0a12ca4d4c2f71319268624884e8931b0b1c673498b8b0220e4a0585a2930f1bc485c498580be3f2a4bdc2c9275525d6227844908ae480a49bc5c30b7e470a47dc16d09824ec2472c4531fd5235e226832f070d1d5e01e875691a30c6438348cd82da235a452c54f22991f6e40187da9127178c99f45e79c62178e7198dee805306342f34019924a1c64839892511f600a42f18925004a00644c6851d01f9178e49285e300522494443851f0a3a1574491897511a21574038806d00d6224c07388a51d2e) (ReplayFast.packedGroup 6 0x14c91249138a2e15ba488c699275910a62148533282d241e2428a0a8047008c38c8e53004523d60448ada91db23b427a84ff130523b64ad84f912c923ae71f80af015a198a474c47b09ea1282454c633115122ce0448085010e02447de8f9107e2050c48948a98aa60db421f48a386ce22ea445c01b005a06923e0c19f18b91db6388893a8d1318bc33a402380462fca17fc089010e39042a687010d461882011c023015e00bc015801b005a0bfc7ea83f506010bfe057802f00460bfc1d085658d8e4e82182c22d1acd0bfe28f879685d70bc449442b99cca222a0f8c69b0d4a176a0f7c091084d051604288b280f70efc483402380f6008a047c0850436021400d802d0c6a069410a407ba16e01ec45188df03e501ee05690b7010e3a0472290648047008c0f381df03a601ec48c8db7119e021c9ad8e8111f20bf44fa82570d7e0ae203dc08f13c2008c0f381df03ca074c056801b005a01ec0dc81b7028a46e40f788af03da4f5c3ca87a32672233c4d482c7064645820f7c0af015a399432f4145815a00b40db808f13c2008c0f381df03ca272c2fc89eb1cca3b1c45788cf02834dec2b293d6811f38fc4e585ed0bf2274c9e589ea80f72244011808f0282051403d8085010e42647d48159025240120a2c089010a021c7da83052141050604280871f66427c0ac902c80f7008c0478085010e0efc03d8fab1f1e0b7418d8fae80f70cbc22681f103da07bc031807b017200ec0a08e3b010e106c8514141827e0504962408f80c60224042807b010e44b47d6909d2256445c05c803b027e0504226832f03de07c496240238046023c175808f028a38fc31680af26a50bae85b87c0811f051401191b90b122d8471f80af015a023c1bf865e811f023c62e801b1cca0b34191408f9c7e02bc056865e804705140478e3f015e02b40118f1b0bbe22a432f868912f1023e17f8145011e02b400d802d010e094c3168ed503e60c5c6db9249033e1a942d9408f828a0bfc3b6808703e60bac176831b011e1a6c37389d28edb1db400d92251cca31643e0c91513d51db671f80ad003648941298ed511d607ca17fc14505fe23a43e081f30eda38fc00d922511d700b46db801b033e02b40df80af18b24e7447c89e1119e22bc4fa89d30312190c4ff476d810a18d43b647c191d20bfc056808720ca023c34d87c091d30bfc056802d036e22a60568087115241921d8c92d076239f40fe8e82876307fc1008ed685ff0ec40a2408f815a051471f80af0cc600b40df89c305fe170404743b1810a3a0443e863505970be410d4145828a0b2c1d8476d85ea086a1d8c3b1139617b44e980af015a008c0438f1b0bf227ac3b688a98d364ad2344c08705de26644d843b18036316491242cb828a0b2c365801b244a147c93c42cb828a272c00d802d010e17b42fc89d313d61b3c9e589e105960bf49ad8e65059a24640d188af1352062c0f688cf21ae2a040f187b3082a4f5a165c9e1010e1a2448c801b010a00b473281a3115e26a472e88cf04b20b2c12181ed27ae423c7cb87950f4609f40ac88908597399445782cd010e1a2448c80af005e302c0448947054a254c448811b1cae0ad417083b0828b051485b8bf2828b051416582ff011e17043e0d3ad13a5023e05680af010e023c33086630f821a943b6d0651da9023e056802d037e0224779844d010a39fc0438ebf1dce01a440b8efd0b7a274c4e7861f0c4618ac31486a524ca22a44a490650eda024404789db1dd9215e05e841b08e51db60438ebf0192032c74d81191d590bfe34b869b015a00b40df808720ca0bbc3b687c105fe23d23e0c0af015a022471142ff939e279448985c105fe3bb23b6c87b015a00b40df80af0c12198c3b687c1102e170447689d905fe244240bcee70c1a3bf23e0cf030c1a3cda3b6c0ad005a06fc0448f2f1d6e3bcc8a3829911d905160568087028a1db434d86cf20c91db60a280ad010e1db4352906520ee2fca3b6c145015a00b42f094450bc2051447586e717e515a605785728a6327d42ad89ba87631a9c2a6899e871b12b41bd41458b760b2c044808500f6021c5f986c711be3a1c49083b11ab20e3473c8eaf1d7a3adc1168453065e3ae403480bd02890ec636388df1d0e02bc0178c0b0d8e021c04483b1015e0b842b985310a2e13a21d8c0af0ae10e3636388df1d0e24842dd8085010e15a47498ecf1e160b741c687d1259e38040ac81291d510e360448f55065e1134017801b071a0e2426283ab076247e47a0851d06f515a62dd8089005e006c22984c70ad21db41c6838b06560eac79d837b1a9e2abc474476d810e022476480cb0faa48f44a845698b76021404388570fa24b3c2b487c11cf60b7406589628ad3215c3ea8817247a131c229816b010e3b0406585251f921db417f85688f8316ec42b92dd08a605ac034807b010e08b43e092f3017a3b2a490c5bb0112021c7978ec512423ac43e08f349d0f0494932492181123cbc0428e87015e00bc605801b010e0b842b885730aa2353c1fa837d1e62247c20d89208f83059406584c70f82215a76ace8112f13b1e00d89a91cca1192740c0871d010bae04382f505d53a0617882ea9b6f021c1798db68edb021c7608eaf1e16215c3b68962925b3a0476a82031dfd23ae056808705424192165c2cb1d8e1b1c37382d10d8e))) (q (ReplayFast.packedGroup 6 0x436c0f885db0d46037a008c107000e3d9c0088f6d05320a5c7ba831d1ee500460068e77020e0a4401887870021041e083845f1f02001c7b3844302da3df479880c5015211647bd80831acd041e0068e77024a3db4083801180223dc2083c031020e08dc1854125801a0492083c0071ece019405480c500663d1411b82391eda3dd47b7816b0102041c00a92f2861739f47c285d703710bbe0188ee6820f4b8498f810710ea3e32112d31903f30a440dd4007800e03547b882371eda046c092ce7703a63e0a06ac00d1cee00460f28f82800f001c7ba82251eda3ac4008400781aa3da40628007024a1dbc0fc846308ba3e047bd896305ba3dba0fcc2251eda00ac7c181d31cf639da0d7cbf7081e15442a34125800e005406a8f6902ce08947b6806700fe036406b80a91aba356c1f98f0b1f023df422384451ef23dec26e85cd248d001e00380159e623df2003cf8503f2042c06a8f6900fe02a40b382251eda019c1859343105a4adc0038f81002a16fc7c140158e1e08947b680a9246218247b78f8d05220bba003c2251eda019c06a8f6900fe02a40b3830b25e64b749a192b7006632c47bc85c3000e3dcc14981af0386073c00a8f6b1cee0e241d58410800f08947b685c300ce03547b4807f0152059c979873725ba048409280071ced0c2e06b80d508ae11542288f811ef23dec927924683f33e141128f6d00ce03542dd81f90d2e1b3c1778e7d0c1216ec7c28f6902ce01fc0549343105a19343878f811e8a116c31142ef81aa3da40b382251eda019c06b80a91ede05dc16e830b0ba20a4c42f8f7303f6048473b81c51ed60b4c6b441f99f0a03547b4816705fa08947b6806700fe036406b80a9018a00cc00e80311aba356c35485910b123dbc177817705ba174442f81f903f618347bd8e7d07e61dbc0a581a30a463dac919818b1f021c3c5f445d180fe02a4062878f26061dbc9a7814b08aa11442918f79249a3dea185c16705fa019c03f82dd1f1a0bbc5ac8781263e4d64979864506150896084822485b717442ec86a8845b00c40dc4225806206da054c0a91f0a08bc7b740a9844a088406280311e961184231845d1efa3de47c08f7b015206fc1488ecb045a3d9c26388cd247e235a116c031044a088405481bf055a3cd47ba40a99e9611847bc845d1ef60cbc2318f811efa089405480c500660074012802b1aba356c2dd8f83076e0e243e892cf045a0b6c13689631e8203747b4422d9e9616ec22e8f7b08c63e042308f79044a08840628f6f045a3dd418a877105223d3e4cd8f669e9708847a2c025005602da7a0c5cf27cd08967b682251ee208c43eb4f3783a63c4a741c29705323a0a79ac22d1edd10ee21d83869e630304789400780ee001c1c44f2f875a2e3a78dc7010cf93c4e0068e769e1711247be4f038ed21f641c54efb898e0e2a773c291036d3b3e2308300826f131409b8f7e9d5f05ac72e4a41888a0cb41fc4607865e0e22006c00d0c0e3de2006c133023629040068f83004601ac7b981dd03c63dac7b880511c36358c20885d9056a0e449934a419eda29047578f7094833db47c1832503a23dca008c31f1ee100367c181331ee60c7c0f18f70801705ac032829900164bcc98c931f002206ba005c00b001a2902764ceb11ed93a0e72b8f729cf701ac05b45798e2215e272ec081045a4bca6fec3371bf920ae0eb8f708c0f3e0c3038f7c8faf0c7c7ba46079d921f5c7bb832b0c0e01447b581dd1cb91f5e011806b00a6181c1978f7b0fae3b3c22e882b0b823db46fcc23f016d20ae765844710551f5e0298ecb088e3e142de87d710573a0c1c547d79cf63dc40998f730c0e004c3ea923d03a2077408d8f6d1ed63d9c6b184c50dbf0a4408246079d963b9c7c28e7b0b7a37e43338f710fae04cc4158f730dbe07440ee86071eda3dac2ce8d6302f2500a773cecb088e3b3c1c38e83898a3a0a767c02300d63b9c4798ecf1ee123ce03588f29dcf1f543f58ecb08c63e0425f857702663dcc36f85089dcb030c33884769d9f02dc11f81cd1ed93b2e1dc83b51cee3b2609a8f7e9d8f3fc49124ec5a76a4892760c3dd12293ac60e58e771d5f072472e4ea9888e3df2749c0c31ef93a1e2a0924c9d07046c7b34e7d88963df273dc1e503c639dc72ec1331ee5049609081251cee0ef47bf4e5786363dd2729ce531e7e0ee48f44e53875a0ecc7ac4e459a52134e47b80e71f25133626984cd0d5138ee26b84db0301388e5648abb09fe2a7a6d7d3271b5d382e36884e69c033804819841d1ef9380620f84191ef51f9e20c87e69aaf1ab4358817903490c16040830498eb017c1be40fd80aa03f2601c05d01f92b9620c914a955f1c3c6014a81810a222c10e49ff81820f3c23b937f00ed279635586af0d6227fc4f284f109f22c2a4f2c9ff0d561ac44f28c7493ff1ab435589ff18ea13d40c68cfa93ff1ab435586af09e213e46ab49e589ea2cc24edcae508e527666ff843b13a7004c1c341c7838e43cc89a81c51e55071e4e981d3038e3b624e9d0c903be3baa4e7c9cf21a2079c76949cf83b6077477d49c3857a415c7cd49b19c1649d499d49998a6a4ae24c1cdbb034125960e381d31dc9256e06d814e924318949e886530ced194657b86250cea1944490494985a20ac249dc3b9075a3d0a496c01b016d248628b8572922b) (q (ReplayFast.packedGroup 6 0x343a308c4230a3a34aa211c6d52656153c2a984230e324d9a211ca2708461c6428d8c2c8be306342fe88768847154c21184258e323182211c4a9095613bc38c8701084611a468685f119fa16042fd834b22a620cc41d883f0fea18442128639012219e41288aba8be3108c2348d0d138224945258d030d6a17c42c18617157628b459988210c720b143088d430dc1185e35a89c1124a1c14380861716664ffc2e18ba1030a0b0c669928e8c2f1ad416281890dc2219443587a119a64dec5d08df317c9108e36a9309134a33f45258d030fde1ad42f885831576024421187f10fda219c41f86e10c2e0af40f68be5246a0b1459947ef934a33f44e08925145a2ccc1288a4b1a061ad42f887ef10ca0b1437047ef8e0a1c043f784230116086a516c1990b85289e5308f930aa628b42a78a4507e2294425484ef0a32143c5138a3d08ce11fc2ac92170c9a1c6c40f834b14ca204452b8a4b250229724d2c5fb069616044d291528b871c0438285c31b7a0a32605c6b126de302c35443078a2a0c1a4e7ccb51a1d071e0e381d1139d359e0e389cf039e070c7714d5d8c5246aa6adc599054d345e7879189078a460a66cc031003a068a466c719119a1b82669c84502aa06b47e7936503d125964b2915f222607147b2496592ca3bf40ef90d299631bbc6e746e98a3e1b2c3744b5f8c624cba329c65316bd1e166f18784995f0dbc75a4be985ee36ca5acc5891a2d1a263278688955f0bdc4d4805b27fd26762c9839d0bb5258e02d80510275257601b80ef2805243e2d9870319cd23ce12f82c9250d23363598ce090eb06344874859872e403a415c25f0b12362462e47d785ee097c4d482c727fe0c9c159805b064507f6044806f047e4f0a06fc08901bd07e60fc8fcd1f4a07f47e1478f8e060c9a3c0c55919a51dc6657855d19b11dbe66e8cb319e51d4e34c86a70569172e1c185ca8e1f094419346df9eba3d843878f328ce7394c1e28f488cc30bc40a7464d87e23604724403f80de00fa322c259031e0b8c0f6867302b209f22eac485287917462888da88b9b039c82d84a48b870d841b984af26d116ae37885510adb1ac49fa453586c647ca22bc367096a1a8c88c43f38c6a16da1c4c75901d50c2e46589d085df07b4a1742af8bfa33f2155c62b0c410a9e2028bd88543065c07d828c845b1a9434b82b2844b11240b787e2843310b457d4203819e05420fcc1f922ca080487541f9840607fc86e4157846e358c0bc8e1b04a6490c525805f026f067c083c2f727fd035632d866108ba1882055c26120e500fe0bc8dfc802b14d40a8400381aa3dc40018f82801b358c10e4003800616ec01f400784760862001c00d1cee000c03781d31ed9000e011800d1cee001c6ae8d5b0006074c0ef81e7007e3db47b58f73272a358c0bc82a725a6110c14f80151bfa3ddc1e580ab1a963de2055cf771eea3e1422f8459072a3e0421c8e01155d02a60c081b88007008c11d80b7000600fe0068e7703a6077c7b68e1b1ed5000e0118f7d001a39dc22e8f7b08c23de46b987d90e76118c7c083d11e623cdc7b685d500ee003473b80071aba356c0018041007e3ddc7b58d6302f237f414882ab1e9d009622e88f28023162c2db400b80d62572003c0111ef23aa40038f8501563db40838f81004a00ac006922d1cee072c7b8400782ae3dc409b80071ece02ac7b68015015200447bc85c300161f5a0abc0ab1d9104de0088f79000e3d9c0558f6d001a39dc0e781371ee5037e22d80b68157041c7c080071ece01940548157016a08f411b823f1ede3dd47b88f85010205ac74987530156037c4ce800d1cee07e42dd80071ece01940ab82371ee23a4c0548f6f010208f47ba816b25e64b740088f7907160efc7c140df81be3da40088f790a46150442c8f7a83f3055c7b78081015208dc7b88e93000e3d9c032823d1eea05ac3a980ab047e3e1405a81071f02037c7b480111ef207e425d81250ada3dec291885883f3055c11b8f711d26001c7b3823d1eea05ac7b7808101520314018822482af055c7be80111ef2001c7b380c50062003473b83b9045a16ec1c587d5247a1b7c0db41579e26001c7b384bb020e3e0400a80df1ed2037406d80a9018a00cc00e8025005600c46ae8d5b03f2055c0b58f750ade053429a8315063e0abc150882b0632234483e86a91ed616ac96341f9820e3e0406f8f6901063dec092c45b1b3d041e0038f6702da00447bc84c70152031400a8dff01023dba06fc02b01be3dc408380251d260bbc05b40df824a3e1406f8f6d000e3d9c0b2807f00223de405480c5005608ec00a82ef1cf639dc7be81cf088e3dcc0fc8d6685df04947c280071ece059403f80111ef20194054844308ba118c3a98f7b1f023df43ec832f098e3b2c1c341079d2604947c280df1eda001c7b380111ef209047ba82991d52041a092c01501be3db40928eb11ee104960038f6701be3db4741812483f30a6472b4125802204947bc40df8062037c0fc8e931c1a3dc20fcc0df05de00c40fc810685df00447bc80250056110c22a8df91f09049622a8107800e3d9c03f8165018a02a46b340df80223de47548007002204f406f823f002a173c7b3816500fe3de403280a9018a00cc00e8025005600c46ae8d5b07e648f417788cd1f923e0425d84630aea12549c481b681bf) (ReplayFast.packedGroup 6 0x2c4e0068b21162500360068b1385ee0a3a006d01d1fa6010c83480c7246a09cc7ed81fb05f60a24132814f215e0564006918901762c4a006d2351fb60bec1448265029e42bc93f81fb20d2083c006916b225e0c7c1d491ac9fb740747e9804320d2031c1398fdb2312055c897831f235a34dc3b092c101d205648578d3b1b493f6e7e9901d246a09cc8b58fdb02b242bc0a780db1b493f6e0ff80bb203a010c83480c716253eee063827300ae02147dd806b25f619b46a382fb03220eac20b907d06520d5c8db8049139a127487d875c9f7713bc745c0ff1d152f0603f8049139a1d5403a871d178205dc8974bc1a55646b45e0916a9a5b0bec14783ab1a5a10447924d2d85f60a24147819724fe48d443d8d2d023e472a696c3bd079246f44de91b68c7b18f46964deb810201f47dd48819eda37ac46b453f8a7e34cc4cc84b28fb71a6c35285dc887b10f4440843687ab13cc92b87db07a93f567e6857f25793f362f5857f22a53ed6a1e86a31b393ece28d85349f5f146c6ea4fab890a14442584f979c6649ca7c7c4850a2212c47b08f8f1b253e461b28bd29f1f0cc49cb4f85890a17442888f611ede0cc42584f838036507a7c0ca5109fe28da7bfc08504293df69cb92229ef70cc47b04bcb815a4c9c7bd4a1d95d228740738bca9ef71b4496a8dae811b106c222808c9ef341b4823859f20c53dd635280a890eb096443a4d218d4a09ac69045cd869a17327b9ce3304f9203e2688d4113ad1ace38c8717197d185e0a7854a8c171c6c63645fb8a22146c3c583a50a3a17ec6a693088bf73dcc03885110a360e840578f6f08be2cec3c5851d09de09541c0861726563ddc35b847f0bf63de461686b30abe496c2648c231fb6203a2fdcf730a36144428e8071074202bc7b786171eee1adc277932b08be2cec12a83810c163dcc28d85110a3a01c41d080af1ede185c7bb847f0d6e4cac1d28b3b0f1609543538711084612dc1a28f7519fa16042fd85a09eeb01c47ba87171a193dde38c872f8e22330a30bd32b0f160e8422f8d8b09de09541c08f7708fe3dec4e786170d7a1cbc2648c5f101e496c7ed8cfa9ef701c41d080af08be3ddc59d84ef1ef21a9c35e860f0846312499384b7195e0d143268c709ef309541c0860a9eef33045fec71519a9183e98086c51761182e23f85590992203c3d7885d242e182c30791808e5f11fc39746b3985630546168c2717fa1acc23f855f0e5d19362ac84670c993dd6352869b24b6292c62e862d06e602742ee833d0cf64c9c00681569ee7144428d83a10f16117c6c5851d1c8e144428d878b0742117c6c5851d0e2a333c67a4f71996a33d27b7c0f101ee00da6fcc6bb1bf10c1e36683069df7114c77d493b876e24ea483c6af120d00160b380049edb11348ad4a4188322902749c51b1d253bf63478efc8dd30b443744f2f888e3cba2d5c6370b552676366899c9ed7014423242a185f60a82012c08900493da62a9926a81634b340584f678172503a1fec25107f93d8628894389eab1b3480448e5897e23926d6c50d1b593cee3188f3a9b17153c6c54bd38c4e2f4a6a6c6251a993d3e37786950d3a196c2f084610de24934a1080469e9701ac9fd4f4984d64de27a2c27320493cee17c938c8bcb09a42f243418c120d0260ec62f20cd304e6098c210aba3072396c72d27613cdea1a81a092ff12144bf81509e6b016c93b4f3182ca5062789c1ff283900560678014862f0c5c3834f0f8a8248ca729c699255d14de3168655072a14da339c6731ca60ef41da83af1e7919ce3398f0f07920f047a34f0fa3c60f3c79c46738ce64792785d12523793bf634b86a50d3a219a773c23d03793b8e07c85d08fc31f8490a4ecb8d9242b2764c5ff0d8a0e0c2bf81ad0b913ac636392d7201e48ac11f889c9d5310541054e9381ee0da425a4e838366060a45ac8b5187d39f61ac84b089c70e5c366848509c539ee2bf8fce9cef0db452548b5916a201a691c5f5035a453a339c67323e91c3e17c870e9a3f039c252415d81ce057231fc5a31cce367a31ec63d1a46190c693463d8c7a18fc68f4d2d9a4a34b431d8d2a9caf099c4ad4e498d9a13a2700c2c920fa03d493f4df98b06190c2e34de386ca44626e7c55309610e3602e838c9b7b35a492c4a0b8b12282a6d9c1bd047a0b9a6cfc25904f902a615a82b7047a02a26c4c30d04ce366a008c6270021258e086929b12c64c9c9ee47cd92f626a2022c04506a21f3404a4d81854e1a8c9134d7385a238aa6b3c22d0bb9071e0e38d669a8743248768299208d29861e18a609a3b18549844cd38daa4c225ffc6a504d609a4465911896ef096487a490986ca50aa2f4c5e9121126f603889bc954f3cf420d8f3a952b022c0ff90e694c3107c2cf8bfe94bb039c6ba4a57888215445fb8438945b0b4c4c94a2785a648d242fc44f16ed0ea60bb83a910bd27c606992f8934b4e74173487784be27c49564181871e1b4424286af06d20f74993870d1cde4a1c0c080368fdf0be431894368fdb36340cc83f28c23015404e44238846184428e851119a9184621185530c22147463846118846184428e8aa68c231844211854f0fda1fba433c33b07491fbe27786170a3a33d469283f10ab211fc54a92808fdb184421184a90a9e185c28e846719ea156432693090696292c68e46178a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e422a823f113a055ca01420d80860564701415782f211549b585bb02ae08341d583dd024e041418284470446021c042811b1fe6420c830905f20863e2c30380c3008607fc0ac88dd0fa1088e2d7835b08aa08fc44e817926d6173c0ab820d07ba041418280511aae01ac69088cb0446509c06c80472711088e465835b26d6173c2dd823f088e01a41d58da12106418482f933318ca3d0404186070186088c82192dd25e635eca1d445582ae0834082812707c201446ab817900d619ec22a859303724ea405680b52866500c37485ad06ce24cc4659333021242248419061211a417c306866f1a4e332c27a8c9e88ab055c0938179258604cc22a82f700a21fa617c819e88ab0f740f880510512067c0d285af06ca351c10d420d824e05e40288333041a1fa40db92c3016a115423281a528a20bec207842d0856086a22ac33308a91fa6199812702f201442c981b9016a500c22ac3651266103a106c33300a201ac0bc8fcb0112355c11f845d113a4e149938bc106ca362a0abc12702f201440358e1b1ac608dc0ab94030b26083c1ad8365041a35ac22e93b6841b01441f0810508aa358c093817928060d9c1b2835b02ae386c2c985cf0dd208341ee8d5700d60c9418f811b02e21d4c7c590832712392420d88ed12a5115608d9088860b046c83f4105824e0f841ee83ab02f201ac07f81051ac606dc95592c3243208fc724845523ee40c48ff919d22ee476409980c70896030c0b591c3052a0c1222ac67b0b76019422a84470fd2229c262838b25ba2624808901510ae40a24c4d02f167a47848c881330cde1bac8d882c319a1229e81d91df026634f48e847e9888e1da497087d9131213141c54455a06e482c8ee920f098a2cf422a8f02820b049c1f083dd075601446ab817900d60a440829037241647dc73184c5205e500c3b4835b0b5e0d943ec88d7240202247e58d21178246e449988a703710416148812707c20f741d5817900a201ac3f48e0d03724ea49b580ad016a500c1ad83651266232c20780c5020a47fc8ce917723b2112c061816b060904166c0810525a213140b591de9b03111c032876925c21f644c484c511ae45e48cf885723b5262603291a522fa477c42bc0c31d5d1fa61f083ab00d616ec0da8857088e1fa43b487d91b023bec1c584c501be48423f4c5930b9e0a4409383e100a2355c0bc806b0fd2500c4c4902f098a39ac7a090c29313361c7a08ff490af164c2e781b50b760a4409383e107ba0eac0288d5702f201ac728903128060d6c2d783651e8242f46b581650fd21da43ff87d923e2111431080c723f601ac4c484c110ad35ae044845d081a34846324989818e47ec035862123e2390442bd1fd08c6215c6b58e27017a3f7a42bc989285a3f7c33288569e830d6c04388cb01ba4e22720c5250aee1cb2713cd8122ee47648f88445060936062238e268b271b3c09383e107ba01448dc8d810bb6119438086370d46164c259837c9c4f0e2c30384c5240936066c08d8b82f20144a014d81a3720f744e84d2da4fe1c0c2d8430ba5160bdc7b5817900d634b43c78411024e48d493f828910fa4b0c132830a9a5b01441914c97a4b2300c2db45a590721f7c42285a507ae07142e448db85a21b2c46d44338866357a63bcb311b3e2f8a632c06f006e06e40db849506112f0622e936b0e8a12547a04b1389823cc2172c2e512b52a265b28b9907062e02531d3bb0549281686c8f9f03fe439249bcb330abe2c4245bca0519f921ce2ad855918351f8e94186e08eaf1abc439462385e20b9a228c0271b150ea614b88b686333df491443038a0213fc54442ff852e41d2113ccfd192e30d463b8c648427062c7ff417b80a60df2049c13d0266049c049831f0632090411e8d811a8e21a40bd41f7891a139a0bdc93302f506a68eb8937226905ee0e0817780a234c2049c06b063e024c05b80891c820bfc38083030c3e19f443c4093881205dc204806b0d46024c380862082ef152c2a6870108c6187a0a5c6a50c4102fe533871314c5024e05784090a92152c5a786a30c45003617b8005a03a48d40068d41215e0324036827324fe0a3c144887b02f6099400291891642358c7e9916b225e010c0ac817700ce02fc0498f2502960ca401b805f236e0cac8de811109aa1d5c8e5414b819201fc0d44093a03a003491a8d41215e01fc064927f051e0a2443d800523122c847e981591ac644bc8b5817700ce024c132817b0d361a9c03682731c4a389c02884111e96048c69883292396232c5e091b68127010c03681fb032e4dbc19487230e82024c05fc0b902950016147800d24fe00148d692ab225e072c0a54005851e407491a800d1a8242bc05f80971fa60564002916a817f0a24147927f246a003480e8d2d032e3504857887b017e052e08d8f24817f059c11380c900fe09cc031803d017e01dc39987350fc64b04074811f02b2472c7e989cd236e4d144de842d237a11348e3400da46a40748348065018e0034589918905ee49fc1478289012e1a940bd826503f6084c4ad8fbb22d642bc8e580810446059409a8f25007a02fc7ed83a905ba44bc03792c3036e16ec11f91cf0c3a052c39a8761269e01dc081845508a20eac25d91bd0f16471a0a5d303259e07dc0a5860d0a46471c9268985237a46dc22a8d4a9fb746b495581cb225d) (ReplayFast.packedGroup 6 0x108602f81850346108462a8c011456318c0a185ff16be31b423690c088430d143268c33183e109c210846b16be3112326c4670c9a29546718143217e42ec1dd90c08c9b119c1a2842708421c6c5af8cf0884f2d7c4ce44218b5220ec3fa842107e21884995406d868a0bdc93f8a4f18562e7c67d8cdf028617fc2d48833262a487c687400591321a9c07c806d096e153c25a85111d6a3fac42782d30f7a1a6c4568be9000a06744fe809f0e322ef45e28a1b17a22f7454184670ab202442b78fe2800b226435380f900da12dc2a784b50a223ad47f5884f0d3622b45f4818504aa0bdc169927f0f7a001438c8be716ba2ef45e28bd117ba17fc1a586c508fe19342d48fd517ea20cc5f792691a9a0fbc90b4283a3ce24ec7a64005a4fe26741418427000a47ac1618b4d16960d2c5aa4427884e2ecc2358bba884f119c2368bc285072f9c5de8bc50696119c8f5406d909e0b4c3de88990d3622b4036828316be1c6c5fc42838e32213a036c0f917d2017c42782d30f7a0bdc93f889711321a6c45682650d421a9c3df8283084e00dc03688d9122e0b0c030442791321a6c45682d30f7a0d8438c8be6850703e45f4805f068a213c16987bd05ee49fc44b88990d3622b40c282650d4e1efc38c8a83122e11544c28037177a3da45e28a1b08ce02444b784270bd60a0c3f88bef106235344a28bf480db1abc01b8f4b00da23fc28d813a909f0b4c3de88990d3622b46d144559d2641f41ac84548f7f098c44c47bb84ba096456a47538c660db42a992a68b4b15fc2ff85a48e571a5c34c85191b21176628d8456811b163c0bc85b280d7106c427404b811a01ac025433d809e4892145c711152101ae2eb867b00d60e7c11b892d2449012e099808d0742117c14585d70cf648940278ec51ffa0cf433a87010c62012a113cab11949012e7608ec505221cbc67385d71946012c3368135063e12e427b8e210bb1012e3c585491d8219b421c872f19ce04d425c84f700961cac13a81fd2422089c8f6472b931240ea025d1031f4243f48839001009642522ecc9f70f7d0a2e2eb867b244a00747628df3029d0a0e5fc85f7177902ee3069186809705644a687410f92107c03c832d2422012c885408d8e5e3b04651866d13ea06d405d8253244a42dc00d804f133a04d404641fd975a24dc58d408d83f604cc03593f70bb2175c760845908be0e7c85b811b063e0ad43a98e57096a35640fe84f700ca023205dc9f5036a0a4433681330bae1cbc7608ca300d6280c15682a90e56049c09a922505161bac00d899d016e110c22c845f073e02ec651899d14460a0c16d40bba3ae46347ec902323a241b405d91d3045201f4063816d09824c62141cca3133a0a0c80a906121d646948d191a704ea15dc2608b108507328c4ce8bc11ba21eec0fe8a6103aa44241419110978313dc530c1d52219288e35784f71cd102ee05d8fd301863f1205dc0bb017a4622501c72f1d8204cc4fa85d90bae06d43368ca300d642dc152899d0236049c09a84b9056a489472b801b016e116422f839f03fa356427b80651f7e0236046920a93eb04cc4fa83a12612145c37549f5816a3b1a4ecc79b27ad26764ce85fd23521814618499d933a5094622499d8bf246a2113c59f044e288c1e186052412338c2ad8cfa9313000c81a8a612055257e3888a029267024400148dd89661bdc16d48a79572215e3888aba8fd30dec1bb863324551cbe02880d7244910ee68f80e71ee5003e4ec800f08750cfe29e845b067d19be337871312be27aa337c95f13e9164e36884e924461a7c3538104850713042bb82238e5e3302046cfe72426477c81d9205017a08d40464157891612da082cd7126e9035e082817900a201ac2c98115024219bc1118157246a035c12f8283036e21ec83e823f133a0442337c121022a05e4028806b258606e40849403015a36343374593824e164c9618179275204140289403059a4fa4337cd2d27b1164e082817900a201ac111866f0fd2164c0db80ad0266049c0ab81f107224dba3f4c179020a088c02892d325560aa409381568cdf19bc08285d707c519be0bc8105044601441ef812f0272055c12f81f10c0f08fc0db45938d9e164a2e7cf6f0969164e12f82c90569124e388871718dd0c2e378830a88ab122c7f5430b8d520b2e24a82ca860b0c1c24792e88597124c01b422380a206942c493d883fb41ec8438f8b20863fcc84580792105055e0fe82890e062742046c04301190416082802300a205e4035811b0446383496193a926d619ec37485ef06b6232c9938133024e055c15a422385960d946a3830b04460b2c0358179020a008c08d86cf00a20d6c9938305033e16bc09982b5063e086a185c223059601ac0bc8105004601441ad87e9060b0bdc70042cb80a2088c0bc81272805088e1ee8179036e08fc0f8822300a204cc09381fc84470f740bc806b036e08fc08280230b5a0d9446585db023605e4028815701de067c308830482af055c86d41fd82f211940d282fb0511055e0bc806b00a2088c0d283650b5e16b40ab83dd1aae027418281fd1c1a0b2a0fec365013a46e47a081fd02e24b32182c17900a206942d78d630595088e0ab83dd02f2014417d8199280606dc961823f03e204cc1444157a516041c95581330615041608281570236421a0abc12700a2)) (q (ReplayFast.packedGroup 6 0x195e3678657036a1772647c3dd0e5e403a63dcc8f09f231ea6abd3230275350e9228a30947318b429b8a389a5b491c21c4d278da24fb2665cbb5004616c4351858f0b9d266e352899a984f1a94613499b8d2e266a52bca57271e10e2613cdbb0b652eb60778924963706545d6499b856e0ad404693a890ef163c5de477f8a2217523b2c58d06311c960469286853f0a7c388860527050a7e15786d51496317402f85890d9e16ec316829100462c6c613829f176a2cfc4c281b30e5e31bc6368037279615bc57d8b4128661d94062877f07420ab43b1899b0e490a7e6138a4b18ba017c367862d0d5a008c1bb833524a6148427b8331201e1cbc3b5830910ee0aa414f870f1b75309e5258c5d00be162436786ad00460db41af852109ee2cfc0d9872f006e1dac991810716be067a58dcc5d059a1b3c0118a4b00be2c6c0da85891996309a53fce1914fe0fb261dc51b1b7230ec6e84d21806a00840d14d138bfa1c4468948b7916e335a68ac8a508b63342689c5f31a2933c608982b097df17f43028bee984f008c05b490d921a309a673c655126d338e12f82c71352490c1594cd1890e153c30b80cf0a95332e32a839f0bb528e60118937147202da157c711055d329635786a90dee12ca64fc4b5001612da637c6af0de2121c35440b19ea202c2157c719055d31b6357848b14c1035e06b83e698cb4bc464246778e0619da189c2b3056e0c4c9df4c638df619f21aec553097212cc258835d177912e62a9848909162ef41b784b897ff085c5ff821a98ab1a8c26b85da989b50c42594c458caa4efa61dc359177930ce36782390476359a618c1b316c12d3623d80e71ee61282430c3971ec10b2617d825f28020b244308286891f123c5a64a23933a288a617cc1f1545308e3178986983f1c449544c179826156c2af8c1498171c546114c0183da2f9a5ffc05703492fe612b85e897df17cc6174be787e211fc0a1926d0a59277e4ef92488ee71dcc2964bdd906620fc7ee4bcb890a2d3249ec1ed1add20ee41d893d0832107c746464da6261ec2140c2810c99277e0a8820319b202aa00cc01913bd164e00c85928617006418542cb80320b2a082c0190209173e00c85ce860b00641824005803200125e1c0191f092f0600c8f34977b00647b74bbb80322f2a5d9c0191a41258e00c8962975b00647004181803206025aac01917fd20ae00c882a8fdb00643f6495d8032257206fc01901bd27c600c89f0969f00648424b4d80324bb22e1c0190b852c6e00c914c961300646054877803221da329c0190ca52a9e00c8dfc952300649dd4a63803236ba530c0192711295600c8d8c9457006485c4a2380323132501c01927ed27d600c907c93b3006491649d580323f2a48ec0191239267600c8c16932300649b7498980324da24c2c019264d09b600c826c92df006458448f1803223c2465c0191195252e00c894a849b0064126493b80322d3a49bc01924b924b600c922e90c3006443049258032487205bc019016d00de00c803689170064245492380324862425c84b1081245e31b8d98920739644ec883c91ff00646ca84050c4a2d3c30f485390a60aaa470c3731f1212da46cc09f1c32015425b48b5813e386402b801090f318a420282a70c3e164443c48ad9b2a1a8c15348998d521b9600c86e4912f14446dc468d8aa21a32443c019010a03f401b848b09c30d746e7430189c21b3c180484f83664c3a41dcaa71d1120c61d991408753350c1d4904520911fd6195835088db11b4146457b81ce179a038c1db039e433a037cea11d863a1478f8f2300f23ca2030c62f1b4d006600c8c59209d006682780610032409c49288870af61c5483782bd0c2a1b9c443892500e201bc36388e113aa26440d683832291006630a80188fe30d342bf88b48f7f090c3dec09104150186827861518b201844928923110d191617b8ddc8bf717b4858456d8a9e36d2206c523081911b635384b6814f029c03b442783923b5a211c6310ad90a4e14a829320b10bfe17f913c82ef20cc41e93150f361ea4322415786960244233896e80171c44211400582ae002c44c82650d4e1efc07c8be905ee0b4c00284b700be00dc9de8d30800b055c00285110a3603e444c869b115a1a9417b82d324fe1efc5f486af0e02154c2a784a90b62068c0bb80210bf601b4961856f0506108c213871108ab115468985ff187511562fa85ed1865109e3888cb50843474c7b181cf22b90a0e310840d08ba18720f8c2831eb6240c8fb4197a236073c786415791321a6c456815710424c220abc15705ee03e4169927f11321a6c45687bd062a1c3c984415791321a9c07c826500161efc5f48197006e3da417b82d304960904236878f0436357c0ab406d8d4a1a6c35086a70bc236fc0f8400b800a226434d86a50d421a9c17b80f905a649fc3df87bd0d5e00bc05685fb028e17840f9400591321a9434d86a10d4e0bdc07c82d324fe2fa43de86af096a002c00280ad10f6051c0f9813b0bc20f74208400581f22fa444c86a7096a017c259855305a61ef41328db92526001434d88ad05ee49fc3df8455006e0d8403684210e321934213871719ba29345ce8143058642d2326c05f1a6111b605a823b14c5108602f8b5f034501b65f48265130a017c4de87012526061435282d3084201b2235c0b50629) (q (ReplayFast.packedGroup 6 0x21f2478d2a51c360c9a40bcf0318591f6e40b8c368b7f3be41e291448b7b16f42df85c1238916f689585bd226d1b963728ef507924502372c3cf07823bba203d12b077244ba1cdc1c31df10cd606a861c8647187430f80890dc901ee03d8c2e85af47bc8f483d11e7d0b5616a86e70d36264a158c05d06f5098e8cb91a084930bdc1698ed71d8e0924169899304c60bdc15880f513521e444bc89f50d4a458c34d82d70d421a9c3588edd08aa01b41cd8d99288e2a443ed424984920ac616982f705121a6c16b8ef084930b4c76382f700b603bc09581130dda13dc3b58b5f1e120c9c191888f056229e476a893704922b1c3168b97124a23c419a892d0aaa101c2a64ac79dbe11545638c2e84930bdc169832705623b5449b85bb0caa177c1cd845f0cea27d4124862f183230bc70781cf18813c2676382d300b62d7c18f837f08ca26c277bc78b1ea131066208ef69de349fc2908ef09883450c1e29154986b0f1489749fd863e0ac2119d0c91f5a080488b40bb817607240e589fc817708cc8b080bb231d08ce0e782329817302c61a4c13a316304c77b81e12241304e0e481cf1e2d270e609829993863e6c83582992265305e17b8ed6981b30346668ca109e63102418c831182d3bc6942813a9dbf49841bd4ebb9ac64aac1934ac7a3de3d7c1e2920a8dbf1c5c3888ac684933c2477b8ebb1e661b7c1244ed788223b5a76ec12b09ee47447af81db22193b5e093828e832f065c76b81d103e1065e0f381cf032e457c30691509db707840ed81cf218d30b676e8edf075a3b6a60bcef11de9304e60b8c1310e630b277fceb50e261c6c6164ef19dde0eb4778423384663c743068efe9e07073c418c831078a0ee489f48319062452261ccfb7078a3ec201dc03d0076000a44dd1151136447a40bd1c1187107c640b8ef280f701ec0f84efb80ba017c14743438686153276bcf571e1a18347b24e21a4363caa491c6a30d32248a3afc7670ebe0eb43b14c43988638841e883c31e3d388679583c523751e0671087809d873c2c76191b31e493ad675a8c288f033cac8e683b923851dbe3c0876e988f1c4c5b44c399872311a763d3091d8b3a14a094cb38e2629423b7ccbf1a1a157c3b7478199661e043b74ec3a18a0eb478f4eb58e2a311a742c2d305ee3a12754c0851d1b022421c4e858dce1a6c09582889cfb0d347388c3e868737d41a14c43a39a3c941e591b6986f30dc6214e6b94aa26144aa4e69890e241c199854a9bf737ec5a78a609cc7073c2e44d9d915239846ce80f101ee29526c8c521226134ee34184a29903021410e4a799a7629e2639c511090a373a62ac5830c863f3a540c63115012c062a788a293131c14381940688db4ef42368373131127f67918f2d0c1a3c0227ac0c100ed0bee27a8b0109f22c12143c1990eee0bec4fe828706b60dac4c844b9915231cc25c943c9867491c1f245a18b021682478ca8d124a23c2483c48719022292150c19906ce0a8247ec18d274d1fb62c4890687e74aac44742a185f623f43f683f30d4a0a823b2c5890ec908de11b8c3297df1b3462a468d8de21a3222acbef08a9083605e820c8c1f1adc3074d4381723c4a478ca8d11e130ee1459360952b353c61d484f8b2a213a429c2f510a52a362c68d908df31be437a821c92bb25740d245f1858a17c2543c24315290c0e1818a8c8fdb1ddc3f64303950e0c0c2818a96945f350c27f84f9145d3456668840f1a66345272bc05d06f9394642c860719b5138e28684e289eb13fc27a8b10855f1b5415793089c9314346d54ddd86ce316a55ac48b0a3612cc28d8e7d177922de55a88b698f731ec27f92c899ff0be4318934707f90abe5af82ae80db1a4c0364c6584064922586d39318c91dc63b8855b22e50996352826304ca2bfe465911893bf327427f8d028be709844ef42af855e17ca172c2e514f334cc1444a5d85120da41ac89908db72e8427f8b7c855f1b6c1578ddd18ba292c1b5835b05a6065417b802313e928f607a8990924733fc4914a238d06169a4afc2f114451efe28d8dd08db737741579405166a292c62e834506d606140cf817910b20a7c36d87bf0586257c3888a7092bf257c3888a9e92bf257c12b8e488f7f1c4453c46db8c5a1b6c16187110db21efc5078aff161a2c6433e809124aa090c75488068f7f2aac3d287a7082a20243df8a3724aa28f23dfca5d189e1efc33e46db853e1c4436d86d916fa285c52e8ae090b31b3442c4dd581223e62696c36325ca37546964e498db21fda720c10b0ec91fde07387f69c4f09740f69266979733446dc491f8d5e2f2a03dc07b123e3ce41e18f469c434ddc79283bf237938368df83bf1e4d380e5de85d09c030fc40f680911f7937f6242854f0a96256c6374ddd8c0a307a6dfc259169936ee3888db58e322e826d7c259087536865b4871516c9366649b83269b230d7c94e44979ad24a6c0cf8497246d363606c82b49b1716248078331167d361e2488d2698db0d846364d8186da4a726b8c6d5261935be12f80f927c534b692683e2853f0a7c66945b59a5a0f9a06bc0d70b6931b62c4837318d935ae45d850d0a9e4a426b3c6ad0dde162c9994d59a6d61872665c023119629542d8429f853e17ce38887190be6340a295c1b926d614aa51cc3670a36332a4b3c51512cd0a7e14f8a39055d) (ReplayFast.packedGroup 6 0x194c33c44ff86ce328a24fc4ff093e0a1c51d4207840e082227fc2c3093f2d4424f84ff0e222df227fccd309fe127c5a8868119a631749f081bb0e2202846278a37153e2f4464e4681850e2d449b9849f99a6127c27fcf3b1abe316a24fc49f09fe1404277895716a22bfc157871116d229fc60b8f80893f334c1fe849e8cff039c33f449f92ae2bfc6698c5d055e127c1a28c5a8cff19fc96f86e0893f127c43286e10d021ad43fb8a12893f1e844018d1f093e2d0c4fc4957850e255c57fcc2915fd30ce6af8f3a98531ae466982af18521b8443287a122ce29f2614c4ff055e316c6af8f3b14fa305e3888abb18c202440c48fa497bb039c859916697a306b40c480911f292d465a88ddd19a52d465a883fd19a521b635c886d15552db62548bf096a32d4416282870586255a5a8c7190e222aec60f87110e3231845a88aff055e334c38887190daa36ec0c48aab0f4a05543f98f9318ba2db40f581ad1a052db61e483cf03dd2d469508cd318ba0abc57f871916a21b8443287a1155636ea5a8c6b50d722e6257fc28727152b6e1618a3b858a255a160cb3305822e82359c7190e2e1acc27d8c28934b1b4435484e90546011a126c9a5049a19ea143c287135228ea52ec31b05cd28ee4fa86d513e2242400649f18e2227c451ac2c31b6927c64f887110e3231843888c3b0e322fa416994431f262aec0c58dd4840f075410349f1945a003413293088e5b05b439648998dde22624f7c12707d5273e016802f0b3526f62888daa937703bc07a8036936f2f7472c4987a46e34ba4bdcbe3179213c45e849758d8606b42f689b71c9525761f78b14926b2a7455284f1157123be0dd92c3288120ee5bd883b17090a1e00682d3050d23b6077889b832a20aa41dc4f1173d20ae52a8afe8faf0e0c6914771949e28d42788a3a86473364191460b8c16317a3b6c1ad03da446a394d3d318911b9698a8e268c3b1434242923b096a1c1452e4337866e1ca22e2c6530c39164e2c988f48b7f15fc2e345938d464fba2b5cc33086d0cee314833a8a8f18bc298c36313dd10966e588710c3508f66e5823d0731102e2bf85c51bce168a11ec59715b507c611e81f086871a94353878b06860e921f4c8af03da24620d7c5470a9a1c049c781ae87333f446e5861e86771bbc3ab42e18066153c205861685b735dc67242b79caa2fca14bc8ed12e626ec278898e851f0e3c1f44289a6c6098e388842484931c546804241a73e151a11ec77119d6156466441f18ee2340a0c8ccb5139e3dc42ac8cd4801b0b4c60b800c828b1c5438c8c70816321c4424400d85ee0b4c00686a105121bc434a869f049204ac089929080df02c4023400d8492185403789a9028a06640c8800d04921b4412f8aaf0d6200145a88ea912f6097c35890ff12b90516124806f135225ec0378249155e26a400693090c5e261c05d882b015e008c11e86750ae223cc2eb90711caa14c44cf40bb88ca23ca037c00d261218bc037867c80f702ec44d899703c207c2037d30900f6003416982f704a227d40a28dcb04820a3c1448b2100dd09060a2930904a20034317807b2566372c744843880df01bc21c4145a61209444fa807b04920e7c49b407b801a001403d93090c5e0b4c12482f7125a051203dc01b005e36dc43e877706f601ea11ec76d126900361248615001a4c220cbc11309d101e64928bb50e024ef2006c2490c2a0924006825100f21b4418f87d680f3003412882d304920bdc4fa800500f208f41cf845908c20e64965824105121a940378adb185e310c0cb932a848304ac9f982d7185d08f603c82f705a6001412481450ad615545cb837500f505160a282890d4e1a6c4774145822604ac2724079801a09444fa893680df3bec4de400d85a6092417b86b1000a00344d48107155e097c479810d0da204ac67682b7028a1f345259242801b0bdc1698005064e345c18a82410cf218b41ba82d31a2e0bdc193824908d60c541208679185e189467f80a1047a08841728005097639e41478263023e00344f884cf01320cec6a985bf187225d40378e13213a078484d406f9fd201bc826905300f240f2006c6250e021b94170883b05b6164c006829701762db2372c62d1a4244e2131c67304c604ec26e80990dca072c7078e911eb23d747a98f3f1d9a01e475346e58dca310273cc12b185e3b1c6094e0f9c1e0c0a68bc2f7064e09246db8261133a48d409581131a2e118433d4d1789ca15ac63249f1906227c41dc83c50396464a4f8c1cb233101be84083c520f10036037800c8b273a5c75b8ebd1d6639e475580791d710cee0e581cf1a2d0b6e2df8ef51d363afc7798e7f00f23bba15bc6d1056e05e42c989f106760b6c97a4ec784c61b940e481cb1e4a0f0478f426384c63b1c1e483cf23293b1e78a83c11e21098e1318f16958b1b7c5624e89866221c41d18675173530de2928f5685af30dc16b83d3078e0f3479e4e0f9c1e0f047828f1103fe3a22747c6ef0b22123a710c93b0cf1123e577848f006d383e78a8e8f03fe3c1a61bc2d7186e0f241e08f5a986f3d0c1e791ea8b8700cc1bd446d8b8611b2616c4b10e0216da1e5cbb10e2a2e7a16bc2d707960f0c1e28f5e87973d641e5920a849300141244ac7a68a4b3253cce2123a10e9e3c583a70f31101e2038eea8b7f16fc8ab49f59b6e)))) (q (q (ReplayFast.packedGroup 6 0x42dc0ab85f326124f2c31fc5e90e2a17b468045e98bda34920abd0b711ee359c85b85f3057a055c60b870f05fa262c7c9932b0b0221e438a8be3031a18fc72c80e71066323498a87ef0bd21b7243cc58117f6063431f8e5901ce20cc69493150fde4cf42f4c1431451055e2ce81a102ae37cc55c8a4f031a2f8c2f4932b10f234a4073863f0afe2fba43ccab9149e2f8c2f4932b0c4a21e455c8a4f11b22f8a5f7d3cb1a01236635785e9265606346bb84870a9e0a9c9b188d919d9055e0c68f930e2a055c99880e717de36249ad8cd5027a360c6f74bef98c24f2c5f74157a52e3e4c2ce81a102ae2aa49b180a119d9055e38a9297031a16740d08c610c4a055c43ccf61279631b411e41578e2a055c28d8d8710f236e40708bee9b0f1c545fd8f93145206442b781432572425a0abc7150d5e3e4c6248d77090e0a9c0ab9362854f1bbc20282a7244e353435286971a8202a26bbc1911ad715bc8884d67a16e4c226aeca9d01ce28022d2cc3f0b4a201a2f2c4850bca2f0a60ecc1d0871354e87481e11dc134be7fc81e11d31349e0ea81db1d3d347e0388ee0884f347c76d84271da5347e0ea81c303b63ba268dc14316492fbe5fd8bef1a4934562b78d149a2f09ac9f54d15832240e25b7cb6f082531865648d2b14ce2d242f48bfa989f15bc0c8921097f320d47d14883869a27a23f0c34b0fc23f322f4c18f0bd1099e133830d11052fbe2bf863e93d313f435d83830aba498a18cc597063123ce59889e9161523562a788d48493092469248e98aa610da46ac48704811b765f1933d16611a2638888d48be7255c2f9859d1352490c4798107000a2fbc6f9829f11d21b7414f8711030a038436a87191c8e4c246948a7d17ca050c23e9273100e200441c92691be2396429481f10d124caa5f7c9570be616744d4924311e6041c14f86d511d2308c98448e9830a038400287110daa1c646948cc318c223a41a78e7097830c7c33c4adb926e02dc33c8311047e4d7a54ac10d060e0c140d98e5294a318942e24a3d810a086a51ac66d0881289648a813a942f04341cb830725ee123496c8bee93e34dac70d867893bf11841f2498b8ca6208243cc6f113e11e1624588988dcb1ae45e046db8c5215c496c8a248d7300d497f42638e2228d4131468d85e62942131c2af04c517ee35c8db484c7098c2f9c6d506772d7c98442c1945a28f45f442638daa0b0438882630b3a0cec38c930914fa36ec55d8c230be6396c7238be50dca20ca19dc71104c61b5438c932b261236ec3448abb1a0618a40c5857f1c9606b43c2883303d220bc121933519690b06160938b289636ea160d325058221e413182f906750b0643c871127164cdc669871104c60be4732868d0db61b5438c8d290582391c23e86890bf6277a36dca170db619fc5be468d8d1a1a3c3298d5c90f3334c992871104c61a245fc485385f218dc128898a8be7308c2f94475880a0aac42986a310f1098e2ce826308ea1c4451a44758daa4c245af84750e22001454a45f385ee17ca2efc655072a177a54ac47507fa3484122929f18ea1b547c98d2901220b4c7394a51a46a098463245e982ee396223ac5e907fa11d40d045e995b61c441fe86d527164c240c287190daa36ec12b944b0bd24cac9e58d0289470d3c25149f18d5e121c2f28a9487fb0ff41628c4f07fa27c456d8a5119a531b608686d11b263d841c98c6d0ae2353c0c049f187fa27c44d489569a27095c7188e8b05390b0636a87191f2634a4160867e84171e6c1054cff9a8e357c1f24cbd858a32f2676c18f01223e9265ec2c315ad27c61fe89f115b5235616288d485030a040d040118dde00424bac57f12e932d62f68e7a85c3121c1704c9d8a9e39a2483c54f120d23f615f88fc953f00cc6c3460f8b2a2a7a270c4bb0c1d122624484e08e571cac9444c6d890a35aa0c0c1811ec10a061428280910f015444348dd8d5e237247fc25119fd22b66db899c8fe3162472045f78bee1fc243cc8ff10f222b25d9c26917653106280867e8bfb1adc37044758e2217f21fec6d526120ff423a4c17859a0c343874a519e7618445f445fd96be17f4620447598da11d414f87110e3229440508c1698db11d4627c9a92715310e1668f9888eb0abc23a4c418c02346a23ac9f1045a11d414587110e321b545998ba12612512c9e58d089873399c89d4c29869e16a223ac475045a0014388828b17f31b5438c8dbb11ee340c7a28bf890db3feca218f9888eb27c44364229845211d2436c22d1a2608b461487110daa1c646dd88f710da2aea614cc2905161c444ef82131be130b604380890a9127c64fa86d513e130a636a883d0f521c4436d8e2311ee3e1c61d4bd18d5a1bc46a784871ba217946364a37821e02a24fdc6ad090a27ec288810d06ce2f2c61640119c7e00446b38b42921b32f448649fb8a2227ea2e7c4850a22173a116c22d063e28da5e5c6a30d3a3dd224fc71118f508b636a822d18ba4c22116c6d5093e0b34984862d22c64f84295822c96a312141b08d2716870dcc1b08e6a95ff2f2c6dc8dd1066634524fdc4851b263d8408693970eca0d84616417193f605c254fc2691d0528ee3688485101e3dd46fe4a3786fe334a509c4850a221b4408692909337266c2d949f98e2213ee38c8c1f09f6330a4abc2c527151fde16288f68d03) (ReplayFast.packedGroup 6 0x55c82a8c3a85c31a5c5e5424186d60d6c12088ca802f005c5af8d6685930be418f934a854f0df440b42758da2261451b80368483043c1028bbb0371081e31a858f032616da102c6d11a2d078e6c686a882e335a452a40a98c5a1ab467486ef0de205c200bc0a91ace078c3688017057a043428a89630c7e1ab41038bcb22c5078e6b38017216e0af431f862d02ba081410381e3191a317c5988ab9149e02840738091000636f462d899b0212300a0f1c15d03c5081e29b85890cae02da102c6ad166a0d944848de3128e1a8c34e8697164234642da41e391ee4a5c38a8f931a52062466a80e709e237bc5a6880b04b21dec5fd935526b50576316940d0bb22ed443b40e5831236fa00bc01701ca1c641628aec81cb005c85b8aa281c70b144f64017802e02a685b87f6802f42dc0ab80a919f61ab42f48d0b0c5a2ae459883ab057a343c527801701ca340407181e30312323413a8d8901ce2f8c63b87a50f4e211c40482e10942341c34186431c99039685b815719f618b415e8a4b18ba017c4c1866281c742dc66f86d102ae33ec5278ab916620af46f981890592323413a80e724e638cc63b4017815242dc2f48d0b02ae33ec1d58a4f15722cc415e8cc103c2005c0c480e3191a13dc23d80e7169a128412c880b17c61dec9ad813d02b9038e1d581e11a0217d466083831a1e1af4356862d1572153c6e18be301c6341c32181ed0b06363c425861281c718b4356854f1b8650dc2438b31157206240f08a4f074e0a9c45a8c5f012209047ce8d690cc1005e05490b71982337c23f81911a1e1af45278b31157226e44da8d01070637cc0c48be304b2050c294881f104a1e8c40888430f6e31dc26585850b0e4cf407180e5002e34f2054d0b7015223da0f1c48d0da218b435686f10a9e17cc6e18a3b101e208c5e588e1123907863678a4b18ba362c02f90a48153359c31f862d03c61bc4103848d015231744c18308815342dc6b383ab0c7e078c103835f057a1234368862d0d5a1bc40868d89179602a49998255192e0b841b881890e2a299c9068ca901ce09f47fb87a51a32105474e81e104090dc685b929685c31b44378848d021a02a41348bcb047a18846ac84ed0a6623449af42078c7e1ab46b381e30de20eac10386cf1496162462e805f1b164a6c53081b30595081e85b8d670c7e081c1d584f70c5a1ab40f1929703120b842a88dc30e2a299c66a8ca91b7e2fea170c3ab0e2a33546388d251952119c1a485f50e520f52103cd67216e18fc31686ad03c6153c6e182e106e24a5c1d88aff09de1c545338cd518e234949068d2b0d820e0c23380910bea160c10387950fba20dc73183d887631ab42a78dc30ea634cc46a43718d9e0f5c62e42e18c7e359c0f1862d0d5a153c6e19437057a0b8436788d50cc235046b4899a86bf1bc4357854f0bc90b264fd851112c5078e85b81e311ed09d631684ef12c6043462e8765153e16dc64b8a2483c7359c85b863f0dba078c2e283ab0e2a314a0f1c3ab216e359c31f86dd03c60af4086862d0e4a1b6c16482bd021a1ab4368872517960eac31685b7122a0dc4105835f14c64eac018831f0136325c56d867906ae11846ae8275076228140f083b921c51b6e392862d0db61cc494d870b2466025c21c4731821a1ab43688bcb0c5a16dc1b8835f14c64b645e047258c5a292c3858c5c8db7162c36d42c9a5361c2c164928726be394c4c284ed00ae0e8c18f8c1c8e170dc410586638e4a067a0f1d0b70b8a37cc27b85210ade064438586632216078c6de8d1522f607b438a8a1c8e17077462746dd9426359c85b863f1be61b743858f9314521c54995936319aa2fec906825917cd1c2e31f8d670b8b162c31685c48dbb18b42a9836d0ea64acc2204663953a2a945008dbf150518fe85b8157187517ce3788dd117a22d422f4d0b70bd10f5e24383d68bcb17947c745e98cca4c221ebc6f10d5e213459641cf839e0f5a289cefd262216c21cdc1791ab10b86243854f0c4e162c63782e111c226121bec1c3106107566a981db03aa3c6215cc2b924f501c668f807107350d5e6938d2e8573047c4a4420b86be0dc44c2415782ae1674105802d003617cc85b89a90572068a164c17913e1082e0ab82bd05be0af42ce81571352359c164810704be42dc2f9820b0c7e044c9d142c996be490a105cd6702ae041c55789a904be167415e80ef04162d7c5a781a308ca195c4278c452745082e0ab8d67020e0bdc00689a9057a23c4678831104160b241288631104204ac09386530cc611849a5835707c9082e0ab85f3216e26a42ce8aaf1ace0af417b81072566068c0be8d2111e2001407081850d623e4c94b8d290a26308c1be936301220d3c2d48fb1107a072410545139a5206442898a290bd215549b18cb10e624caa2f4c62f0b8a4cac72d89dd10660d14934917508710b7e0068aaf152a1f320abd0b702ae17cc5f941e3981a2fd452f8ccd1b7e32820abd0b702ae23da0bbc3f12209055e6f985f3216e055c0bb81e30e2a17b42ff8d01142e30aa0f1c5e90bfe285c6244177a16e0cec36e85f3216e055c0c68f93252e4cac0bb8d0f17c6078c12c81ed27ae1e4c98a883f05be1c2c7ee4177a6564a5c0c6871517f6335490685ff03c605dc1028c49128a1e543c983450f4649a46cf80b301ce33d43df8d288dbb)) (q (ReplayFast.packedGroup 6 0x56c6eb8dd910de0cc41bb8417070242741d880d1019a412c25384f78b122bbc99186c709ee3642253c3311b960e941d1939710e244b425d844322663cc429287611bca265c1fd43b1801a300a1c0c15b00ba21bc19883770c66021c0678a55063b033c0068c9682b7038424c912f0dd244c418e83812256044c825874f0ebe3bac060874d06620ec407c8aed1442129c28288130fd64afc39c8f311ece508c6cb815a894f12ec26083a108be44ca1d8c38122561d3419884af094e44bc3af8eeb01821ba4898831d0226412c3a78dd71bb215dc899845f272e0e8492084bb0ec64274798923d0e723d9ca118fad219202141d88e028ec7017404380cf12de34ca3a6c75f1dd644bc3749131063a0e04895811320961d3c24c91291ba225c439992bf0e161cc425d874c8e1725c439d87ff0e721fac28283a709761c2a3afc31d06791d3e1e083cf22523bac3a5c05d24490e06089874b090a1ba4898912f076a0e0418e84e90d9230ba3a6cf31040642723a5c6e9226244bc1da831d0e531ca42c247318aee4a348994729898a044c825471fa13a044c798904a863b0eac3749131225e126489a8023063a2e9c3088fad13de0e3c5de871f0fd61ce47b38725824e3baa38fc4bb1bae376428285070aee0ff41d89132863b1ba44f786e9063a1bf609383ec863b44d41d586e9225e0d8c1ac8d5f07ba3eb477580bd1ece1cec3ff86fd248e3b3c896913708360c7237ec3ab1dd63d9c39c87eb226212641ca8573226615dc36c850a8dd3146c37e84170a221ba237ed12f095a44a437e84990a2204bc775804112e21cd43e387f506a244ac196870b8f1644b237ec3c5025e3baa374c4ad225244bc24c86fd225604bc3c58eeb225a0f14020897108320cb437446fd895a44a48978499075a0cac09786111dd63eb40208971083e1ba685387348dcb18447d646dda44a3baa36dc3bd12163d9a344ce1320951a0e11d93c08cd3222c3724663817a276c04a4661823e412a32bc44b089244dc4ec9132808b107c02246438406148c2a0890122590c76225831c8c6b1ccc7b34607811a181a2edc01704c632f210cc4f3219501be34e8e4f25761bc437786f30c6a2a34a1f8d810b6206140cc834506ca01bc59082190cda0dfc3a787670e1a19c475a83b7079a1d8c3b588c300e631fc5ed8a431b5e2c8a037d2250de21a7434a86ef0e1a01bc1f7924d17ee1e743b3845d076e19d42ed87db0f0518fe2d388091a7518864ae852c8c272cd497540b181620b5a301c6c30d762ec22f9c3ab001917a61628ad08bcb0afc37e45d58a823a8a17fc081178d0a4ea26829305fd0c76333847285bb148c2b7423f9aba29ba0d5c18d035507260d59429031a29ba0d5d4291579054e0a98021244a1bc43778033006a0b74010922502a61bc43778033006a06ac0109225047e1d6c3a581c90e9d06ae0d58f50847f00849128153047e1bc43778021006600d40d542dda246011c0d5d24d13aa1d7a0a9c021244a00d40a981aa847f0c7402341ab9d6a1a7434a86ef0e1a06ac7a787830bba47020d5c787036e1d3c11f86690f05054e60f8021244a1a540a9875b0dce003429441538bca008491286f3006a17a43a58153035617520a9c021244a00d42f285e90e961bc434e86950dde4ecc18d8f510f721c7c3a6924d0f3a0b742f085c104a2054c0f68a8a8bd31bd43c390f7036d06ae34e8695035607347aa85e11dee1d3a2f2c021244a1c322eacb4b035a2ee209cc69524ca1c3409c86e68b9300342e493071d69172675a82bf002e311a2e2c1191825099e36582cf04ce49ea2e1c5890d8e2cfc44e80b5047e0e8496b45b593a2230c758458598361c5460a4583831205022bac3b9007514a600b85288a6f2bd499c8bbe8a532d9c15f8af2833714a41bf41938336064c01b403b807601da299ca2f0ee114a60448a4908ba24da276c2f92695137e20c8ae5065a1fea26dcc8f13a1109e213896a80db0e4403644d99532062458344d79f4e2f5a16dc2db116e331a265cfd10ce912d623d8de088a718cc7f74415831e2f321f4c4851b9e0d142ea855324422e9c67d8c2b0bfe03847718b31031a16a441e87a911fa09fc00b8b9e87b317b42bf85c887ab136426f92368763136c26b9236874f111420c885a870b4afc3e784c708a6274c4a8437da46a49440d242db916e0b6a1bdc01d0b850dc630185f50bfe3442170c15124910ae624584b4854f018c0348f20852f0e948df42539b3a08b20abce610459039632d856f032218f48ea40bf88c60e12038d41b017d005e0389055056e005a047c3e913c101c600b815700e2023c00d802d1cca1f02047d0b70cde005a038c1570d5a005c00d802d057a01c408682e11a3a39940cf916280e3023c0ab8017015e02b471a801b005a39940cf8071057a376c043935b052e1a2448c88cf131e22444b980e5115d01c615e8ddb002e02bc00d88a91a9e37741168575244a0644038408fa612005c05680af1c6a006c374922504a60be4047831f0571055e00b80af015a00bc00d8157118a222c16289cb24f6185446d851f06f624ac91283a11ffa38d4153435f9a9e284a129c0af015a38d400d802d04a6067c213401787620df400b83a706be0674476837126110ec60068016874f26a400b437d802e0af412f8da486e3415400b435f802e) (q (ReplayFast.packedGroup 6 0x105c01280eb0eaa1d7403a8819012644cc25f85770a09024e1998001200e1754a0b8cf9213a148c3a181670126449a012d12b040644c401284c50561009689780bd040603f402283332256111c04a817b226a08ec3338671226e009488e423ba25e44ac2238045040644c407e8149017a11dc3fe88150db214220bdc417226215dc278913301be1754110909d02361a2204ad12f2256111c0228203226203f40a480bd0002401c02180950cc61d043a392dd0eb21ffc07584710aee13c4899838b01be44d433885bd047644720a4c3b5029244aa07ec2032262011489780bd0002401c021912d083602543a0875901d603f4775817b075624520bdc0450002401c021912f226244b420d80fd1dd602f404a87470ffe111423884f118123b0489540fd879e0172022d12f225224bc77580450782056a022d12f225224bc7758001200e056c009c94d0e821d6405e849d113e004c0224053a25e02f400090070086080c898805322520f0424e894d008a1d04009838880a7080c8988665225e0004803804300a644b420d84450cc60f3489a405381fa0cc410191310cca44bc0009007008605240bd91330aee112433189ff082e3bac275805307ba35220bdc0fd02920cc40bd8ec11dd505ee0448001200e010c7b3805d082e13ac2ea838681fb080c8988665225e02f400090070086022c89583b5088e198c20b841b225a022419983bf0852175419f9417213a12cc291817b1dd603f42ba417b8666066c0bd43bfa25e44ac2239131076a1994899857713fe11dc77587f9070a0ac608d904a840704d48978001200e010c775892f2252080c7b3805d0e66105c20d912d0112034c112912b056244cc0929417070f427429180fc85630e14330422587b61e2a101d12f1dd60f4489a41698002401c25d84d5117e412a069c3330976022403e816907560f6c1f0912b1dd60a9c897913501823d9c22380d30e661ff43e783870716004c2de82b108ba412c2689133044a4efa0b4c4bb0002401c0b4814928921354899904b02da4ec491e87391ece0e020b4d12f02d23bac288820282d312ec199912b02d202f40009007008601dc39d87ff088e1ccc3e7838700260ac433042259522088411291268563271c91e8447011200048038f31167a254484e91272266037c2ea893b0472105c89b87512239080e6e48fad017a05a4199912b088e04d408d84bb2256022482584e52446116c06f8221001e384c0b5909d224e15047878a911c1105a689583b5080e056e09a913082930eac0ad81490405056e1d5913302d224540ad416987560ccc22c878b02d213ac291853b225e12ec000900708920ac4825872d08de00641bacd5f1f590ac61d5800109aa03346d4805306ed05a61d5878b09761164216912f1f5a02f4224801920962454066401980fa000480380c702da37fc110801882b73bac0a483ab0f1612ec0009007007a42740ad8417085a44bc0668fad017a412c0ac82b10129056e6e5833308b21e2c708859109d622944eb83750e02253a0a4c3ab2892056c89840fd8002401c0ac80c90e661cd403a873f02920004803815902d2059c899912708b6252c07e43b1818e131c2b38950874f10448b14007804611dc7728667223a001c89b4381826a3baa19ed34507f90c764b8937f074d0bee89883b5225d080e48a8eea82b70f3c89741039bae376410840fda22e350c88e40cda25e3bac1e7840709aa44c202ecf6701722faa00ac2fb11e5000607e9129225e0334089904b0002111c222912b225a0f7404486571361000618e9133025644c400084bb098a44ac22f857280030c7489980fd2252017489780cd0756056c6eb8dd9020644ac000816b02ca449c84e80cf040634cc00a89611aa2148c3c888d1225a218c440841b1f59040e18e913301fa44a402e912f019a0cc41ee845f226a3bac01180c1016e0884709909d12be34ca000c12b226244bc06683ab0002040c399812709ea3baa081c7cf257e0e1c0098102863b44bc224812b226215dc066811320960cf439284c107560c7489a433d898205b495f88271626158c84e852304050c7606084490aee1fe440984770c02142207ed12f01fa44cc224812b226215dc089904b09820c740b6909d0406148c2b1812710523bac39b8970863b03f4899812b226244bc089904b162648f439c89710e4903f609380fc85631cf479840fd8226412c8978eeb12e21ccc95f87c30c86427479884bb01f9034e77587371ece3eb44d88b21038d033609580cd225244c419e8eeb079230bc066912901a638dc897833d01fb15bc2918eeb12e21ccc3e18901180a44b2069d1331c6e44c40669129024e044c775904b079213042c240cd825603348988381225644bc1da872881a318b4524865108c6237c9a940cd825612ec06683812256056c898874b1dd60ef406880d3247a44bc22382b10fb21cec7b38fad001a03f2158c0cd070244ac02e815b11ae0e1c896832908562754158858f063a1c7a068c3812256056c9f98333225a1b6c37240cd870244ac06680cf2096427406884bb1e6248f439280d3938e44ba068c15b06f603449298633019a412c06780d3070244ac02e83b1226204bc7759135077e161426391330ade3594913845b26a61f6c32d9136876313142c283bd0db90346068815b1bae376427b438180ba) (ReplayFast.packedGroup 6 0x412c56584d5000e44cc2bb913081270124775913507a20004803803d018201dc39992bf008a03fc9d8816d2266230c09d4049808a3b0409a9131225e0114004912d0002401c8948049065a0f0420c849d06a227143e585230fd644d4157850b0a0e12ec3984045808a024c08d8406808b44bc04980950182011204ac009225a025489588d70fb21cec0498001200e4e1c0224095a25e44ac04a91310126046c77583bd0002401c01e84bf226612f426184bb001244b4197844d00d2020c6ec809d0182028c894807709f213c439987350f9e1cfc9609411014a04446fb801d018a427438e80ed041a161c12d8fad0e4e21746af843301361e7c3d689171a262deca058a7a814b44ac04a91310126046c77583bd001244b40009007007a030403b87330f9e50442dd87350e7e1f0c22680a309f212fc89984bb013a44a41978dd71bb2042493d80a51f5a357c2198059082e10d404d8f6d07f2234438785230c120392052d12b001244b40009007041a106c84e94151ed9028e004912d0002401c01e80c1063a01dc894873b0ffe11c420b841b06e9025608f8093a256412c0498095098a056a04ac093009a412c004912d2256025446b813505f502560009007018e0024896832f089a1f443ea8de5247a0fe44a88f31167a44cc84e9127010e24ec4cb4093a09644ac004912d0002401c775803d012a101c04988d6812b3bac026904b225612ec2639133080e0004803803d001244b4895832f089a44bc06080770e661cec3e787c30ffe50447b683f9012a11ca04ec009225a11344b880c10e661cec6a587c30ffe29044808ae5012b18ec2918d7b226d0136026912e81271f543ec923d0e76029c9d8404d882e0024896841b08323eb46af912880871064897403b9bca0b744804019804619c4333911d13b244da004c089225e00ec8958459016e022400c912f0086047c825800922523bac4b887370182018c4d886570472449c7579116807700643308447003200ec02680092252010c77589710e664afc39b80c100c62544899812501be4274110807f02ca4bca026c001200e031c3304043826a006201dc0092252006401d873312e20e0201dc4bb001244a400c87cf257e3cbc89584cf02d244ca012c3ad088e254426387690fb22e3a004c0190002401c65c8fad01a60894895912f001202f40ac909d026a3bac203803b0e66047c8258385024a44ca00cc0191f5a00940268043226644c40009007013a10b48979129078215dc24e80930a0a130415840938002401c40992bf11f60ac2012c04322660fbc012912e8087024c00c8fad085a10c40218001200e43248989129093a47cc89a85b90dda167c1578c948087024c00c8fad008610bc08140438002401c00c8fad012610b4894912f082e010c84e80c9013600048039131093a01241e0804d00ae3bac86489710e6a1f1c9608355031a2732049c0191f5a0284049912900323eb40fd80950042013402b8cf91dd6432430480df0442445c0ba81f50f1a1cdc03a4095803202747d6409380320dd203ac971225d011608d8eea808700647d680890002010c899845b0a8202dc4b092b90062007401980db246a027404d8f0f281210c417a893b047223245ff4043808600647d683ef225e009489885770002401c6a3842d225247cc24e8a30808700647d683ef225e009402691310aee11240448001200e351c20b842d2252012424e83c1008611c43fe92dd25c21f2440a88e511f60d441aa850b2256412c194826308b2350418089850625010e897913100323eb41f780251a8e10b489483c10002401c02484170aee112409e80a50146030c88e811b1642412c88b90c9098205d439684810ee5009677580c1004900660009007003242740ac800880330fbc00c8043201644ca00cc04508b244c40009007225e00240ac909d0236412c00c8a092265006605e84490982006202ec33908b21e2c920805d12c207dc0a8405d867211649208dcb0f160224018801d01ba036c2738e8f1d0d0116898912b225e0ed4022405391f648fc4724045a25644c40009007225e00240ac909d0236412c80591330aee1314223816d070a0ec440987110a11010e77580b9004b44c48968001200e3bac01e912f079e15dc224807713fe1ccc3e78043004a44a424e88e522560fb43854043a25a11743359136804b44c489785771dd60f3c2248001200e00f403b873b0ffe11c420b87450a463bac898912f079e0004803803d00ee1ccc39d87ff104e15dc22489ff004a44ac25f87130ac1009600391348013024c4d880930002401c01280c720960114029807503f600241d58407019a0cc45cd83a08013024c77580450002401c01280c9213a021c063904b001244bc05e804300ba3d9c20b841b0e6e44b419985d52266445c2248683063e44dc893816f05fd024e0009007004a031c15840759dd600048038025018e412c8978855079e047c8984025808a44bc00090070086080c89880fd066605240128eeb00ba3d9c42a84170e6a4b040758499012601d402f83eb06ed024e0009007008644bc0228203226203f40a480251dd63d9c39a92c101d209cc075849910aa07ec02e841700a6026403a864b0b5a024c88e81ff222d024e31393f080eb022c1194025808a3b048978045040644c407e81490002401c021912b012a))))) (q (q (q (ReplayFast.packedGroup 6 0x340a0b3d305165e2d7c03a409598ba2a342e14075968e01d40b792b127162cc42c5892102da42dc32e8ad51656059c04a416fa7162cc485b816d16562b540d680750c4a2ca411381a10bda02e20b6c16d2716237c598416da7160b645984075968e01d40b3c01715aa0af49c58b3114d6237c595861518b22c44576838312ea2ca4316944f0a26348a03ac167165601d49c58ffd166101d60b38b2b27162cc43cb8075012714740394075812600a43dd8ad5103a059c5958a6b03da4e2c598816d162211ec36280751652160442187b1285e2cca03ac6c718ba18b403a929b01f505b60b38b2b27161594598409382ce2cac0b68b2927162cc4379809282db4e2c598816716561e5c535818b0a3e185428e8aed162201cc0b4c5ff1cf9059e2dd938b1662059c594862d216e2b54a278095835a02520b3d38b16622ccc0b390b715a9059e40e8a6b0bda392c6f38c5482cb0d6c4e8415b857e160a0a4c71b0053368c0148af681f7170c915403b831a2fe2014c615179e1474039847b0a3e003457184ef216e2d4c01482bf01c24ca2014c2d90052052428f800d15c6237c5f080fb16a63b9c15f81ad007503ee30a8bcf0052147c5db82d90a3a01cc0068ae311be2f841c1801702b637d407d901a82b72f9436580170c2a00a428f82d90a3a01cc0068ae311be1aac5e78bb717c20e0c50c80e71afe406c810931110ce157c4ad834317a9052616c88df216e00a428f800d15c62d4c15f851d00e6185416c8be1035a00ec90181bd17ca02d42b98ddf01f7039c50c40298c2a0b6493d92650f2e2d4c34c869b17c22f946d281ad15c60afc0009203259606f477382a5016a15cc2598a191bbe039c01440f381e603ec44d8ddc827b0d9c5e941399be6098a092c4790b41042665a8de721a9040e2c4922b01fa125a07fc3490b0903a6074867c81fb4f1c2d940e9801a4142055c3250cf9015e2c685b680ab015402b80aa81cb16f40d440df8d5a282a06dc213157e062459c40278aa218bc07480db0de2039401384031e1e037c6e140ed933a188a075c1c921e503a63178551080a164c329861e81bf1bfc06f40e58d62417206dc0db0aa218bc21e40db8c5e154417a86f10e0e2e5c2d580db04a21a4c17a8a810c5e3884a0440df8d26492206dc551185a036c2a886f105ea18bc9be854481b711d42d5802681a7005c1e540098032065400488cb051e2492066c71b175d032600b82bd0f0e448c193409b81361102051c6a30b5a12da04ec02d0036022415581a680e734a485b802980e62a5c17c80a300520944318809d042d02e6a2790d080532dd40648b05057e095c0518c87017232140148c8a81933b1469440b980e62a5c69480b9160a066416a40b996ea0afc5ba80a3277201cc54b8d2905b200049e281ba814f27449158eb100be2852052c3db1d61028e9d78d28813b027485b8d28813b2dd49dc92c31a520b6400082bf013901ce9858d2900e642dc5ba407380e6321462c8c070bfe3b14582818b1556512c3d28c8910724f2c6f88c8680e734a4039809d9d8a2c12039cd2918b202741398d29216e18b40fd8c070bea321c3cb8a4b18ba16d4049805f253635a43788b41276e489494a807318f902761398d2903f6027409c8092813b34a485b8b75057e18b49dc944f012b0b640004093a16e18b435686c70f2e162462e80751d624a6c4c184cd0b8501d6932862d18ba292c2c4836b07b61784758808d20aa067a031c10d00c600244fe89b080c7006400484bb075605e403185bb072e39441488017054e01d404380850112008c7ec8f2b22e247248e190b50172504422687d525ba48f47e4906d055a46c403bc1671cb901d635680630b1200640bc8e510012005c3ad9333072e232c1f3406380324b0c70b80ad02f209049528e1b00c61e3c2d8406380324b0c95286a51b35006600c800925623174316935307264fe2026c3571ff6404c0eb8ea0809329840a34043804602144d781f9115d002600c800918b60f848b183dd0236488a004c72f10b2010c47580190c5a00240288a5522320f741f0892d02361392022cb31057e2e7a021ca49003100f635a86028013002400cc3f526110026019802b006201445af8d69132226ec3224007806600ac018899113763692000c04d00923bac00383ab0002401c01e912f018201dc39d87ff001244b42229135007644c423884730aee0064899403b800e0eac0248eeb008a002489683db225e44d489480c112e2106419690e10e761ffc2fc8ae4800f01247758007225230d403191330076001c89480491dd601140218169247a1ce403a4043800e44a4004912d008600ec0008007200e44a4898849d009204ec0858009225a018c899844f065a3bac01e83510f8a1f0c1fb885f0a46054484e406380760124022800109ba133c09d403ba25e002489680072252012477583c512e20c7439987350f8600ec48088732265001e0248eeb008a0cc400384bb074244bc221845f2266018c89883cf0125018e0228331000e12ec1d08b3b2622047c022845f226644bc22185bb209605b40248eeb018244dc0318009225a020c0009007222e265c17f822f0e6e3f1c9a79387105a379491886470abe11a41fd40938aee028a003d12f226a000480380491dd600f40228009225a111406083d100ee161439d87ff0126) (ReplayFast.packedGroup 6 0x11c007806f06b20d9c2428e930a1a1abc04e9237006e042c72f89670b362c240d2409d8d922e9c47f930880df1434242826f10f6397c0f9400f974e00ac08b806f0a1a027408b814b01f22e9c1fe8367075600ac17c84bb030200b405680af00462a04494865f0d4a2bdc8919317049223e44e588cf13d60afc007418181e214341ac84851d26011c0158bbd04da247c08992231dce060a0a5c4851d262e9c17c820b2475045e04e8367090a3a4c5d3802b05f2045c0a5923b112e1c040c092db25c60df49ab934a8303225c2428e9300560be42b880af08d618740d292c70539052e093850d013a0faa08bc11706ce2e9c91d8d5f000a0c6c79b41178a1a2acc04ec09d07ba0d9c2428e9306b2011c01586af022e052c91b86c90675052e2428e93174e2ad401b8e6f268a0c94a1a4117805a02b418a8db7034902761ee83970056027401680ad1efe06fc18d81c6813b00ac5d3839300de0e5c9ce84851d260be404e820b156902761c98397174e121474982f906b209b412683fd07ba026402386af00620bb44bf8ecb1c7618f44b2406fa6ae357c10a40478a1a2e9c01582f9090a1bd434a869d0d421bdc65288bb008e184410e40478dde1bc457d80470de64d5c563402b805601bc0a582f91ec2364c6b7845f013a045c9e68f61073a1b4424286af246e222c9638aa70b9d045e6c98f6108be1abc7c783a30dee3fb204ecd931ec2117c086802b00de052c04e86d1090a1abc183838f279a261a015c06f1ae61214086802b04060c1c08b8b5f0bdd045e04e802b090a043410183070d5e1b440a5806f022e0b340c0402b8056144417c84851b5612c407b820b8e02324a101c02b1b263d8422f851100de052c17c848513c64f6c7c1833117862ef401b93970e02237402c82bb1296087a015c511021a12145d3863718e629ec1b7802a822f02144e786f90d5100ae17c8c8102961b4424284ad09d2382c198845f272e4f3424286af005637ea037c14b00de255408b810d0a221d9208bc203090a1b446d6850d1602045c9484203829601bc4aa858f090a0bea037c5110dee228c34e8ded00de1bc40a5809d002e121435784b115f6011c101820b134a0a8c1cf85711c15082e912875a84071bdc7c7414b85f2052ca1b8a1282970d7c1348701178503be38081a519010276077826904d602740a58089006e0ce47b0414b81de18ac0a5409d81ee18ac17c94371ec203bc04e86a5090a32bc31584eb04060da42128d4d040b3b2c98442039ec218ac07786a5090a027465784eb0c3611840108dab1c92143c1d1810fa7964c2204ec0ef04d209ac17c862b013a320401b8f7b1379027607786a5021e080c71f809c840726f4077826904d6043c3778b43034906e613b816681df06e437789550b16166431586d105f21214357810d137a144410180ef06d2500c640889883731b4408786ef12aa03c42cb858b0b3218ac37782f9090a1abc3348c811779043e17c8d6e81df145407741058c5e4c22077c491021e397c0778311006206e4166820481df09ac635402b806600ac01880ef177a082c17f925306f60414180813104e90c06248826b0062005c6e382fa820b00740158031020a01bc6b442ff85fe04a410242ff821e00ac018801d060a09ac9d48c6a84170b341054275806600743f48a9e84170614105827485f7037c9d5427584d6043c019801d006200ac5de86d113424eac1cb87e8841709ac018802b0066124400e80170a2a0e3409786ad0eb6037c13a41058d5a082c2d6810485eb16349ef42d786d60d6c4c286ad072e16240fa848e80bf017c02883e4854b4c042708cd4853b0544928429b831206345588a6911262a6213dcc391f0d091e0c6834f04f61e943d388390c7d08d60c682a483d3212498882d6801f06b412b86c30afe06344638833107a1eac417878905360a742e383d903d205ac11a8641048e003a175c1ad057e000216ac5f716f90ac62798c50855b332438a8cba85573b9c9658326854f1c54526425b869a169210dc71502cd049624f812504c60a2c72a821a8137154c3a9836d0c6603dc04d421b9eee13e438b871113f2057468641258e2213ec38887170e3213bc0928d2d1a19049636a932b1be61c641478167002e049407083fd030a09fc3d28839055e396438b84ef15fe00a410d825b1caa057212dca4724be335a10dca4d24be3372092cdf3051e13bc15787190dae059c0148259043614d48f9875314f624341a2812504b5086e38c802904360a9c147871107fa13ec2ec81a0854f0a3c38c816704b21c5c2778db90daa1acc65f8a4d1a0a337455b8fb3180207da10dc7190e221c5c68682f90e2218c4128821b09f63ecc19e42a583122a82147c005093d096e4288c0a84834cfc014423d8e362e0a110c1ad044108ee02f89408473005c2f48b84846700b400d819e845f1c5401442258afe23f40c685ed1cd908864778000842f3ed411642138d8e1b8c2898780814b18b452580a5012903b617580ec841b136c91540bd817a381a101c591063107fe2f587e083f323d452841f78926182a003c2d3000d07d62ca8c3083770b346c441a98eee27d20d3c32114b906663528c6482f7067444d41538c4a08f207dc2cd23a1029e37786f102a64f9204ac62d012a292c07d8361014d05d698e8b9e82df3104039416d8e22)) (q (ReplayFast.packedGroup 6 0x2e343738af90d9231645c48b7316fe220c5b1403b8042005c15e88df171a1b9c57c8b890d2e1b2462c8b7322322dfc5b1834513d100e615e8411084100866678cf5004231646104021804200e467a86050076233443287a1009e33942f98b27031a4ce409c8bde809f00e467a8605004200ec46688650f42013c02981850be622845934053807233d4302802100760a1c1168053164d013e01d803919ea181401085f3164e013c1168053948a19fc6ce8c82809f17cc5938b95007233d430280210076233443287a1030a4ce46f98bde807700e467a801705862e5201cd3af00420eac675803919ca00ec5ca801705a233847158cb703fe0e0c62b804b0a3a122414b404b87061b04010825b190500ee01c8ce519d617cc593803b10823b2430a8cb6807333ac1d5803919e618b485b8615289e2e5465b85130fad00e638d8ce08043008467a850319c100862778af6803f439c543820121bd006e08e8d7c8027489448a804f2376408c00991d30036470c00f813523a1007e029811b20d9006e00991d3244a013c00e89150cda04d48dd902323a212747ec8e2d023641b447d87611bca4b044b690b502a2017429191c9083a0cb422783f68027489402789150042007400d866d0026408c8dd8fd902b204d408d90b523a241b40a7815112c2148c2b691c9083a007c8e183af098a220200fc1350dda046c22f9397016e012c9d2830f05262baa009c07d244a013c81189152376104487980390042006c00f81230026470c1d084dd099e4e5c2e7906d23a2328c0258065018e127444f8a330002287c3aa8173068e1c72091c45f2386004e8e6807d122a46ec1958069244a013c811841121e600e43368fd9083e25341d6874100261f248e8835302463de40c380c70e45035685b88df05f205ac15589b102be05ac10382f911be42dc15580010dce1a5c3648af716be092c107833501aa316410587db04260dc2105c1d31e59081e17c88df216e0aac0e3416b826a2bda0afcaf7023e01f48368065216e2bdc46f82f9025604d48118f2b018e0aac00089b1063e46c40af82311a6e05ac50192e108864bcc06091cc8407178c13f41fb8e3201d20dfc4530459069600b8b5d057e2b9a0c1c5e50471057e74081f2811f0a840af8d4f1b6e22a445788911c7e267c4a9808f1165057e07c836702be06540ce851b0571057e4c4846c82a7392c9e58248829317b498d40ff861a338a02ac055013d025640e8afd141a2c945738e0114dd024e37786950d3a1c347a782af0bba18f43c1408396163a945924081850e06540ce8007105501f603e871100fa1c644df407f8312192203ec0810126060c57b8e8500fa1c544d1407d95ee14740af851f05b2185403f807d01fe20943bd8149010625646c2888481072bdc28e80950ab211fc30a8af70a3e147407f88250ef6207c408880509de01fc041807d233636141a2815313564a0438a893882a7274443f8a071119052607f881f1022230445c88bd0ab2086446f89aa81ff01fc0418d6d242e2562049c08100fe020c4dc89950c2a260423f80931d8a059c0af852d2732209401487b71261024e30a898108fe01fc0418ec50a5a059c41287b7126200a44df826711ce024c30a898081271afc3808af709de01fc041847f0abe14bc40f88051022147c28e84c9124e01cc1c19257187e26ac1a289d1134d020603f807d03062bdc0408ec50126059c30a851f0a3a2604493807302be4e642a888891286361440d8cee8127020476280930e2a2252049c2f102be4e64a1b8551037e024c04ac71512ed024e57b84ef00fe01f40738d850eea20142528def0a3e185407f893e81032bdc7428081029202040498095037e059a04ac07f00fa24c43da87791b0a1c4c44a409395ee024c38d8081812a22c457b851f16be19440d290b70c4a01f404093cb289e26ac0a980a1040607ec7d4420380fa02047e141fb8b8237aa0d2c9111b29025657b88b11d0a01fc041807d010206940b389bf005226b444489310f661ed442387790c3235146c289ab134e01cc3e98e75216e02520d2c1a50e2a246a0dfc71511a5069657b807f00fa1c54469889512621ed43bc851d1b0a25da0c1c9f30e2a26e20c0c01704c502ee4d48aaf0175052e53e810f8e321c44131829f002e27040878d091cb620e4435818102960a3c2fe8cc283031c643888263053e043c6848e5b107a1ea42c086d52612005c0fd859d02ce06849bd85f107fa00a40738aa91a51052e16382de821f1c64388818b1382098c14f8017027200a40878d030d6a392c41e88390f5221ac99c86e102ce0b1c16f800518f5043e36a810e822f098c14540ef862202da04ec72f000101be16a8b86808f09040b3403786622a3a01acd1b15cd00b638a8b48801f14345d382f9090a003c45d8e490f7e3fac380802d006a00dc51e80470b9e081c380806f268a3cda037c2f90c22087a023c70105f20e3c17a86b919fe087a01bc50d15ee0944984403589d635e41f2811525b500b60078ba70f7e00b401a8036805b003c17c84851d2622ec7f5802d0b9e003c286838f07c500b60168e3f01dd00de31585990505003e007862b008e2e9c17c86af1abe00dc6748868806f2e9c6af8005001e0d641b384851d26153c8c2862b034a05f4141400f8a1a2e9c0078af718664c22007c2f90056) (q (ReplayFast.packedGroup 6 0x1441ed83df23763cac196841901824382028c051002e16ec1ee8f2b075601242eb80010522071487989b122e22c847c68fd90efa18d2028c6eb002e01040248b35013247248e685d707220e542c486cf194644648dd83ed083201444a9898528420aca024c041002e38bc2c486cf0bba46e442781b500c20e442c485dd166a1ab43138e3f0f3203f402482cb09d501868e68391166a026403b83db07ba018203bd1c9166a46ec20c924b11be31a2030c5890bba38bc35686eb07da0dac0308049119601ae06c8d5680c3492c4f040418082336c0304041808216240df801703ea2d848e1806f01ae01a600b872f1e5616bc8e680692392117430940698182111c0318069075616ec00b9411065e1f443ea92dd1bca1cfc91e806b17660aa40439171236201dc85a406b86ce005c71785890d5a1b3c184808111960cdc04285231fb20fdc03580910179020600b8291018a036406e906d0fca42d2037c58903ea2cd435686cf0c4e38fc07e816517660c2c141404180c6018400b8b35072a0e442eb91cd008204943138e3f0cb22ecc9df93a280830eac2ce801723a20f6c1ef8bd323763cac20780410182472438b84de80c316240df8b3507561674367801723ae17748dc884f0e5e0e541c88f2b239a112c03091d107b62f4c8dd840f0082492c3f391c880c31ab4277812507da189c71f879906d62ecc18584ea80bf2724146403b869e063400e82470d0a1a1c2d392ef094500e693481430c4100b60738f9704f9007600e930900763b1400e8b46804b0bc4447898305cd0076016800d18b200b417b8017057a007447780c9036202d200ec01700c225e401c82c3005a0bdc00682bd00de36642ef8249003a00b401c82c300de0af438782f7002e01844bc8d9900be06b40568081030a001c0a7863908c60092056c02d00720af45f483a9024e076c77682951d59020604087010ce9017e15e800705ee003400b81130222047c5f48d310726017a037c31f00dd009636181ad26c217b408480ad215241648ae915901960092056c5ed0815020e5fb8c23081d020600b802d0072020c12780b505ee1ac415e80810e0e1a846d28113024e0402040c017005a020c12780b504a200740568d21010102d644e81b702fe28b2056c0830c5e005c0308979005a003401c82c3126e001c00e814f063e001415e808118ea02b41c9845908be04442a48191053102b61f3813507c5020e01682f7057a0c9c037c01700c225e42358a910cf5018600e802d000a003415e86f3144e1e44447806f00c2108c6908e5702561bf2037cb5f001a22b43808a2701ea0af43c882610de6001417b86b1002e34840d1925102fa319429c8c230d52395c037831f0cf2049c4ef406f8a2a04bc369839507cd00b615e806f11be00b2037c039007600741618017057a01bc4828b3704922d7c2f681ad0342072405c90d10e060aaa037c017057a01bc7739203037a4b2c05680b50cee3662040c2bd038e070401c831f02360a4c0ee83a880df00e401d801d05860af45af81a100de14a40e48249202e4e6a037cb5f034205ac0e3401d80de003400e82bd01022be4066408180de003401c82c300762d24037800d0076086a037c03b18b223dc15e8b5f0c5a005c17b800713ea05ec9b840398072034c00b8dba8073316400680390076005c566895718b22b7a01dc2c5007500e600b80390daa00ec03785f315c101be01c86d5007601bc1d58017057a003457b816715ba145c28e808111be2b4456780cd15b2220c56b403981a60eac006803880df0eac037800d0e36031a037c6d500760eac38d800d02cd00ee01d8c59057e09cc00b82bd00de185457c8081019a020c5d28b7d16d22e1c0c68168819b237c31686e716be1a6434b9163223203f494d8d69033e0ddc6ad80270aa2185c1ff935280df01bc15f8017019a020e38a806f84e601bc040cc59003901be15f80170c2a316457c8073174201bc53990cd03120afc00b8b6517022bdc27782bd11be2e64544808116d6009c9908b4d142102062fa86bd069233bc93188070e121f7c42281cf0b9501be15f80170e262d7c5ce403b802e0afc139806e803b007457b811d003a2bdc00b806f003a2bdc01cc719018d00b647b82c501010076277802d0bb600ec5af80390a52038c59b8a6f0bfe00742888b0b069a4bf4977808281c700b42ed80390103005c15f806f9936011200ec0170bb601145af81c9034200740c185591ad500e600e8017057a185446f8913007207f415f8080807700b400b82bd0b9200ec30a851d11be244c01c82db03fa1dbc0f882bf0e2601ba01cc01700724b0c965813503a900ee07185db01a500b600b803b0a2e255c022802d057e005c64d402d8076145c4ab8017005900ee4ab81230076034a091c03b023b005c15f82c3005b00b402240e3857e2d12063c01701c62e7a01dc01d002e0af446f8913007600e40f881fd05d60206578855b0abe2e0201cc08103a2070c01c9110810345740ee81e7219e104477c403b857a1b9c34b88df002e4b0c80f82aa803b00ec15f801d02ce019638a802080bb1c6c591401d80760b0c02e4007803a001a02ec00d18b228a2029c6a70d36065a027c713004100ee01d801717221c6c5c4403b802e238c01d8b93058a098c5698b8b0102003201dc01700762e2c01082bd11be) (ReplayFast.packedGroup 6 0x3261b185530a3612c434f82f90ead029e08280151535029612f8aaf13520b1c23293a28113029431485310a360d8c04492fb07d9022600a80a50c523ecc07880f706c6154c21b84010a62146c25886a301121a643538785174e029c2b5812d022a03bc15a40a7802a1a7c108860e814b005428d83630192032c2a984b10d4e1a8c34f86991f661efc05280cd0366135c95980a6819b12240788bbd110e3a32052c0cb019a146c04d80c9002e2e9c46d85ef059a02e409280a4819b146c69640cb8a360d8c2a98fb3174e18dc06581270ad5032e00a83630a361efc2a98637087e0d7425886a70d461a7c34c81b309ae10da04dc4b9013501a61b68c73017a496c3c58068811b358c04684ed033d0196669801380ca003405e8013055e01d636a871911ee05bc53e404f8aa20082021c7110bf61b82009c11716be18b4032800d184e010c2c48c5d14960abc1198d69145605e41d3870d0fda362c33a85d3002a1c3405e867d00262db44244043822e18b45da8b5f001a02f412982331ad20144265804308221a8c2d68a550ce6002c0b14043822e18b45af800d04a601445da84cb055e06145d58065017a16c41d3870d0cfa090c02780250086140c01480750e222e8455d815b1a11013e00a806506360c5c02784a923a101460cd8b14809f019408b80bd09de01440274065801a255a028c0bd09de01442088216809f29e470683bb07a63c82025c34d017900860658021019a0b3c62c8af90c2a02f4027804b02cd013e57c8c59017a008457b84ef04ce005c0278065147e01cc66e802900de173466b405d869e288c251402180420344514404b961e0174581806f11be2c7458f834d13d2012a068c06515f2185462c80bd019a059c51f8b8900e632ac12b80e70562202c3d4801d04f103360068c590197008451440c981f23eca04bc62d1212378c1b28a8d0b16025c52b40218e22008204ec08f0019006e0068a4b18ba2d7c94c4015802a04cc0654015803a032c06480cd002a0f7c6318e2d0192381406586ad0d1e1a2c35585ef0bc207643978dc4802b38b40648e05019638a400d8015039a02746e2401b819638b406486ad0d561bec00d867d0bdd033671680bd019a387c1db8e24819b02f40668e1d07863892066c0cb0d5a1abc4f340cb8196034406981e50199034606480cb1ba6034470a40d39a7203446aa40cd839637a2065c0d3019635540eb80cd1b99034e06580c91c29032e06486ad0dfe1bec35880cb0192034c69f81df1b81034e0f280c90d5a1bfc37d86b103b2032c69a40d18192074c0e68d3e819b032435686ff0df61ac4065c17917fe068200ac6ad0d561abc358801513ca06345868cc481930074064401b89761a4418385150242045400d40c9981e0c9435686b104a206843558dc5018f01840e440bd985e4ebc05e8c2f018e01bc77f40c7801a031c10d8af4818f302c0c68c0b185e00740a48225107a1ea499c80c90e2a031c5b440c9985e00a41338b64818f099c29b40c58b760aac17540c1803a4dec3cf931505dd02f661e8715184902260448bd880a3140402840b9834203aa05bc719037102d690292110a4a430a056c167267200a2009c0130f0102560708094814f0d8c21c40a5802e03ea04cd29b1ad2053c48340958e32011a037c2d901a22bdc08f8af918b2003416c86e70c5a033485b8615012a513c1bf806f15ee0c7c00e82130131027e3ad831b014d02664e18da0812b02943cb40879b3a1482040cdbb079501f600e927080ef059c6838ab9028200a202bc36100ad01be20889150b7101ae2c7872080d319cc0988ec2808707ec3f1804280c31c4406d40518a0601ca024c6d52612012438c87110daa27045af8abb029630ec02884ef059a01840318c1080c30b3416f8963042d014636a8719053e005c3888b5f1576052c61d8df300861b8435a8d03279e4cac0f682cd22e1012638c829f002e1c4466189c10d6e1b8463d84fb02ba29f467e810f16be2aea021c7190051010603e82288037006c714403f98d22a4c0f68bc4803f007c0208023007e06d40218395016d010e2c480d6807f162400f911917a616c4367900f0bba0e54a10865f046e1e3a00fc03f00820dac36786ad0b1207d400b801f191e1d6c2d78ccb264604dc1ad804100460dac4c286cf0d5a162401f81f5003e005c647875b0b5e332c0f18b35059100fe00b86cf003e323c3ad835b0082008c1b5898506121624356839507b601ac465803f109e2a44159401f8082008c2c486ad0d9e328c9158b5906b61bd4530801f07b60f74035860f1195007e0208023194648ac37a82d706b61ab42c48b5914c2261438192b1287e243c27f88df22c60a7c59a86cf002e07d48dc88cb061603740f18b6f249250b404f8095003e280411f8aad24be2a0a00fc017063e007c0c88fd680832cd42c486ad0d9e005c717804100a207d4030804922c6237c651922b16b213fc487943f06b61c0c02188cb130a298406e9323092a4924811809f16de02549ea8d5c809316240288b610e5e018400b91c303ea012403483e680c301bc028c07d0092005c71785890d5a1b3c2dd829107220e5c2eb80011e92019c02886271c7e4ac409e80fd041a064c4928a61239a3cac0818b1522e2030429e854304563e348e984832169014600b8b35013247248e683ab0b3a)))) (q (q (ReplayFast.packedGroup 6 0x5d46a084e7019e12a44de409580be154c01580951c32510c4de40959f26037461d8095031e23da06ec02b2545025602f8553005605b438280dd05d2005c04a8c4281bb005c0a182cd2125017e46d930901ba06ec2e8802b1f5614447b08345006e046c47b805f2545037661d85d101c200ac00b88bb068a218408e88f701ba4a8a02fcc3b002e063c38a80cb016e2ddc801806908a90056368802b090a097c006923b0a1a392437b801500bd0706171932a837f061c9314069a7964caa024c04901ce01a201fc3f1007d043e6db810e837b089405141b9890a3134455407180e22b1404881f6812b01d40488094836f3a840d7901a80cb01940738046836b3d8c61b8ed081f705b407d4137826e088a06ec0dd1cce10520d9c19d03322e8a0d8c579015a1564059416f82e22f6207bc0f71a5103b60d88e3f0c5a162c07e85b106b609b458a816f01d906c60068b5f0c5a162c2d880fd22c62c540cf8171183205b405340bd875a02f20d7c3b3017906b61dc80bc83570ef405e41a9878a02f20d2c3c90179068e1e680bc833b17d405e41998bfe02f20cbc3c7017906561e780bc83230f4c05e4187870602f20c1c4fd01790606291855482ff148c2b841798a46104a0bac523252500862a5802082e715340104171880a00820b7c409004105360a6802082db153c010416b891a00820b4c6f10041030e00e82468083030c0204165803a21d203ec6c300f9011600b804482c700740f54161803a4dea047c72b011d057e2b98e3d0ae10106225804082bb2c6c4c6415b801a07820abc00d04c228b444783f30bbe26720a9c047182210ea0a8c34b0179052e0f480bc816302c405e4149a682443c2d3880b0d0a4db207ac41707de0fc40108cd101e9051e23380bc807703cc032803b0131051632a867a8283195433a400b8e2a002a09ec715014504e60a285532661045e2ab8451022d002e0058a5a81c7002c07140cb8016032a04ec00b013904de0058bfc80ef002c03b4133801624d2092c00b107502e600580b8807f002c01f408f8016023a091c00b02a5048600582a4823f002c0ba40458016011208ec00b0491046e00583e88233002c4bd411780160642088c00b2419043e00588ce8213002c5c2410580162dea080c00b159103ce0058c70816f002c5fd40b380163352056c00b1a1d028e0058bb08133002c654409580162f1203ac00b150501a60058bc880cb002c5a44061801629da024c00b1435011e0058a668087121c010400b80c2002c0288cd2806704542e24027806605ec69040259352041c9218cf0803f009c346401389b2039c4fb400b801637cc36a833b004a004c00f800b009221943d08061003a010c04a81568087004c03080690131007e388801f004a002c02488650f42018400e8043045a061405640438042002c02488650f5e1e840098061003a1d4c6ce877f01c20614023827f016500960028012803f37cc005c6d5067601840098065006a08b400f8367004a07cc6699119005e028c0058456805f0d9c88c805b01e605c2012c061002601941b387bf05e201840098065006a08b41b3802519a618b488c8c270332040a012c2f100c2004c0328035045a0d9c05b8195035209842458c65193d007e030801300ca1b54a02930880271c4436a930900c200942c4801f0c5a004c5258345005e319c3038858805f0abc00e86d5024a010c43287191a52200c92a8cc2804b009400f80610daa0cec36a810126110096012801f00c208b49618cd316be1c64014816d055e1b5442b8dbb0eda4caa012c6d506761b54984801f00c218b4080822d004a0c7c1bf401f8daa4c2403082af003a18b45af8075001a0a1c17b82c7020e007c0318e2f11e237cc0928da723a2001c6998119012e05ec7298555005e15a40d7407580c22d7c157801d020a025c03a4105809221943d0801d045a06146f980ad8e3202b2081cd690d2e028c1eb870505c101a601a84871b6218cc1b6854f003a28d403440618daa018461d4101812e004a05bc19d050d02166de800280c30604030800504c60a7c0248865106a02141fe81850b461a143d080b681b715b4010406184c6036c0248865106a0a7c0428061185206141fe406180c2021424940db9ae201865af8060810b334c080806101b6021431b82510d0104066698263009221ac14f80610daa214c99540db99a6018431b82f9136502ce5078ae901662c62030c71104c6012443287a1002e16740a58139150a018406d933914e10186080806102962b0c31282630092219441a829f0b3a26a455781850646193c6f88ac080c3098c0248865106a0a7c2ce8e59030a26a4030410182961b7a07dc545004101d603a80bc81ef0d2405e40f5993a15b2075c64d2791038e148801d04420922044c62f011103760c7827e802b005411d40d9802a0f5206bc0151961034e00a8d1881a300547a540cd802a4c8a064c01517e1029e00a8dc2813700540a3408b802a48da044c0150e0d00d601a851915ed00d6082851b011200d404d8263187500d60538fb301f203847d78021174e03240b38a0d15ce2c5c01a80b3104a1dec0b0808b0a8e4c22064c0cd1f5e0d8c7d980c911d20fbc05380f90aa6146c258847901c200840d580d10a4e207c3d1827f1b3e0692068cfaf174e0642066c51b0135032e5a4825917f5) (q (ReplayFast.packedGroup 6 0x10608881ed045d00ce00e916d215645c48b791690a4a074c0b98f0107be248a003c00d16be00944fa802705ee3aec0048121030a0494099800701c624942ef8c3b1b320bf445681192796097499580eb2792160469487b10936210a012c18500120bdc0068b5f002e041c15b8027006604cc5d689bb256614cc61d9243004a05f4000830d05ca03bc0fc80670232177c995811d03da17b48b58fb9215626dc481857d012204fc02040338012041c07082b7001a2d7c0238073114e088c022847b1876490c01984a0808f4cc4004810701c20adc0068b5f0e2a040405980451bde30ec9218033900e20e4725811d014a177c49b8032808b00345af82b7004e0bdc0ae400b823e038c09e400996be002c00680070a2a0114004806312f10116006851516be002c05d887d008a2fa451682c1071e014a022cb5f001602ec43e800d0a2a001c17b8d21008a1a9c350869b050203441f64045801a0bdc5af8da524de05f405d8ebb1a42002c43e851503f2049c9958045072e0e4c6cc8083273a24dc03d404587d6003201cd31508fa050c01c81c0807b162c0b7403b8406224c0c480748043007499c804904fd007e03f81608037053c0104019830e132200ac05f002a3c7c0d691b4802b02f40d48f20802306dc80c400b808a003c379801126120bc41398d2900162e5c61d80c7007a0052005c045001e00440c0801b003e002c0088273008a003c0c0801b0e0234a400c8c3b018e005600a87a50f4e20e4404805d051100660b586f3002206ec178808104e6309c00c80df030a047400a82e70f3e0bf43d5807c803f09cc0078101008e007c079803b012230ec28a801914fe021200dc00f1a520114008800f03764c24040825725463e4c14480e7003a062455580f701861e946ba815318761fcc4228183003607bc08e80ed023e068c6fc932a808b004400786f303764c24178808104ae02240278055006e00ac998802d8306007471c402b84e6003c04b8c3b018e34a47c9802b029200b408e834509de440201bc25704e6229c0568bed00e6011435f847d1c6238e45ee87a50f3e20e40aa8727006e025c61d81230b024caa02ac273007b002c00f4037868a012c1818183032e069461d818902c6292c08f401f80ca0262008c8f7021e00443669309001a007c07f815680234c2447b810f001e0034008801f18764cac08e8df3007a0bcc3798d2925463e4c06785ed1c9620cc41e882f0f3600dc044828901220d3c62582090c1a01c201bc261145a1c0408e8c3b2546392c41e879b106620bc0678f931a520bcc1308df31b66348466c9249282a013c02a828918ea02441a780791f6218e401b401f85e60984379800f172e025c0c08019249205340bd401191ee0bcc06b811d001a01dc0088639187618949518f93019e392c41e879b00f20a2400f86790636223a03cd3810f7901de00780ed1f220602008c11d187615fc6f9803d0bda0044419882f00e316fc01bc11d023e32d409e4011819e168a007cecb00e230ec00781991d960cec0388011000a0682008c2051d9600140388c3b00ee3b2c002807116be00dc2888c3b001e004404782bd00f2022c2a9862f244204b43a480c90cf9023e00e90f281173b2c1444079828e31e40a8814702ce09ec45340379d9601c461d80370aa63b8c2888c730ba20d14070811b11ee4c2403b87150c5e029c2d480cb26a101de47b9309031e01665af92a2806f01c4007805902da14442e88fab241600dc8fb81ab024e3d6a02ccecb0512144490580591d9601c461d800f02a247ac19891f7035624547ad40598a220164038800f03710166038800f1d9630ec02c91eb02a20a2202cc071001e3b2c25793db06f240dc02c8fe51f260564a0a90c080e33b2c9848071137a14441b980770d9a003c038862d176a36a40b680930dee121404580e880ef01c46d4800f0c5a2ed41b9816d012616b41d38077015604ea03bc00f00e218b45da83731b5205b476591af01261bdc085808f00ee10349c8935280ef05b4a0a862d176a132c08e85ad074e06143828373093202bc91c8079032619f4928824303f200740ce807703364cac09c80b5036a03d40d591f0811f036404740938c5a31748b184cb0b1e1fc4973808fa47205fa038c0cd011e3b2c0788fab06c20274038866f032501c600780cd082203340478fab0b5e03e42428ecb001e1dfc04e8c2726920914288809301be04740ce80711d2a3f9c0ca8fe4813b0dfc765800f0efe023c7d580f9019a16bc053801d0b5a0e9c02d8011011a0d84288809f013a032408e84cb01620392066c2051b3a023c07c80110252049c62e862d0152513c213408f8226023a04ec011090a1b343f680cd01160a14138408f801e12ac3b284af0e0216c2018c031282a4942035c22f016d003e0078205013a023c6d6940d00d6377204ec2050a1a027427180dd1b521c040b6814102fd037604e84850a1a397c08a8cac819f062c951409d800a3b2c08e8011012b30ec47b802b837a1c541128c78802b007413f401191b6364c7b0845f00223eac0bf816c8023144400a8d931ec2117c0dd853f059a04343bf836706e60d84512801119f212bc0af4011802a0274368802b090a1bbc008808b033d017e8db8f25035e46f200ac05f01f2005202fcd730056068404a805f02da1b4424281bb1332) (ReplayFast.packedGroup 5 0xa2447b801d000601a2005c00500122d7c0d080c70015000e001904102c209640f687a52006007c423841d12790026003862d00022d7c62e9405001e056c9e58005149638642c480fd011a35a40cf8d8b0cea008c34c865516e200240d882dd002d00260b6801a800f0cec00380050002003c984801100124a6c119802f074a007401084ad026204bc00a4021800a001c9848001001208cc008802f00b635a452a800f074e052a004c007261200040078ddd0012021c7da4009a612001c0008ddd001e18b402b83a500220474a218137030e001495188f7031200247ce401780124cac7e0803f1fc10046002801104660092008c005000e4c24000862d002200841b38373184e458c958858f0a56489433e81c7034e005a012d309000e0004002862d002200846b48a2b0046014400bd309000e18b400880170cf9008e17880a7006205b200bc0010ea618b45da8005002e05b40544017a65600040078016804300043a9862d184e2ed40078c5b22322f4c06d81032656005e0bc81b105ba481c01f917e80230474000862d14720672006c04301f5001e9848007000a025408e4007800a2d7c00b800d059a001a006c00516be06840638001006a002e00b8b5f059a02840048f98800f115405c4005800a0002001c0ad18f203040144001800e04a40008e450006002c98480070c5e003402781690192251a006d309000223dc6948b5f000e0af40408257006e00b438a85e7005602ca005c2cd000d000e9848b5f0142002c0048002801700047224009a5463e4c0488288800f00049848b5f000e0684005930916be000400382330c5a002417880a71be60204062811d1e36339c33a400b800e00049848b5f1b7a00240c280210f3e4a8c69484d31f2600740059391001a00a401c8171116a24cc144400da61200045af8009000e06140108dbd1a52134c00e800b279e18b42c5839b023a0bac6bf8f9325461e7c94d823300761c5405980b701461b4401c810d250e394c069803d16aa0e645ab801080174a8c99580412019002600088f6800f000447b930916be001c0c492a2800f4c24003801d000234a42698ffb003a43cc011862f0256049c8788ed9038e07940c890df07d625a49ca4007803a00049848b5f254634a41448f9309a602444364001a6120b4c000800d16be26a44fa899304ca30ec12a80090242001c03682c0800f0bdc08e80e30bda04140848061031612d2000d30905a60094000808105ee009475d8b5f13ea003407185df1b3100065af92a305ee009475d801d0002002c00482f7004a3aec00685df0ae60074000800716be27d401388ad05ca4f2c99580830066))) (q (ReplayFast.packedGroup 4 0x2ebc5d480090aba0062009c01d22ce004a00ac003267e38c45ad400fa16e0002005c00f000a002c6598005001e1c6c005c00100de002a009c2eb14b1003e000800500de001c0078002802300340038c99000603145bc400f81ce4c2a005c2a700150016000801d18b218540068003000e004485b80d5000a003c0ce81b3055a294c648857b19ed00160008003003a185400280070312089c11a84d90026179c14d826714e9004e0018005000e004a008c001003a31640018199031a003e000800501aa0684879400d91be0002005c003000e329c0738a6480131aec35e82ac800700040018005001601bc9ae4003800200140b3800b05b2237c006800f16be0004025800915ee13bc002800324aa201c41c801514e215740084015809606644be401180022bdc277800514e229b435e81be801f00140b38007000a3582006cc590001002e0028b4680131854000400795f20002002cec50001000e38a8b1880034c2400380050002000c73b803515524f2c9958c3b033223dc0b2806a800700045af8007000a003c00480c70342002c00186f327964cac08b82890022003493e82dd008615cc00b801d0029005e34d86a5013602fa006c1770019005617885730caa0514173831b21dd004660283408007002c5af80050012031c61d8059000e) (q (ReplayFast.packedGroup 2 0x1c30a800d00062bdc27782eb055a00240398e431c61004e000800f0016003457b92c3259604d4095804c8023000430a806f0479002638d800100160014037800700121e9c4048def26150026000800f00160014037801d001a005417882ab0022000462c8615001a000c57b84ef1bde11ec400880d0026) (ReplayFast.packedGroup 1 0x82d900021854002800f0006001c0088b80800f0004001800f000a01bc00490f880070004009800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36237 : (runProg 6 (evenMask 217) (s36237,get4 s36237 0) p36237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h85 h96 h104 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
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
  have good : Claims4 f s36237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7091,(R u1 Z3 1)⟩,⟨Z1082,(R Z4935 u78 78),(R (R Z7835 u104 104) u116 116),Z1082⟩,⟨Z1900,Z5661,Z1900,Z1900⟩,⟨(R u20 Z2684 20),(R (R Z6488 u85 85) u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u78 78),(R Z7278 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1316,Z5231,Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z5766,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),(R Z6719 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4380,Z7545,(R Z514 u12 12)⟩,⟨Z1568,Z5373,Z1568,Z1568⟩,⟨Z2256,(R Z5845 u112 112),Z2256,Z2256⟩,⟨(R u126 Z3207 126),(R Z6819 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4595 u112 112),(R Z7686 u85 85),(R u65 Z853 65)⟩,⟨Z1765,(R Z5474 u112 112),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z6898,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,Z7134,(R u65 Z23 65)⟩,⟨Z1129,(R (R Z4995 u78 78) u112 112),Z1129,Z1129⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5686 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2770 u85 85),Z6544,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4227 u112 112),Z7326,(R (R Z297 u72 72) u78 78)⟩,⟨Z1372,Z5279,Z1372,Z1372⟩,⟨(R (R Z2159 u46 46) u58 58),Z5784,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6738,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4472,Z7584,(R u76 Z580 76)⟩,⟨(R u96 Z1643 96),Z5393,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2289 u112 112),(R Z5865 u127 127),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3319,Z6841,Z3319,Z3319⟩⟩,⟨⟨(R Z912 u84 84),(R Z4646 u127 127),(R Z7723 u104 104),(R Z912 u84 84)⟩,⟨Z1813,(R (R Z5493 u112 112) u127 127),Z1813,Z1813⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6228 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3564,Z6955,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z7185,(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5032 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1976 u104 104),Z5703,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R Z6596 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z341 7),Z4279,(R (R Z7390 u104 104) u116 116),(R u7 Z341 7)⟩,⟨Z1398,(R Z5306 u127 127),Z1398,Z1398⟩,⟨Z2196,(R Z5800 u112 112),Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z6767 u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z4524,(R Z7607 u104 104),Z605⟩,⟨(R u65 Z1704 65),Z5413,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2336,Z5988,Z2336,Z2336⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z4672 u112 112) u127 127),Z7751,(R u20 Z971 20)⟩,⟨Z1829,Z5534,Z1829,Z1829⟩,⟨Z2623,Z6358,Z2623,Z2623⟩,⟨Z3613,(R Z6979 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3839,(R Z7246 u116 116),Z88⟩,⟨(R u121 Z1268 121),(R (R Z5053 u78 78) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),(R (R Z5737 u112 112) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u127 127),(R (R Z6682 u104 104) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,Z4334,Z7513,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5326 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2235,(R (R Z5822 u112 112) u127 127),Z2235,Z2235⟩,⟨(R Z3095 u58 58),Z6803,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4562 u112 112),(R Z7633 u85 85),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z5444,Z1746,Z1746⟩,⟨Z2422,Z6040,Z2422,Z2422⟩,⟨Z3424,Z6880,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z987 20),Z4716,(R Z7796 u116 116),(R u20 Z987 20)⟩,⟨Z1859,(R Z5567 u112 112),Z1859,Z1859⟩,⟨(R Z2663 u116 116),Z6428,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3658,Z7024,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,Z7100,(R u1 Z9 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4946 u78 78),(R Z7843 u104 104),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1911,Z5666,Z1911,Z1911⟩,⟨Z2719,Z6500,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4095 u78 78) u112 112),(R Z7288 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1337,(R Z5251 u112 112),Z1337,Z1337⟩,⟨(R u121 Z2117 121),(R Z5770 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),Z4388,(R (R Z7559 u104 104) u116 116),(R u76 Z522 76)⟩,⟨(R Z1578 u32 32),Z5377,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2267 u12 12),(R (R Z5849 u112 112) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3219 64),(R Z6825 u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u20 Z875 20),Z4607,(R Z7692 u104 104),(R u20 Z875 20)⟩,⟨Z1788,(R Z5481 u112 112),Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z6168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,Z6907,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R Z7143 u116 116),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R (R Z5005 u78 78) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,(R Z5690 u112 112),Z1955,Z1955⟩,⟨(R u126 Z2806 126),Z6554,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R Z7330 u116 116),(R u7 Z316 7)⟩,⟨Z1378,(R Z5285 u112 112),Z1378,Z1378⟩,⟨Z2173,(R Z5788 u127 127),Z2173,Z2173⟩,⟨(R u121 Z2964 121),Z6745,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4490,Z7589,(R u80 (R u76 Z584 76) 80)⟩,⟨Z1659,(R Z5397 u112 112),Z1659,Z1659⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5870 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3324,Z6845,Z3324,Z3324⟩⟩,⟨⟨(R Z916 u84 84),(R Z4654 u112 112),Z7734,(R Z916 u84 84)⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6248 u85 85),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3570,(R Z6959 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z7206,(R u1 Z44 1)⟩,⟨(R Z1206 u32 32),(R (R Z5037 u78 78) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1986 7),(R Z5707 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2849,Z6628,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),Z4303,Z7491,(R u1 Z392 1)⟩,⟨(R u76 Z1423 76),(R Z5312 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2210,(R Z5810 u127 127),Z2210,Z2210⟩,⟨(R u121 Z3047 121),Z6773,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,Z4536,(R Z7613 u104 104),Z621⟩,⟨Z1723,(R Z5417 u127 127),Z1723,Z1723⟩,⟨Z2345,Z6002,Z2345,Z2345⟩,⟨Z3382,Z6865,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z975 20),Z4684,(R Z7757 u116 116),(R u20 Z975 20)⟩,⟨Z1833,Z5549,Z1833,Z1833⟩,⟨Z2637,Z6368,Z2637,Z2637⟩,⟨Z3635,(R Z6987 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7252 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),Z5194,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,Z5748,Z2042,Z2042⟩,⟨Z2885,(R Z6694 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R Z461 u12 12),(R Z4344 u112 112),Z7519,(R Z461 u12 12)⟩,⟨Z1496,(R Z5339 u127 127),Z1496,Z1496⟩,⟨Z2239,Z5829,Z2239,Z2239⟩,⟨(R Z3120 u128 128),Z6807,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4568,(R Z7646 u85 85),(R u7 Z720 7)⟩,⟨Z1753,(R Z5453 u127 127),Z1753,Z1753⟩,⟨Z2427,Z6064,Z2427,Z2427⟩,⟨Z3430,Z6885,Z3430,Z3430⟩⟩,⟨⟨(R u20 Z992 20),Z4723,(R Z7808 u104 104),(R u20 Z992 20)⟩,⟨(R Z1868 u116 116),(R Z5576 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2668,(R Z6442 u116 116),Z2668,Z2668⟩,⟨Z3668,Z7040,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R (R Z7116 u85 85) u116 116),(R u1 Z15 1)⟩,⟨Z1119,(R (R Z4959 u78 78) u112 112),(R Z7849 u116 116),Z1119⟩,⟨Z1921,(R Z5671 u127 127),Z1921,Z1921⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6516 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4116 u78 78),Z7309,Z267⟩,⟨Z1341,(R Z5261 u112 112),Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z5774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z6727,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4404,(R Z7564 u116 116),(R Z545 u79 79)⟩,⟨(R u96 Z1584 96),(R Z5383 u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u76 Z2272 76),Z5854,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6831,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z895,(R Z4618 u127 127),(R Z7703 u116 116),Z895⟩,⟨Z1794,Z5485,Z1794,Z1794⟩,⟨(R u121 Z2544 121),Z6192,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6920 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7156 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R (R Z5014 u78 78) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z5695,Z1960,Z1960⟩,⟨(R u126 Z2813 126),Z6568,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4251 u127 127),Z7358,(R u71 Z328 71)⟩,⟨Z1388,(R Z5292 u112 112),Z1388,Z1388⟩,⟨Z2183,Z5792,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6755,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4503,Z7593,(R u76 Z588 76)⟩,⟨(R u65 Z1689 65),(R Z5401 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2322,Z5964,Z2322,Z2322⟩,⟨Z3341,(R Z6851 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z956,(R Z4663 u112 112),(R Z7739 u116 116),Z956⟩,⟨Z1821,(R Z5508 u127 127),Z1821,Z1821⟩,⟨(R Z2607 u116 116),Z6264,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3593,Z6963,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7221,(R u65 Z64 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z5041 u78 78) u112 112) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1993 7),(R Z5718 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,(R Z6648 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u127 127),(R Z7499 u116 116),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),Z5318,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2222,Z5814,Z2222,Z2222⟩,⟨(R u121 Z3060 121),(R Z6777 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4546,(R Z7621 u116 116),(R (R Z647 u78 78) u79 79)⟩,⟨Z1734,Z5423,Z1734,Z1734⟩,⟨(R u126 Z2382 126),Z6016,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z6869 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z979 20),Z4700,(R Z7764 u116 116),(R u20 Z979 20)⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨Z2655,(R Z6404 u85 85),Z2655,Z2655⟩,⟨Z3644,Z6993,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,Z7259,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1282,(R Z5207 u127 127),Z1282,Z1282⟩,⟨Z2052,(R Z5752 u127 127),Z2052,Z2052⟩,⟨Z2897,(R Z6704 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z470 76),Z4354,Z7527,(R u76 Z470 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5359,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2243,Z5835,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6811,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z811,Z4582,(R (R Z7650 u85 85) u116 116),Z811⟩,⟨Z1757,(R Z5463 u127 127),Z1757,Z1757⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6084 u104 104),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3447,Z6890,Z3447,Z3447⟩⟩,⟨⟨Z1041,(R Z4730 u127 127),(R Z7821 u116 116),Z1041⟩,⟨Z1879,(R Z5580 u127 127),Z1879,Z1879⟩,⟨Z2674,(R Z6456 u85 85),Z2674,Z2674⟩,⟨Z3674,Z7044,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7129,(R u65 Z19 65)⟩,⟨(R Z1125 u85 85),(R (R Z4972 u78 78) u112 112),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1925,Z5678,Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z6532,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,Z4191,(R Z7320 u85 85),Z292⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6734,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4416,(R Z7569 u85 85),(R u76 Z576 76)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5389 u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2282,Z5860,Z2282,Z2282⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6836,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z908,Z4635,(R Z7713 u104 104),Z908⟩,⟨Z1802,(R Z5489 u112 112),Z1802,Z1802⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,Z6949,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z7167,Z35⟩,⟨(R u71 Z1163 71),(R (R Z5022 u78 78) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u104 104),Z5699,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2825,(R Z6584 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4267,Z7367,(R u7 Z335 7)⟩,⟨Z1392,(R Z5296 u112 112),Z1392,Z1392⟩,⟨Z2188,(R Z5796 u112 112),Z2188,Z2188⟩,⟨(R u57 Z3022 57),(R Z6759 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4511 u127 127),Z7599,(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z5407 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2328,Z5978,Z2328,Z2328⟩,⟨Z3355,Z6856,Z3355,Z3355⟩⟩,⟨⟨(R Z966 u84 84),(R Z4667 u112 112),Z7744,(R Z966 u84 84)⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R Z2612 u116 116),Z6284,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3608,(R Z6972 u85 85),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7225 u116 116),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R Z5048 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z5732 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z6664,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z428 65),Z4314,(R (R Z7507 u85 85) u104 104),(R u65 Z428 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5322,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2228,(R Z5818 u112 112),Z2228,Z2228⟩,⟨(R u64 Z3088 64),Z6796,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z657,Z4555,(R (R Z7625 u104 104) u116 116),Z657⟩,⟨Z1740,Z5427,Z1740,Z1740⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨Z3415,(R Z6874 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u20 Z983 20),(R Z4708 u127 127),(R Z7780 u116 116),(R u20 Z983 20)⟩,⟨Z1843,Z5562,Z1843,Z1843⟩,⟨Z2659,Z6412,Z2659,Z2659⟩,⟨Z3651,(R Z6999 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4056 u78 78),Z7266,(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5221 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R (R Z2928 u104 104) u128 128),Z6714,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),Z4364,Z7539,(R u76 Z482 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5366 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2248,(R Z5839 u112 112),Z2248,Z2248⟩,⟨(R u126 Z3199 126),Z6815,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4588 u127 127),(R (R Z7676 u85 85) u116 116),(R u65 Z840 65)⟩,⟨Z1761,Z5470,Z1761,Z1761⟩,⟨(R u64 Z2460 64),Z6120,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩,⟨⟨Z1049,(R Z4922 u78 78),Z7827,Z1049⟩,⟨Z1894,Z5584,Z1894,Z1894⟩,⟨(R u20 Z2679 20),(R Z6472 u85 85),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3689,Z7084,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7092,(R u1 Z5 1)⟩,⟨Z1088,(R (R Z4936 u78 78) u127 127),(R Z7836 u104 104),Z1088⟩,⟨Z1902,(R Z5662 u127 127),Z1902,Z1902⟩,⟨(R u20 Z2685 20),(R Z6492 u85 85),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4086 u78 78),(R Z7281 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1319,Z5233,Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R Z5767 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z6720,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4382,Z7553,(R Z515 u12 12)⟩,⟨Z1569,Z5374,Z1569,Z1569⟩,⟨Z2259,(R (R Z5846 u112 112) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3208 126),(R Z6820 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z859 u85 85),(R Z4596 u112 112),Z7689,(R Z859 u85 85)⟩,⟨Z1773,Z5478,Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z6144,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z6899 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7135 u116 116),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),(R Z4996 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5687 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2771 u85 85),Z6548,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4228 u112 112),(R Z7327 u104 104),(R u7 Z302 7)⟩,⟨Z1373,Z5281,Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5785 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4478,(R Z7586 u116 116),(R u76 Z581 76)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5394,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3321,Z6842,Z3321,Z3321⟩⟩,⟨⟨(R Z913 u84 84),(R Z4647 u127 127),(R (R Z7725 u104 104) u116 116),(R Z913 u84 84)⟩,⟨Z1814,Z5494,Z1814,Z1814⟩,⟨(R (R Z2582 u54 54) u58 58),Z6232,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3566,Z6956,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R Z7186 u116 116),(R u1 Z40 1)⟩,⟨Z1182,(R Z5033 u78 78),Z1182,Z1182⟩,⟨Z1977,(R Z5704 u127 127),Z1977,Z1977⟩,⟨Z2836,Z6600,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4291,(R Z7393 u116 116),(R u7 Z344 7)⟩,⟨(R u20 Z1403 20),(R Z5309 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2197,(R (R Z5801 u112 112) u127 127),Z2197,Z2197⟩,⟨(R u57 Z3033 57),Z6769,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R Z4527 u112 112),Z7608,Z609⟩,⟨Z1706,(R Z5414 u127 127),Z1706,Z1706⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨Z3376,(R Z6861 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u20 Z972 20),Z4676,(R Z7752 u116 116),(R u20 Z972 20)⟩,⟨Z1830,Z5539,Z1830,Z1830⟩,⟨Z2632,Z6360,Z2632,Z2632⟩,⟨Z3620,(R (R Z6980 u85 85) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7249,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5054 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z5741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),(R (R Z6684 u104 104) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z446,Z4340,Z7515,Z446⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5333 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2236,Z5826,Z2236,Z2236⟩,⟨Z3107,(R Z6804 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4563 u112 112),(R Z7639 u85 85),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1749,Z5446,Z1749,Z1749⟩,⟨Z2423,Z6048,Z2423,Z2423⟩,⟨Z3425,(R Z6881 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z988 20),(R Z4718 u127 127),(R Z7798 u104 104),(R u20 Z988 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5570 u112 112),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2664 u116 116),(R Z6432 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3661,(R Z7028 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7101,(R u1 Z12 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4947 u78 78),(R (R Z7844 u104 104) u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1914,Z5667,Z1914,Z1914⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4096 u78 78) u112 112),(R Z7290 u116 116),Z247⟩,⟨Z1338,Z5253,Z1338,Z1338⟩,⟨(R u121 Z2119 121),(R Z5771 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),Z6724,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4390,Z7561,(R u76 Z523 76)⟩,⟨Z1579,Z5380,Z1579,Z1579⟩,⟨(R Z2268 u12 12),(R Z5850 u112 112),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 Z3220 64),(R Z6826 u85 85),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u20 Z877 20),Z4610,Z7693,(R u20 Z877 20)⟩,⟨Z1790,Z5482,Z1790,Z1790⟩,⟨(R u121 Z2538 121),Z6172,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z6915 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7148,(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R Z5010 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R Z5691 u112 112),Z1956,Z1956⟩,⟨(R u126 Z2807 126),Z6560,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4239,(R Z7333 u85 85),(R u7 Z317 7)⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨Z2175,(R Z5789 u112 112),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6748,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4492,Z7590,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5398 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5871 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,(R Z6846 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z917,(R Z4655 u112 112),Z7735,Z917⟩,⟨Z1818,(R Z5502 u127 127),Z1818,Z1818⟩,⟨Z2593,Z6252,Z2593,Z2593⟩,⟨Z3572,Z6960,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,Z7217,(R u1 Z45 1)⟩,⟨(R u96 Z1210 96),(R (R Z5038 u78 78) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1987 7),(R Z5710 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z6632,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),Z4304,Z7492,(R u1 Z398 1)⟩,⟨Z1424,Z5313,Z1424,Z1424⟩,⟨Z2215,Z5811,Z2215,Z2215⟩,⟨(R u121 Z3048 121),(R Z6774 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,Z4539,Z7614,Z625⟩,⟨Z1724,Z5419,Z1724,Z1724⟩,⟨Z2346,Z6004,Z2346,Z2346⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z976 20),Z4688,(R Z7759 u104 104),(R u20 Z976 20)⟩,⟨Z1834,(R Z5550 u127 127),Z1834,Z1834⟩,⟨Z2638,(R Z6384 u104 104),Z2638,Z2638⟩,⟨Z3637,Z6988,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,Z7254,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5201 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z5749 u127 127),Z2044,Z2044⟩,⟨(R u64 Z2886 64),(R Z6696 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4348,(R Z7520 u116 116),(R Z462 u12 12)⟩,⟨(R Z1497 u85 85),Z5353,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2240,(R Z5831 u127 127),Z2240,Z2240⟩,⟨(R Z3121 u116 116),Z6808,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4575,(R (R Z7647 u85 85) u104 104),(R u7 Z722 7)⟩,⟨Z1754,(R Z5457 u112 112),Z1754,Z1754⟩,⟨Z2438,Z6068,Z2438,Z2438⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z994 20),Z4724,(R (R Z7810 u104 104) u116 116),(R u20 Z994 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5577,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2669,(R Z6444 u116 116),Z2669,Z2669⟩,⟨Z3670,(R Z7041 u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z7118,(R u1 Z16 1)⟩,⟨Z1121,(R Z4961 u78 78),(R Z7851 u116 116),Z1121⟩,⟨Z1922,Z5672,Z1922,Z1922⟩,⟨(R (R Z2741 u54 54) u61 61),Z6524,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4118 u78 78) u127 127),Z7310,Z268⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨(R u121 Z2126 121),Z5776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6728,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4408,(R Z7566 u116 116),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1590,Z5386,Z1590,Z1590⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6833,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z897,(R Z4620 u127 127),Z7705,Z897⟩,⟨Z1796,Z5486,Z1796,Z1796⟩,⟨(R u121 Z2547 121),Z6196,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,Z6921,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7158 u104 104),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5015 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z5696,Z1968,Z1968⟩,⟨(R u126 Z2815 126),Z6572,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4252 u127 127),Z7359,(R u71 Z329 71)⟩,⟨Z1389,(R Z5293 u112 112),Z1389,Z1389⟩,⟨Z2185,Z5793,Z2185,Z2185⟩,⟨(R u57 Z3019 57),Z6756,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4504,Z7594,(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5402 u112 112) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2323,Z5968,Z2323,Z2323⟩,⟨Z3351,Z6852,Z3351,Z3351⟩⟩,⟨⟨Z958,(R Z4664 u112 112),Z7740,Z958⟩,⟨Z1822,Z5521,Z1822,Z1822⟩,⟨(R Z2608 u116 116),Z6268,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3594,Z6964,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,(R Z7222 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5042 u78 78),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u7 Z1995 7),(R Z5724 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z6652,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u127 127),Z7500,(R u65 Z422 65)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5319,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2223,(R Z5815 u127 127),Z2223,Z2223⟩,⟨(R Z3069 u127 127),Z6793,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4548,Z7622,(R (R Z649 u78 78) u79 79)⟩,⟨Z1735,(R Z5424 u112 112),Z1735,Z1735⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6870,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z980 20),Z4704,(R Z7766 u116 116),(R u20 Z980 20)⟩,⟨Z1838,(R Z5558 u127 127),Z1838,Z1838⟩,⟨Z2656,Z6406,Z2656,Z2656⟩,⟨Z3645,(R Z6996 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7262,Z141⟩,⟨Z1288,(R Z5215 u112 112),Z1288,Z1288⟩,⟨Z2053,(R Z5754 u112 112),Z2053,Z2053⟩,⟨(R u64 Z2898 64),Z6708,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z476,Z4355,(R Z7529 u116 116),Z476⟩,⟨(R u126 Z1533 126),Z5361,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2244,(R Z5836 u127 127),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6812,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4584,(R Z7656 u85 85),(R u1 Z814 1)⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6092,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3451,Z6891,Z3451,Z3451⟩⟩,⟨⟨Z1044,(R Z4731 u127 127),Z7822,Z1044⟩,⟨Z1885,Z5581,Z1885,Z1885⟩,⟨(R u20 Z2675 20),(R Z6460 u85 85),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3675,(R Z7051 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7130,(R u65 Z20 65)⟩,⟨(R Z1126 u85 85),(R Z4977 u78 78),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1928,(R Z5679 u127 127),Z1928,Z1928⟩,⟨Z2766,Z6536,Z2766,Z2766⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4200,Z7321,(R (R Z294 u72 72) u78 78)⟩,⟨Z1363,Z5272,Z1363,Z1363⟩,⟨Z2138,Z5781,Z2138,Z2138⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4419 u127 127),(R (R Z7576 u85 85) u116 116),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u96 Z1637 96),(R Z5390 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u76 Z2283 76),(R Z5861 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6837 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z909,Z4639,Z7714,Z909⟩,⟨Z1803,(R Z5490 u112 112),Z1803,Z1803⟩,⟨Z2556,(R Z6216 u104 104),Z2556,Z2556⟩,⟨Z3534,Z6950,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R Z7168 u116 116),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),(R Z5027 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u104 104),Z5700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2826,Z6588,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4271,(R Z7378 u104 104),(R u7 Z337 7)⟩,⟨Z1393,(R (R Z5297 u112 112) u127 127),Z1393,Z1393⟩,⟨Z2189,(R Z5797 u112 112),Z2189,Z2189⟩,⟨(R u57 Z3029 57),Z6760,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4512 u127 127),Z7602,(R u76 Z596 76)⟩,⟨(R u65 Z1700 65),Z5408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨(R Z967 u84 84),(R Z4668 u112 112),(R Z7746 u116 116),(R Z967 u84 84)⟩,⟨Z1826,Z5529,Z1826,Z1826⟩,⟨Z2613,(R Z6288 u116 116),Z2613,Z2613⟩,⟨Z3609,(R Z6975 u85 85),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7226,(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R Z5049 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),(R Z5733 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2872 u127 127),(R Z6668 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,(R Z7508 u85 85),(R u65 Z430 65)⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,⟨Z2232,(R Z5819 u112 112),Z2232,Z2232⟩,⟨(R u64 Z3089 64),Z6798,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4556,Z7627,(R (R Z673 u16 16) u30 30)⟩,⟨Z1741,Z5428,Z1741,Z1741⟩,⟨Z2404,Z6030,Z2404,Z2404⟩,⟨Z3417,(R (R Z6876 u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z984 20),Z4711,(R Z7785 u116 116),(R u20 Z984 20)⟩,⟨Z1846,Z5563,Z1846,Z1846⟩,⟨(R Z2660 u116 116),Z6416,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3653,Z7005,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z194,(R Z4064 u78 78),(R Z7270 u116 116),Z194⟩,⟨(R Z1312 u58 58),Z5224,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2086 57),(R Z5760 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6715,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z486,(R Z4366 u127 127),(R Z7541 u104 104),Z486⟩,⟨(R u126 Z1544 126),Z5369,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2250,(R Z5841 u112 112),Z2250,Z2250⟩,⟨(R u126 Z3204 126),(R Z6816 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4590,(R Z7682 u85 85),(R u65 Z845 65)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R u64 Z2462 64),(R Z6124 u85 85),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩,⟨⟨Z1076,(R (R Z4930 u78 78) u112 112),(R Z7828 u116 116),Z1076⟩,⟨Z1895,(R Z5586 u127 127),Z1895,Z1895⟩,⟨Z2680,(R (R Z6476 u85 85) u104 104),Z2680,Z2680⟩,⟨Z3690,Z7085,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z7095 u85 85),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4944 u78 78),(R Z7838 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,Z5663,Z1905,Z1905⟩,⟨(R u20 Z2686 20),Z6494,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4087 u78 78),(R Z7283 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,(R Z5234 u127 127),Z1322,Z1322⟩,⟨(R u121 Z2112 121),(R Z5768 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6721,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4384,Z7554,(R Z517 u12 12)⟩,⟨(R Z1574 u32 32),(R Z5375 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2264 u12 12),(R Z5847 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3209 126),(R Z6821 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z864,Z4598,Z7690,Z864⟩,⟨Z1779,Z5479,Z1779,Z1779⟩,⟨(R u57 Z2521 57),(R Z6152 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3509,Z6900,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,Z7136,(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R Z5000 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5688 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),(R Z6550 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4230,Z7328,(R u7 Z303 7)⟩,⟨Z1375,Z5283,Z1375,Z1375⟩,⟨(R (R Z2162 u46 46) u58 58),Z5786,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R Z6743 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4486 u112 112),Z7587,(R u76 Z582 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5395,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2310,(R Z5868 u127 127),Z2310,Z2310⟩,⟨Z3322,(R Z6843 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z914 u84 84),(R Z4648 u127 127),(R Z7728 u116 116),(R Z914 u84 84)⟩,⟨Z1815,(R Z5498 u127 127),Z1815,Z1815⟩,⟨(R Z2584 u58 58),Z6240,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3568,(R Z6957 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7202,(R u1 Z42 1)⟩,⟨(R u20 Z1195 20),(R (R Z5035 u78 78) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1981 7),Z5705,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z6604,Z2839,Z2839⟩⟩,⟨⟨Z387,Z4292,(R Z7489 u85 85),Z387⟩,⟨(R u20 Z1409 20),Z5310,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z6770,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,Z4530,Z7609,Z615⟩,⟨Z1712,Z5415,Z1712,Z1712⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3378,Z6863,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z973 20),Z4679,Z7753,(R u20 Z973 20)⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨Z2634,Z6362,Z2634,Z2634⟩,⟨Z3632,Z6982,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7250,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5055 u78 78) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2024 u104 104),(R Z5742 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2878,(R Z6688 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z457,(R Z4342 u112 112),(R Z7517 u104 104),Z457⟩,⟨Z1485,Z5336,Z1485,Z1485⟩,⟨Z2237,(R Z5827 u127 127),Z2237,Z2237⟩,⟨(R (R Z3118 u116 116) u128 128),Z6805,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4564 u112 112),(R (R Z7641 u85 85) u116 116),(R u7 Z716 7)⟩,⟨Z1750,(R Z5447 u112 112),Z1750,Z1750⟩,⟨Z2425,(R Z6056 u85 85),Z2425,Z2425⟩,⟨Z3427,(R Z6883 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z989 20),(R Z4720 u127 127),Z7799,(R u20 Z989 20)⟩,⟨(R Z1866 u104 104),(R (R Z5571 u112 112) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2665,Z6436,Z2665,Z2665⟩,⟨Z3663,(R (R Z7029 u104 104) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R Z7108 u85 85),(R u1 Z13 1)⟩,⟨Z1114,(R Z4950 u78 78),(R (R Z7846 u104 104) u116 116),Z1114⟩,⟨Z1919,Z5668,Z1919,Z1919⟩,⟨Z2735,Z6508,Z2735,Z2735⟩⟩,⟨⟨Z259,(R Z4099 u78 78),(R Z7292 u116 116),Z259⟩,⟨Z1339,Z5256,Z1339,Z1339⟩,⟨(R u121 Z2121 121),(R Z5772 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2950 121),Z6725,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4392,(R Z7562 u116 116),(R u76 Z529 76)⟩,⟨(R u96 Z1580 96),(R Z5381 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2270,(R (R Z5851 u112 112) u127 127),Z2270,Z2270⟩,⟨(R u64 Z3221 64),(R (R Z6827 u85 85) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u20 Z879 20),Z4614,(R Z7695 u116 116),(R u20 Z879 20)⟩,⟨Z1791,Z5483,Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6918,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7153 u104 104),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R (R Z5011 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R (R Z5692 u112 112) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2809 126),(R Z6562 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4243,Z7353,(R u71 Z325 71)⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨Z2177,Z5790,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6751,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4496,Z7591,(R u76 Z586 76)⟩,⟨(R u1 Z1666 1),(R Z5399 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5872 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,Z6847,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z926 20),(R Z4659 u112 112),(R Z7736 u104 104),(R u20 Z926 20)⟩,⟨Z1819,(R Z5505 u127 127),Z1819,Z1819⟩,⟨Z2596,Z6256,Z2596,Z2596⟩,⟨Z3574,Z6961,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7219,(R u65 Z62 65)⟩,⟨Z1212,(R (R Z5039 u78 78) u112 112),Z1212,Z1212⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z6636 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z415 65),Z4306,Z7493,(R u65 Z415 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5315,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2217,Z5812,Z2217,Z2217⟩,⟨(R u121 Z3058 121),Z6775,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z644,Z4543,Z7615,Z644⟩,⟨Z1726,Z5420,Z1726,Z1726⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨Z3385,(R Z6867 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z977 20),(R Z4691 u127 127),(R (R Z7761 u104 104) u116 116),(R u20 Z977 20)⟩,⟨Z1835,Z5551,Z1835,Z1835⟩,⟨Z2651,(R Z6394 u116 116),Z2651,Z2651⟩,⟨Z3641,(R Z6990 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7255 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1279 121),Z5203,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z5750,Z2047,Z2047⟩,⟨(R u64 Z2887 64),Z6700,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4352,Z7522,(R Z464 u12 12)⟩,⟨(R Z1498 u85 85),(R Z5356 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨(R (R Z3123 u116 116) u128 128),Z6809,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4579,(R Z7648 u85 85),(R u7 Z723 7)⟩,⟨Z1755,Z5460,Z1755,Z1755⟩,⟨(R (R Z2449 u79 79) u112 112),Z6076,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨Z1032,(R Z4727 u127 127),Z7812,Z1032⟩,⟨(R (R Z1870 u104 104) u116 116),Z5578,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u20 Z2670 20),Z6448,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3671,Z7042,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R Z7126 u116 116),(R u1 Z17 1)⟩,⟨(R Z1123 u85 85),(R Z4962 u78 78),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1923,(R Z5673 u112 112),Z1923,Z1923⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6526 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4119 u78 78) u127 127),Z7316,Z269⟩,⟨Z1347,(R Z5267 u127 127),Z1347,Z1347⟩,⟨(R u121 Z2128 121),Z5777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),(R Z6729 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4412,(R Z7567 u85 85),(R u76 Z574 76)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5387,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u76 Z2277 76),(R Z5856 u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6834 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z899,(R Z4623 u112 112),(R Z7707 u104 104),Z899⟩,⟨Z1797,(R Z5487 u127 127),Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z6946,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7163 u104 104),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5019 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R Z5697 u127 127),Z1969,Z1969⟩,⟨(R u126 Z2816 126),Z6576,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4256,(R Z7360 u116 116),(R u71 Z332 71)⟩,⟨Z1390,(R Z5294 u112 112),Z1390,Z1390⟩,⟨Z2186,Z5794,Z2186,Z2186⟩,⟨(R u57 Z3020 57),Z6757,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4508,(R Z7595 u116 116),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1694 65),Z5404,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2325,Z5974,Z2325,Z2325⟩,⟨Z3352,Z6853,Z3352,Z3352⟩⟩,⟨⟨Z961,(R Z4665 u112 112),Z7741,Z961⟩,⟨Z1823,Z5524,Z1823,Z1823⟩,⟨(R Z2610 u116 116),Z6272,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7223,(R u65 Z66 65)⟩,⟨Z1235,(R Z5045 u78 78),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,(R Z6656 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R Z4312 u127 127),(R Z7501 u85 85),(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),(R Z5320 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2224,(R Z5816 u127 127),Z2224,Z2224⟩,⟨Z3071,(R Z6794 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R Z650 u78 78),(R Z4551 u127 127),(R Z7623 u104 104),(R Z650 u78 78)⟩,⟨Z1738,Z5425,Z1738,Z1738⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6022 u116 116),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3412,Z6871,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z981 20),(R Z4706 u127 127),Z7767,(R u20 Z981 20)⟩,⟨Z1839,(R Z5559 u112 112),Z1839,Z1839⟩,⟨Z2657,Z6408,Z2657,Z2657⟩,⟨Z3647,Z6997,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3881,(R Z7263 u116 116),(R u20 Z160 20)⟩,⟨Z1302,Z5216,Z1302,Z1302⟩,⟨Z2054,Z5755,Z2054,Z2054⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6712 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),Z4356,Z7530,(R u76 Z480 76)⟩,⟨(R u126 Z1535 126),(R Z5362 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2245,(R Z5837 u127 127),Z2245,Z2245⟩,⟨(R u126 Z3197 126),(R Z6813 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4586 u127 127),(R Z7666 u85 85),(R u1 Z817 1)⟩,⟨Z1759,(R Z5466 u112 112),Z1759,Z1759⟩,⟨(R (R Z2453 u79 79) u127 127),Z6100,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨Z1046,(R Z4732 u127 127),(R Z7823 u104 104),Z1046⟩,⟨Z1888,Z5582,Z1888,Z1888⟩,⟨(R u20 Z2676 20),(R Z6464 u85 85),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3677,(R Z7066 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7132 u104 104),(R u65 Z21 65)⟩,⟨(R Z1127 u85 85),(R (R Z4978 u78 78) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1931,(R Z5680 u112 112),Z1931,Z1931⟩,⟨(R Z2767 u85 85),Z6538,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4211,Z7322,(R (R Z295 u72 72) u78 78)⟩,⟨Z1365,Z5275,Z1365,Z1365⟩,⟨Z2151,(R Z5782 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2958 121),(R Z6736 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4420 u127 127),Z7578,(R u80 (R u76 Z578 76) 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5391,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u76 Z2284 76),(R Z5862 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3317,Z6838,Z3317,Z3317⟩⟩,⟨⟨Z910,Z4640,(R Z7716 u116 116),Z910⟩,⟨Z1805,(R Z5491 u112 112),Z1805,Z1805⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3550,Z6952,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z7175,(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R (R Z5028 u78 78) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1974 u104 104),(R Z5701 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2827,Z6592,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z4275,(R Z7381 u116 116),(R u7 Z338 7)⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨Z2191,(R Z5798 u112 112),Z2191,Z2191⟩,⟨(R u57 Z3030 57),Z6761,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,Z4514,(R Z7603 u116 116),Z599⟩,⟨(R u65 Z1701 65),Z5410,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2332,(R Z5984 u85 85),Z2332,Z2332⟩,⟨Z3372,(R Z6858 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4670 u112 112) u127 127),(R Z7749 u104 104),(R Z968 u84 84)⟩,⟨Z1827,Z5530,Z1827,Z1827⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3610,(R Z6976 u85 85),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R Z7229 u85 85),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R (R Z5050 u78 78) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z5734 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2873 u127 127),Z6672,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R (R Z7510 u85 85) u116 116),(R u65 Z431 65)⟩,⟨Z1461,Z5324,Z1461,Z1461⟩,⟨Z2233,(R Z5820 u112 112),Z2233,Z2233⟩,⟨(R u64 Z3090 64),Z6799,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4558,(R Z7630 u116 116),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z5429,Z1743,Z1743⟩,⟨Z2407,Z6032,Z2407,Z2407⟩,⟨Z3420,Z6878,Z3420,Z3420⟩⟩,⟨⟨(R u20 Z985 20),Z4712,(R (R Z7789 u104 104) u116 116),(R u20 Z985 20)⟩,⟨Z1848,Z5564,Z1848,Z1848⟩,⟨(R Z2661 u116 116),Z6420,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3654,Z7015,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4068 u78 78),Z7275,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5227,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z5761 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6717,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4368 u127 127),Z7542,(R Z491 u78 78)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨Z2253,(R (R Z5842 u112 112) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3205 126),Z6817,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4592,(R (R Z7683 u85 85) u116 116),(R u65 Z847 65)⟩,⟨Z1763,(R Z5472 u127 127),Z1763,Z1763⟩,⟨(R u64 Z2471 64),Z6130,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3498,(R Z6896 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z1077,(R Z4931 u78 78),(R Z7830 u116 116),Z1077⟩,⟨Z1897,(R Z5656 u112 112),Z1897,Z1897⟩,⟨(R u20 Z2681 20),(R Z6480 u85 85),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3691,Z7088,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z7097,(R u1 Z7 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4945 u78 78) u112 112),(R Z7840 u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,(R Z5665 u112 112),Z1908,Z1908⟩,⟨Z2687,Z6496,Z2687,Z2687⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4092 u78 78),(R (R Z7285 u104 104) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1336,Z5248,Z1336,Z1336⟩,⟨(R u121 Z2115 121),(R Z5769 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z6722,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,Z4386,(R Z7557 u104 104),Z519⟩,⟨(R Z1577 u32 32),Z5376,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2266 u12 12),(R Z5848 u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6824 u85 85) u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u20 Z868 20),Z4602,Z7691,(R u20 Z868 20)⟩,⟨Z1787,(R Z5480 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2522 57),(R Z6164 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,Z6904,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,Z7141,(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R (R Z5001 u78 78) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5689 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),(R Z6552 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4231,Z7329,(R u7 Z304 7)⟩,⟨Z1376,(R Z5284 u127 127),Z1376,Z1376⟩,⟨Z2171,(R Z5787 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z6744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4487 u112 112),Z7588,(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5396 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5869,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z6844,Z3323,Z3323⟩⟩,⟨⟨Z915,(R Z4651 u112 112),(R Z7730 u116 116),Z915⟩,⟨Z1816,Z5499,Z1816,Z1816⟩,⟨(R (R Z2585 u54 54) u58 58),Z6244,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,Z6958,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7205,(R u1 Z43 1)⟩,⟨(R u20 Z1201 20),(R (R Z5036 u78 78) u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u7 Z1984 7),(R Z5706 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6620,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),Z4299,Z7490,(R u1 Z389 1)⟩,⟨(R u96 Z1421 96),(R Z5311 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2207,(R Z5806 u127 127),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6772,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,Z4531,Z7612,Z620⟩,⟨Z1715,(R Z5416 u127 127),Z1715,Z1715⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨Z3380,(R Z6864 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z974 20),Z4683,(R Z7754 u104 104),(R u20 Z974 20)⟩,⟨Z1832,(R Z5541 u127 127),Z1832,Z1832⟩,⟨Z2635,Z6364,Z2635,Z2635⟩,⟨Z3633,Z6983,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,Z7251,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5056 u78 78) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨Z2884,Z6692,Z2884,Z2884⟩⟩,⟨⟨Z459,(R Z4343 u112 112),Z7518,Z459⟩,⟨(R Z1495 u85 85),Z5338,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2238,Z5828,Z2238,Z2238⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6806 u85 85),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4566,(R Z7643 u85 85),(R u7 Z719 7)⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨Z2426,Z6060,Z2426,Z2426⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩,⟨⟨(R u20 Z990 20),Z4722,(R Z7801 u116 116),(R u20 Z990 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5575,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2667,Z6440,Z2667,Z2667⟩,⟨Z3665,(R Z7032 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R Z7114 u85 85),(R u1 Z14 1)⟩,⟨Z1115,(R (R Z4951 u78 78) u127 127),(R (R Z7848 u104 104) u116 116),Z1115⟩,⟨Z1920,Z5670,Z1920,Z1920⟩,⟨Z2738,Z6512,Z2738,Z2738⟩⟩,⟨⟨Z263,(R Z4111 u78 78),(R Z7308 u85 85),Z263⟩,⟨Z1340,(R Z5257 u127 127),Z1340,Z1340⟩,⟨(R u121 Z2123 121),(R (R Z5773 u112 112) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),(R Z6726 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4396 u112 112),Z7563,Z535⟩,⟨(R u96 Z1581 96),Z5382,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2271,(R (R Z5852 u112 112) u127 127),Z2271,Z2271⟩,⟨Z3231,Z6829,Z3231,Z3231⟩⟩,⟨⟨Z882,Z4616,Z7696,Z882⟩,⟨Z1793,Z5484,Z1793,Z1793⟩,⟨(R u121 Z2542 121),(R Z6188 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6919,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7154,(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R Z5012 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z5693,Z1959,Z1959⟩,⟨(R u126 Z2812 126),(R Z6564 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R Z7357 u104 104),(R u71 Z326 71)⟩,⟨Z1385,(R Z5291 u127 127),Z1385,Z1385⟩,⟨Z2180,Z5791,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6752 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4499,(R Z7592 u104 104),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R Z5400 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2321 u61 61),Z5956,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,Z6850,Z3333,Z3333⟩⟩,⟨⟨Z943,(R Z4660 u112 112),Z7738,Z943⟩,⟨Z1820,(R Z5507 u127 127),Z1820,Z1820⟩,⟨Z2605,Z6260,Z2605,Z2605⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7220,(R u65 Z63 65)⟩,⟨(R u96 Z1217 96),(R (R Z5040 u78 78) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u7 Z1992 7),(R Z5716 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,Z6644,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),Z4308,Z7498,(R u65 Z418 65)⟩,⟨(R u96 Z1427 96),Z5317,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2220,(R Z5813 u127 127),Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z6776,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4544,(R Z7616 u116 116),(R (R Z646 u78 78) u79 79)⟩,⟨Z1729,Z5422,Z1729,Z1729⟩,⟨(R u126 Z2380 126),(R Z6012 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z6868,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z978 20),Z4696,(R Z7762 u104 104),(R u20 Z978 20)⟩,⟨Z1836,(R Z5552 u112 112),Z1836,Z1836⟩,⟨Z2652,Z6400,Z2652,Z2652⟩,⟨Z3642,Z6992,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,Z7256,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2048,(R Z5751 u127 127),Z2048,Z2048⟩,⟨Z2888,(R Z6702 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z469 76),Z4353,Z7525,(R u76 Z469 76)⟩,⟨(R Z1499 u85 85),Z5357,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2242,(R Z5834 u127 127),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6810,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4580,(R Z7649 u85 85),(R u7 Z725 7)⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6080,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3446,(R Z6889 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z1038,(R Z4728 u127 127),(R Z7813 u116 116),Z1038⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u20 Z2673 20),(R Z6452 u85 85),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3672,Z7043,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7128,(R u1 Z18 1)⟩,⟨(R Z1124 u85 85),(R (R Z4965 u78 78) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1924,Z5676,Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6528 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z4120 u78 78) u127 127),Z7317,Z270⟩,⟨Z1349,(R Z5270 u112 112),Z1349,Z1349⟩,⟨Z2131,(R Z5778 u127 127),Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z6731,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4414,(R Z7568 u85 85),(R u76 Z575 76)⟩,⟨(R u96 Z1634 96),Z5388,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u76 Z2278 76),(R Z5859 u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6835,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z907,(R Z4624 u112 112),Z7708,Z907⟩,⟨Z1799,(R Z5488 u112 112),Z1799,Z1799⟩,⟨(R u121 Z2550 121),Z6208,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z6947 u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R (R Z7165 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R (R Z5020 u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u104 104),Z5698,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),Z6580,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4260,Z7366,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1391,(R Z5295 u112 112),Z1391,Z1391⟩,⟨Z2187,(R Z5795 u127 127),Z2187,Z2187⟩,⟨(R u57 Z3021 57),Z6758,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4510 u127 127),Z7596,(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1695 65),Z5406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2326,Z5976,Z2326,Z2326⟩,⟨Z3353,Z6855,Z3353,Z3353⟩⟩,⟨⟨(R Z964 u84 84),(R Z4666 u112 112),(R Z7743 u104 104),(R Z964 u84 84)⟩,⟨Z1824,(R Z5525 u112 112),Z1824,Z1824⟩,⟨Z2611,(R Z6276 u104 104),Z2611,Z2611⟩,⟨Z3596,(R Z6966 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7224,(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R (R Z5046 u78 78) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z5731 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z6660,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),Z4313,(R Z7502 u85 85),(R u65 Z427 65)⟩,⟨(R u76 Z1436 76),Z5321,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2226,(R Z5817 u112 112),Z2226,Z2226⟩,⟨(R u64 Z3077 64),Z6795,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4554,(R Z7624 u104 104),(R Z651 u79 79)⟩,⟨Z1739,Z5426,Z1739,Z1739⟩,⟨Z2401,(R Z6024 u116 116),Z2401,Z2401⟩,⟨Z3413,(R Z6872 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z982 20),(R Z4707 u127 127),(R Z7768 u116 116),(R u20 Z982 20)⟩,⟨Z1842,Z5561,Z1842,Z1842⟩,⟨Z2658,Z6410,Z2658,Z2658⟩,⟨Z3649,Z6998,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3915,Z7264,(R Z163 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5220,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2055,Z5757,Z2055,Z2055⟩,⟨(R (R Z2926 u116 116) u128 128),Z6713,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4360,Z7535,(R u76 Z481 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5363,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2247,(R Z5838 u112 112),Z2247,Z2247⟩,⟨(R u126 Z3198 126),Z6814,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4587 u127 127),(R (R Z7671 u85 85) u116 116),(R u1 Z823 1)⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3455,Z6893,Z3455,Z3455⟩⟩,⟨⟨Z1047,(R Z4921 u78 78),(R (R Z7825 u104 104) u116 116),Z1047⟩,⟨Z1893,(R Z5583 u127 127),Z1893,Z1893⟩,⟨Z2678,(R Z6468 u85 85),Z2678,Z2678⟩,⟨Z3679,(R Z7083 u85 85),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7133,(R u65 Z22 65)⟩,⟨Z1128,(R Z4992 u78 78),Z1128,Z1128⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R Z2769 u85 85),Z6542,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R Z296 u72 72),Z4224,Z7325,(R Z296 u72 72)⟩,⟨Z1369,(R Z5276 u127 127),Z1369,Z1369⟩,⟨(R (R Z2157 u46 46) u58 58),Z5783,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6737,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4470,Z7582,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5392,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u76 Z2288 76),Z5864,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,Z6840,Z3318,Z3318⟩⟩,⟨⟨(R Z911 u84 84),Z4644,(R Z7721 u116 116),(R Z911 u84 84)⟩,⟨Z1808,(R Z5492 u112 112),Z1808,Z1808⟩,⟨Z2576,(R Z6226 u116 116),Z2576,Z2576⟩,⟨Z3563,(R Z6954 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,Z7179,(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R (R Z5029 u78 78) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,Z5702,Z1975,Z1975⟩,⟨Z2830,(R Z6594 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),Z4278,(R Z7388 u104 104),(R u7 Z340 7)⟩,⟨(R u20 Z1396 20),(R Z5302 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2194,(R Z5799 u112 112),Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z6766,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z602,Z4519,Z7605,Z602⟩,⟨(R u65 Z1703 65),(R Z5411 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2334,Z5986,Z2334,Z2334⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩,⟨⟨Z969,(R (R Z4671 u112 112) u127 127),Z7750,Z969⟩,⟨Z1828,(R Z5531 u127 127),Z1828,Z1828⟩,⟨Z2620,(R Z6356 u85 85),Z2620,Z2620⟩,⟨Z3611,(R Z6978 u85 85),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R (R Z7236 u85 85) u116 116),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),(R Z5052 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),(R Z5736 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2875 u127 127),(R Z6680 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z436,Z4332,Z7512,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z5325,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2234,(R Z5821 u112 112),Z2234,Z2234⟩,⟨Z3091,(R Z6801 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4560,(R Z7632 u116 116),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1744,(R Z5430 u127 127),Z1744,Z1744⟩,⟨Z2413,Z6036,Z2413,Z2413⟩,⟨Z3422,(R Z6879 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z986 20),Z4715,(R Z7792 u116 116),(R u20 Z986 20)⟩,⟨Z1853,(R Z5565 u127 127),Z1853,Z1853⟩,⟨(R Z2662 u116 116),Z6424,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3656,(R Z7020 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4075 u78 78),(R Z7276 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5229,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6718,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4374,Z7543,Z493⟩,⟨Z1566,(R Z5372 u127 127),Z1566,Z1566⟩,⟨Z2254,(R Z5843 u112 112),Z2254,Z2254⟩,⟨(R u126 Z3206 126),(R Z6818 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4594 u112 112),(R (R Z7685 u85 85) u116 116),(R u65 Z851 65)⟩,⟨Z1764,Z5473,Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z6132,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z6897,Z3501,Z3501⟩⟩,⟨⟨Z1079,(R Z4932 u78 78),(R Z7832 u116 116),Z1079⟩,⟨Z1899,Z5657,Z1899,Z1899⟩,⟨(R u20 Z2682 20),(R Z6484 u85 85),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3696,(R Z7090 u104 104),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36237 ok36237)
