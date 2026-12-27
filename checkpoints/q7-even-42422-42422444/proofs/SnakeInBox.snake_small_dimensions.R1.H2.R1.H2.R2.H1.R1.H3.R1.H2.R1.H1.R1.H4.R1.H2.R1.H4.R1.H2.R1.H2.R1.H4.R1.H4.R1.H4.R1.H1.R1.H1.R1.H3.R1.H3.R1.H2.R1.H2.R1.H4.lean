import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s26292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890281211904064) (lf 57349) (lf 57349)) (node (lf 10994466657705893576714) (lf 8264952087519248678956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 8634085152666482901082) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 1080987064931844192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8265006135112823734324) (lf 11879702701) (lf 11879702701)) (node (lf 1843297) (lf 101164197281800) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 48930482233367) (lf 8264961083723387158552) (lf 48930482233367) (lf 48930482233367)) (node (lf 9150449853405433594008) (lf 9150485880549023481910) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1892553) (lf 8781415882289246978086) (lf 1892553) (lf 1892553)) (lf 3416479)) (node (node (lf 123708011454623) (lf 8486313007608072929308) (lf 123708011454623) (lf 123708011454623)) (node (lf 1876169) (lf 8634112159970596012096) (lf 1876169) (lf 1876169)) (lf 202317723713584) (lf 981879282806915079))) (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 1597579) (lf 1597579)) (node (lf 11068262641749675245580) (lf 8486367059599694495788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898621072) (lf 1080983765792981082) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3211543)) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1026919677798481972) (lf 12148170915) (lf 12148170915)) (node (lf 123709957996704) (lf 828753600296828940) (lf 123709957996704) (lf 123709957996704)) (lf 3211601)) (node (node (lf 120407060603027) (lf 8412616101106624823320) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 981884782781349942) (lf 12953559197) (lf 12953559197)) (node (lf 1630361895557480490) (lf 891806190613872682) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864774695634010119)) (node (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061658452038) (lf 8634058121173113978952) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 811091) (lf 819754091852234763))) (node (node (node (lf 1630343) (lf 125351037075463) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 94566456328236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521051) (lf 1117018060370149476) (lf 6107521051) (lf 6107521051)) (lf 3195173)) (node (node (lf 11879456905) (lf 7379400274593406222360) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 8855446060660679245876) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 4228128799) (lf 9150566928849641881624) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 9150639002936354357302) (lf 12819292319) (lf 12819292319)) (node (lf 15906726061) (lf 999907981276201030) (lf 15906726061) (lf 15906726061)) (lf 1080947482513244184)) (node (node (lf 10773348927599370608674) (lf 1026906483658948636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1053962173398212746) (lf 8855491107652069310536) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16712130743) (lf 1026919680147488820))) (node (node (node (lf 1155211) (lf 1026940568519524363) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1035922480751755308) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 7305631303900850290696) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 1482899) (lf 774702707247513624) (lf 1482899) (lf 1482899)) (node (lf 9076653868811560468630) (lf 1080962875072053300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808136231) (lf 101165807894560) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 14966579351) (lf 6641602571436743295004) (lf 14966579351) (lf 14966579351)) (node (lf 7121298999747529801888) (lf 1080969471202000960) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438291503) (lf 999913472794493008) (lf 69826438291503) (lf 69826438291503)) (lf 1008892084880637963)) (node (node (lf 10847144912193109417990) (lf 9150593952646429409308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 1080987063388209228) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640382) (lf 100060658843659)))) (node (node (node (node (lf 548869) (lf 1026926277485690944) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 810742499382820908) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298454544) (lf 8486529214475047567450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293449)) (node (node (lf 1433745) (lf 123154363039840) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 8855301945472603127860) (lf 11879686289) (lf 11879686289)) (node (lf 53332690018385) (lf 855758701897170952) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 10268893321) (lf 8855256894083166552088) (lf 10268893321) (lf 10268893321)) (node (lf 12819194011) (lf 1026920777310109750) (lf 12819194011) (lf 12819194011)) (node (lf 2040037) (lf 909828290939273254) (lf 2040037) (lf 2040037)) (lf 3441023)) (node (node (lf 123708011454621) (lf 7379517370382741323804) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1116998269160849472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17248952559) (lf 1008900883591462956))) (node (node (node (lf 873787397950750854) (lf 1080973869248479243) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1351104630041640972) (lf 8412616112101741101100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16510599366) (lf 9150621011627589025888) (lf 16510599366) (lf 16510599366)) (lf 3162395)) (node (node (lf 5435957261) (lf 1117021359509012586) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1116991671688069172) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 8855446061760190873654) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307900137643) (lf 7674737344151785357360) (lf 130307900137643) (lf 130307900137643)) (lf 900803493189845003)) (node (node (lf 11476967587) (lf 864776898818342940) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 8412724213885960978504) (lf 13490512009) (lf 13490512009)) (lf 2023603) (lf 900818886352863243))) (node (node (node (lf 9740205138888510980100) (lf 126450682920971) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 1117019159881777254) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 14027202705) (lf 8412417942723020161048) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 8634103146174271488052) (lf 105015777091763) (lf 105015777091763)) (node (lf 8634112179769926238370) (lf 1071957876451164182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079)) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 8043681241621995257920) (lf 175926223028272) (lf 175926223028272)) (node (lf 1080994218402152620) (lf 114361558040656) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 83571339624459)) (node (node (lf 15369281699) (lf 1116978477548535836) (lf 15369281699) (lf 15369281699)) (node (lf 5436448781) (lf 1080973870188331080) (lf 5436448781) (lf 5436448781)) (lf 2039929) (lf 1053941275965161483))) (node (node (node (lf 1155085) (lf 1080983766665396314) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1116987274044571692) (lf 16040583343) (lf 16040583343)) (node (lf 69825364451359) (lf 738665111585325064) (lf 69825364451359) (lf 69825364451359)) (lf 3375413)) (node (node (lf 98966516727954) (lf 810731500911099928) (lf 98966516727954) (lf 98966516727954)) (node (lf 106115288719513) (lf 8412580088802280210486) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007367) (lf 828753601907441700) (lf 15504007367) (lf 15504007367)) (lf 3539313)) (node (node (lf 35736342732825) (lf 8264916049926136627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933327044768) (lf 8412697187890150195264) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192090799) (lf 1035913683047514123)) (node (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 1053967664244621388) (lf 16040730831) (lf 16040730831)) (lf 17249018049) (lf 1026920779927552054)))) (node (node (node (node (lf 286739) (lf 1116998268757737483) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 8264961094718503436332) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353737) (lf 1026940570264436826) (lf 132506252353737) (lf 132506252353737)) (lf 3244301)) (node (node (lf 1695883) (lf 1053967664244621323) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8412616116499787612212) (lf 12953460881) (lf 12953460881)) (node (lf 6510223393) (lf 936823495189987336) (lf 6510223393) (lf 6510223393)) (lf 3293511)) (node (node (lf 12416458905) (lf 864774696439644184) (lf 12416458905) (lf 12416458905)) (node (lf 104466222497946) (lf 1116992771199696950) (lf 104466222497946) (lf 104466222497946)) (node (lf 1974473) (lf 1071957877524906022) (lf 1974473) (lf 1974473)) (lf 105562176487435)) (node (node (lf 123708011454609) (lf 8412535038512355262492) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503794375) (lf 1035937872303718472) (lf 15503794375) (lf 15503794375)) (lf 16175177937) (lf 1026915282369413164))) (node (node (node (lf 1105927) (lf 109960223506504) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 9150485875051465343020) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769417) (lf 1053965466563592288) (lf 66526963769417) (lf 66526963769417)) (lf 3391773)) (node (node (lf 3288604689) (lf 1117024658043895920) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856932) (lf 8486484157588052852788) (lf 169328347856932) (lf 169328347856932)) (node (lf 6778806307) (lf 936825694213242892) (lf 6778806307) (lf 6778806307)) (lf 3162463)) (node (node (lf 10805813403) (lf 1026904284635693080) (lf 10805813403) (lf 10805813403)) (node (lf 69823216672799) (lf 8634103147273783115830) (lf 69823216672799) (lf 69823216672799)) (node (lf 129207851638955) (lf 999895880608448560) (lf 129207851638955) (lf 129207851638955)) (lf 83572212465688)) (node (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1008916276150272072) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 98961147199499))) (node (node (node (lf 13490069641) (lf 131948912148491) (lf 13490069641) (lf 13490069641)) (node (lf 7449468971) (lf 8486511174787770613804) (lf 7449468971) (lf 7449468971)) (node (lf 14698496154) (lf 1117024657439916144) (lf 14698496154) (lf 14698496154)) (lf 3244331)) (node (node (lf 1237139) (lf 6641602569237720039448) (lf 1237139) (lf 1237139)) (node (lf 105015642841239) (lf 8634112153373526245428) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848542244) (lf 936831191771381782) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 10805829787) (lf 8634112137980363456536) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 8633977051981774651456) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574823) (lf 7674737351848366751806) (lf 69826572574823) (lf 69826572574823)) (lf 819740903148535836)) (node (node (lf 15369412773) (lf 8634058096983858167836) (lf 15369412773) (lf 15369412773)) (node (lf 5436465223) (lf 1035947767908483148) (lf 5436465223) (lf 5436465223)) (lf 25233924184) (lf 1116991671687872523))) (node (node (node (lf 81000834017453136398098442) (lf 119855223881739) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 8264961099116549947444) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101321435) (lf 747672310840082440) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 10268893331) (lf 8486313005409049673752) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 864791192469504054) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 53330676293657) (lf 774704906270769180) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 9150566950839874437184) (lf 1630403) (lf 1630403)) (lf 1080995317913796782) (lf 1116978477548142603)) (node (node (lf 11879620745) (lf 8855491083462813499420) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 1117019159478976588) (lf 14966972615) (lf 14966972615)) (lf 1157561459784024256) (lf 1116992772206690358)))) (node (node (node (node (lf 1204359) (lf 1008916276754251848) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 8855491117547673960538) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260687)) (node (node (lf 1433759) (lf 1117018059967332363) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 9150485879449511854132) (lf 3691421747) (lf 3691421747)) (node (lf 123710025113761) (lf 7453178237092054122508) (lf 123710025113761) (lf 123710025113761)) (lf 3162443)) (node (node (lf 85232590831888008332066826) (lf 864774699795087384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548461) (lf 8486484158687564480566) (lf 1548461) (lf 1548461)) (node (lf 61030076604459) (lf 936839987864404006) (lf 61030076604459) (lf 61030076604459)) (lf 774702701744422923)) (node (node (lf 8265006124671624773776) (lf 7379562406379015110684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 109959619117128) (lf 48933703852103) (lf 48933703852103)) (lf 141303419117745) (lf 1116987274648551468))) (node (node (node (lf 581639) (lf 123151745384455) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1026915279751970860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549304248956297288) (lf 8855491123045232099428) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3211553)) (node (node (lf 10805715085) (lf 136347898544139) (lf 10805715085) (lf 10805715085)) (node (lf 12685090997) (lf 981883683269722164) (lf 12685090997) (lf 12685090997)) (node (lf 15772459235) (lf 8781397859094644441110) (lf 15772459235) (lf 15772459235)) (lf 3342687)) (node (node (lf 12684894365) (lf 8265123213309972791320) (lf 12684894365) (lf 12684894365)) (node (lf 12953575599) (lf 8634112154473037873206) (lf 12953575599) (lf 12953575599)) (node (lf 1062978719843958954) (lf 104465953390654) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1026904286984699928)) (node (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 1026930674659786824) (lf 129207314800843) (lf 129207314800843)) (lf 8523800631) (lf 1008905279020367879))) (node (node (node (lf 106507) (lf 9329164364) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1008900882987483180) (lf 11879702699) (lf 11879702699)) (node (lf 794701) (lf 7305586267904576503816) (lf 794701) (lf 794701)) (lf 3440941)) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8855491096656953032756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676901) (lf 828753601639006240) (lf 15906676901) (lf 15906676901)) (lf 3539307)) (node (node (lf 10671579287) (lf 9150638986443679940632) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 981890277923455040) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324327) (lf 936857580050448454) (lf 69826438324327) (lf 69826438324327)) (lf 900805692213133323)) (node (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 119855223881804) (lf 6375989323) (lf 6375989323)) (lf 1941693) (lf 900819990092513334))) (node (node (node (lf 94568470126730) (lf 1035951066443415563) (lf 94568470126730) (lf 94568470126730)) (node (lf 62126769446929) (lf 819754096684089396) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101321375) (lf 792708307113869320) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 12282224791) (lf 7084369463003828371480) (lf 12282224791) (lf 12282224791)) (node (lf 12953526425) (lf 8412616117599299239990) (lf 12953526425) (lf 12953526425)) (node (lf 16712081639) (lf 909817290588504100) (lf 16712081639) (lf 16712081639)) (lf 3506553)) (node (node (lf 87046201075363972919787536) (lf 810733699934355484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (lf 1076488969238724782) (lf 819749693805658123)) (node (node (lf 1515697) (lf 1116978477951549468) (lf 1515697) (lf 1515697)) (node (lf 62127843434573) (lf 1117024657037197388) (lf 62127843434573) (lf 62127843434573)) (lf 3449251) (lf 900825487650652224))))) (node (node (node (node (node (lf 90117) (lf 1008911876090232839) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8412526040109193527340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418129) (lf 8855446081551400173658) (lf 62127843418129) (lf 62127843418129)) (lf 3211529)) (node (node (lf 1187979) (lf 1080987063388209163) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8412580087702768582708) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338137) (lf 1071957875511640072) (lf 6510338137) (lf 6510338137)) (lf 3473729)) (node (node (lf 48929945346057) (lf 8412535036313332006936) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819341467) (lf 900819989488533558) (lf 12819341467) (lf 12819341467)) (node (lf 16712081637) (lf 828759099599880230) (lf 16712081637) (lf 16712081637)) (lf 3359103)) (node (node (lf 123705863938201) (lf 8633886960198017777692) (lf 123705863938201) (lf 123705863938201)) (node (lf 15302459586) (lf 9150620994035402981440) (lf 15302459586) (lf 15302459586)) (lf 202317723467824) (lf 981879282806915083))) (node (node (node (lf 1335443) (lf 1053952273028038728) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 900814488574951468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16577716423) (lf 1117012562812010586) (lf 16577716423) (lf 16577716423)) (lf 3227927)) (node (node (lf 1140957193) (lf 126452897923174) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 1035926877187440692) (lf 12148170899) (lf 12148170899)) (node (lf 140752589668512) (lf 828755799320117260) (lf 140752589668512) (lf 140752589668512)) (lf 3244369)) (node (node (lf 14698127515) (lf 8486403077401597247512) (lf 14698127515) (lf 14698127515)) (node (lf 12685058221) (lf 8412724203990356328502) (lf 12685058221) (lf 12685058221)) (node (lf 131407546245347) (lf 855785096081817648) (lf 131407546245347) (lf 131407546245347)) (lf 864774700399067160)) (node (node (lf 2885984291) (lf 8633941003393546321948) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658451976) (lf 8855419050058031251528) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 811059) (lf 864790088797028363))) (node (node (node (lf 40133852209157) (lf 125353386082380) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 52232909905995) (lf 9150639029324633423974) (lf 52232909905995) (lf 52232909905995)) (lf 3162407)) (node (node (lf 14026940553) (lf 702645109854011416) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 6375612447) (lf 981868290106933272) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 1053942376819408950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175177957) (lf 1071965575314260038) (lf 16175177957) (lf 16175177957)) (lf 1080947480969019403)) (node (node (lf 10773348923200854310916) (lf 1035913683047907356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 9150639012831959007304) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023655) (lf 1026919677798285323))) (node (node (node (lf 1269899) (lf 1026940571136852058) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701903) (lf 7674566185375712411656) (lf 69825498701903) (lf 69825498701903)) (lf 3244337)) (node (node (lf 1286297) (lf 6715425574329711493144) (lf 1286297) (lf 1286297)) (node (lf 106115288719541) (lf 1116991672091082804) (lf 106115288719541) (lf 106115288719541)) (node (lf 13208400242012121219142) (lf 1071957877122252832) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441009)) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 1116998268757835840) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110620845065368920025317422) (lf 1071971067906162768) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008892087766876188)) (node (node (lf 11745419427) (lf 1008892086894460956) (lf 11745419427) (lf 11745419427)) (node (lf 14027448523) (lf 1117015860944044108) (lf 14027448523) (lf 14027448523)) (lf 1720444884563509310) (lf 1008906378532012043)))) (node (node (node (node (lf 155659) (lf 1035933476472012864) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 7379517379178834346028) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573321) (lf 8634103167064992415834) (lf 123709085573321) (lf 123709085573321)) (lf 3326217)) (node (node (lf 1695889) (lf 123153758814219) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 900818886621462580) (lf 16174686381) (lf 16174686381)) (node (lf 53332690018337) (lf 7674737322161552801800) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 12416393367) (lf 9150404799263056248856) (lf 12416393367) (lf 12416393367)) (node (lf 12013887643) (lf 1035927976699068470) (lf 12013887643) (lf 12013887643)) (node (lf 1876169) (lf 936849888703545382) (lf 1876169) (lf 1876169)) (lf 3473791)) (node (node (lf 106113677861009) (lf 819740899189112860) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106405347334) (lf 981894675969966152) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16175194321) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 1080973871060746312) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 8486403088396713525292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14899789974) (lf 1035951068054077536) (lf 14899789974) (lf 14899789974)) (lf 3195163)) (node (node (lf 2214731785) (lf 1117021358502264843) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 98964502839348) (lf 1466531) (lf 1466531)) (node (lf 6913040483) (lf 101164465717260) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 18143888236557) (lf 900803496814116888) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 9150593966940080570422) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407411962059) (lf 891809489148756016) (lf 131407411962059) (lf 131407411962059)) (lf 900803497686532120)) (node (node (lf 12013838499) (lf 900805692481929244) (lf 12013838499) (lf 12013838499)) (node (lf 1712329) (lf 8486511190180933402696) (lf 1712329) (lf 1712329)) (lf 1859763) (lf 900818890849321012))) (node (node (node (lf 9740205143287027277830) (lf 128649974611979) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 8855419034664868462636) (lf 7449485359) (lf 7449485359)) (node (lf 14899962058) (lf 9150666053121420951658) (lf 14899962058) (lf 14899962058)) (lf 3326247)) (node (node (lf 7674638256168252833928) (lf 8633778871607937433624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 8855464075059188760628) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 7674737329858134196246) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 4228112407) (lf 1008889887871205400) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8265042170506912530496) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999)) (lf 774704900767711243)) (node (node (lf 125905692565667) (lf 85770363306012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 1117002667207360584) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 206716307161176) (lf 1080962874132037643))) (node (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7379517383576880857140) (lf 1450033) (lf 1450033)) (node (lf 12913153249393756454942) (lf 828753600028393480) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 8043591147639215128600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577847527) (lf 828755800930730020) (lf 16577847527) (lf 16577847527)) (lf 3391859)) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602263833815416992) (lf 8486484164185122619456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407411994831) (lf 1053928081825431563)) (node (node (lf 11879637157) (lf 8634112140179386712092) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 1080989262411497548) (lf 13893198023) (lf 13893198023)) (lf 17248952545) (lf 1035927978913873974)))) (node (node (node (node (lf 548883) (lf 105562176995392) (lf 548883) (lf 548883)) (node (lf 15771984035) (lf 8412535047308448284716) (lf 15771984035) (lf 15771984035)) (node (lf 123709085524113) (lf 8855473103149164445786) (lf 123709085524113) (lf 123709085524113)) (lf 3162383)) (node (node (lf 1302663) (lf 1080989263955099748) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 8486403092794760036404) (lf 16174817457) (lf 16174817457)) (node (lf 53332287299617) (lf 999873890375893000) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 828750302635278472) (lf 8265006119719660945432) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366039781530) (lf 100064014467126) (lf 103366039781530) (lf 103366039781530)) (node (lf 2040009) (lf 7674737338654227218470) (lf 2040009) (lf 2040009)) (lf 131950455947275)) (node (node (lf 7084274890716363292816) (lf 8633895967397272535068) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15503777987) (lf 1053952271081635912) (lf 15503777987) (lf 15503777987)) (lf 132507057660081) (lf 1035922481355735084))) (node (node (node (lf 73735) (lf 119855827861580) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 900814491930394668) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287234073) (lf 9150666047623862812768) (lf 53332287234073) (lf 53332287234073)) (lf 3440925)) (node (node (lf 5436088337) (lf 1117024657037197323) (lf 5436088337) (lf 5436088337)) (node (lf 20669964338) (lf 8634058110177997701172) (lf 20669964338) (lf 20669964338)) (node (lf 7181492323) (lf 828750302432985110) (lf 7181492323) (lf 7181492323)) (lf 3244383)) (node (node (lf 88521223397517) (lf 1053925882802569240) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893667069982) (lf 8855464076158700388406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1071986469458690250) (lf 891817192172601406) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 981868290979348504)) (node (node (lf 15235080355) (lf 8486403079600620503068) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8486529204579442917448) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 981883683873701940))) (node (node (node (lf 13490135177) (lf 136348502523980) (lf 13490135177) (lf 13490135177)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 794715) (lf 630578720528236552) (lf 794715) (lf 794715)) (lf 3309867)) (node (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 8855473082258443518004) (lf 135802505322663) (lf 135802505322663)) (node (lf 23891583012) (lf 828753601236353050) (lf 23891583012) (lf 23891583012)) (lf 3391851)) (node (node (lf 10805829783) (lf 9150620972045170425880) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 8855337980866691924032) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856897071) (lf 8191246185913173721150) (lf 62129856897071) (lf 62129856897071)) (lf 819740897712504843)) (node (node (lf 125906229502117) (lf 8855419025868775440412) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 1053962166686400588) (lf 6376005711) (lf 6376005711)) (lf 140754200477880) (lf 98964502642699))) (node (node (node (lf 95118293082253) (lf 119856096591962) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605713) (lf 8412535051706494795828) (lf 35737416605713) (lf 35737416605713)) (node (lf 123710025195727) (lf 765686709349597192) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 10671562903) (lf 8855247886883911794712) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 900819986133090358) (lf 12953526453) (lf 12953526453)) (node (lf 16175128805) (lf 101166076330020) (lf 16175128805) (lf 16175128805)) (lf 3424633)) (node (node (lf 87045020344130017658339344) (lf 6715425576528734748700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663171) (lf 981890280339488832) (lf 1663171) (lf 1663171)) (lf 8855513644349823500462) (lf 85770362912779)) (node (node (lf 1450149) (lf 9150638988642703196188) (lf 1450149) (lf 1450149)) (node (lf 16040714439) (lf 1080992560946430028) (lf 16040714439) (lf 16040714439)) (lf 3187075) (lf 1116992771199516683)))) (node (node (node (node (lf 1597575) (lf 1008916274136809483) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360086160) (lf 9150639022727563657306) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3293455)) (node (node (lf 1695903) (lf 125353386295396) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 900818889976905780) (lf 3557187619) (lf 3557187619)) (node (lf 141302345490593) (lf 8781343810401557757964) (lf 141302345490593) (lf 141302345490593)) (lf 3195211)) (node (node (lf 10671595675) (lf 900803493458673688) (lf 10671595675) (lf 10671595675)) (node (lf 1548445) (lf 8634058111277509328950) (lf 1548445) (lf 1548445)) (node (lf 1630363545429098570) (lf 999890383050309670) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810731499300257799)) (node (node (lf 8265006124671624741008) (lf 864776895462899740) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (lf 9445818464107209818288) (lf 1116987273641295883))) (node (node (node (lf 1122439) (lf 123154362794060) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 1035922479140929580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1549291054346862616) (lf 9150639028225121796196) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3244321)) (node (node (lf 11879456909) (lf 6641530511643681980440) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 8412724202890844700724) (lf 12416622757) (lf 12416622757)) (node (lf 15369789635) (lf 828759098526138390) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 846764701413228684) (lf 8412697165899917639704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 9150620988537844842550) (lf 12953575583) (lf 12953575583)) (node (lf 1071985919098699946) (lf 1071961177267748926) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035911486239457304)) (node (node (lf 1351717) (lf 900805695837372444) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8634112164368642523208) (lf 129207314768067) (lf 129207314768067)) (lf 7986798647) (lf 1008905281637974068))) (node (node (node (lf 221195) (lf 1008926172358901850) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 8855464070661142249516) (lf 12819243183) (lf 12819243183)) (node (lf 794653) (lf 7674521149379438624776) (lf 794653) (lf 794653)) (lf 3457325)) (node (node (lf 10537345171) (lf 8486276976612030644248) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651925142) (lf 9150639001836842729524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876133) (lf 855785095008075808) (lf 1876133) (lf 1876133)) (lf 3285391)) (node (node (lf 12819095707) (lf 1053925884144992280) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 1008911876090331200) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833871) (lf 999907975236354118) (lf 61030076833871) (lf 61030076833871)) (lf 85770967285788)) (node (node (lf 10846928735012479320070) (lf 8486511165991677591580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1026943867054456908) (lf 7449731147) (lf 7449731147)) (lf 17181802684) (lf 900819985864507403))) (node (node (node (lf 139271) (lf 1053965465221332999) (lf 139271) (lf 139271)) (node (lf 11215908654132681342992) (lf 7379562419573154644020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967070927) (lf 855785093397463048) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 6715326495144419672198) (lf 7379517368183718068248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711688377) (lf 8486403093894271664182) (lf 16711688377) (lf 16711688377)) (node (lf 1974503) (lf 936838888352776228) (lf 1974503) (lf 1974503)) (lf 3539321)) (node (node (lf 106113677910173) (lf 8043591149838238384156) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (lf 1974385) (lf 864785690750451723)) (node (node (lf 1450121) (lf 7379508371979579588652) (lf 1450121) (lf 1450121)) (node (lf 62127843434569) (lf 136347898544204) (lf 62127843434569) (lf 62127843434569)) (lf 3482023) (lf 900825487919087680))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232843) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 8486313016404165951532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192777) (lf 9150593986731289870426) (lf 62128917192777) (lf 62128917192777)) (lf 3227913)) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 8486367063997741006900) (lf 12953460911) (lf 12953460911)) (node (lf 6510338129) (lf 7305766411889671651336) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 48930482233353) (lf 8486322012608304431128) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819259563) (lf 981884780365316150) (lf 12819259563) (lf 12819259563)) (node (lf 1974501) (lf 855785095410728998) (lf 1974501) (lf 1974501)) (lf 3383707)) (node (node (lf 106113677893777) (lf 8855247889082935050268) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (lf 132507192107217) (lf 981879286095626284))) (node (node (node (lf 1597587) (lf 1080973869248479239) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 8043681230626878980140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966907031) (lf 9150612004428334268512) (lf 14966907031) (lf 14966907031)) (lf 3277079)) (node (node (lf 2214731789) (lf 126453166358630) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 1053941275965358132) (lf 1499315) (lf 1499315)) (node (lf 1153045214564843680) (lf 828759097855049740) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260753)) (node (node (lf 14698111123) (lf 8633977029991542095896) (lf 14698111123) (lf 14698111123)) (node (lf 12684992669) (lf 8486511180285328752694) (lf 12684992669) (lf 12684992669)) (node (lf 131407546245291) (lf 101166881636400) (lf 131407546245291) (lf 131407546245291)) (lf 900803493189844999)) (node (node (lf 2886000675) (lf 8855301932278463594524) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 9150566955237920948296) (lf 14027399367) (lf 14027399367)) (lf 1666396739890462770) (lf 900818886352863239))) (node (node (node (lf 9739988966106397196292) (lf 125351037075467) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 1053968765098475622) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 11879587985) (lf 8043483061248158040088) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 1008905281033994292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819)) (lf 3457381)) (node (node (lf 2080595991) (lf 8412724187497681911832) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 111063023157322) (lf 16175177901) (lf 16175177901)) (lf 1116976279532273688)) (node (node (lf 11611185315) (lf 1053928081825824796) (lf 11611185315) (lf 11611185315)) (node (lf 5436448843) (lf 1053952272424058952) (lf 5436448843) (lf 5436448843)) (lf 16577781943) (lf 1035926879402246196))) (node (node (node (lf 1400971) (lf 1035947767908483083) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1053936879261270060) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701855) (lf 720650713075810312) (lf 69825498701855) (lf 69825498701855)) (lf 3260721)) (node (node (lf 1482905) (lf 7084360455804573614104) (lf 1482905) (lf 1482905)) (node (lf 12416639157) (lf 7379562420672666271798) (lf 12416639157) (lf 12416639157)) (node (lf 13208400242012121219110) (lf 891800693055733792) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457393)) (node (node (lf 1318945) (lf 774704902915325980) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 105561572606016) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507192090855) (lf 1026906486007955484)) (node (node (lf 12282290339) (lf 8486529180390187106332) (lf 12282290339) (lf 12282290339)) (node (lf 14027448519) (lf 123153758814284) (lf 14027448519) (lf 14027448519)) (lf 17249018097) (lf 1026920779659116598)))) (node (node (node (node (lf 286731) (lf 1080969472745799744) (lf 286731) (lf 286731)) (node (lf 129204227498147) (lf 819749695282135084) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595529) (lf 8855464095949909688410) (lf 132505178595529) (lf 132505178595529)) (lf 3178765)) (node (node (lf 1302667) (lf 123154631475296) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8043681235024925491252) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 891787498916200456) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 101715631349911) (lf 819738703521300504) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466222563498) (lf 1053942375476985910) (lf 104466222563498) (lf 104466222563498)) (node (lf 16712081609) (lf 101166210547750) (lf 16712081609) (lf 16712081609)) (lf 3539327)) (node (node (lf 123705863905425) (lf 8043600157037493141532) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106338197510) (lf 1008916274136842312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419363537) (lf 1008900883859898412))) (node (node (node (lf 2483101701) (lf 1117002667811340360) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8633977040986658373676) (lf 95119232770189) (lf 95119232770189)) (node (lf 16510599318) (lf 8855491120846208843872) (lf 16510599318) (lf 16510599318)) (lf 3277083)) (node (node (lf 3288473609) (lf 1117021359777448042) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 8265123228703135580212) (lf 1466515) (lf 1466515)) (node (lf 7181475939) (lf 1071957875780075532) (lf 7181475939) (lf 7181475939)) (lf 3277145)) (node (node (lf 2214830093) (lf 981868287690899480) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956063) (lf 1008906380545622070) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407411962027) (lf 8191246178216592326704) (lf 131407411962027) (lf 131407411962027)) (lf 83571944030232)) (node (node (lf 15235063971) (lf 8043681221830785957916) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8634085142770878251080) (lf 14027399305) (lf 14027399305)) (lf 16510632114) (lf 98961147199495))) (node (node (node (lf 10268844169) (lf 128652189450316) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 14899962010) (lf 1080992561886003306) (lf 14899962010) (lf 14899962010)) (lf 3162411)) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 9150611980239078457396) (lf 105015777091735) (lf 105015777091735)) (node (lf 23891583074) (lf 891795195497594902) (lf 23891583074) (lf 23891583074)) (lf 3424615)) (node (node (lf 6375596055) (lf 9150611964845915668504) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8412616123096857378880) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856929895) (lf 122058139484248) (lf 62129856929895) (lf 62129856929895)) (lf 810733703893778460)) (node (node (lf 12148121765) (lf 8265123215508996046876) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 1008926169741606988) (lf 1695823) (lf 1695823)) (lf 25233924214) (lf 1080962875944468532))) (node (node (node (lf 81000833945388945089052676) (lf 1117012563684425818) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 819754093328646196) (lf 35737416622125) (lf 35737416622125)) (node (lf 105785658228184424664121374) (lf 7305658325498614562824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 10256524826167014998022) (lf 8264952076524132401176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416639129) (lf 8633941017687197483062) (lf 12416639129) (lf 12416639129)) (node (lf 16040911047) (lf 765702102512386084) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 35736342732817) (lf 8633850931400998748188) (lf 35736342732817) (lf 35736342732817)) (node (lf 1597507) (lf 8634058116775067467840) (lf 1597507) (lf 1597507)) (lf 131407411994799) (lf 1080949679992307723)) (node (node (lf 1368229) (lf 9150620974244193681436) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 1117018059967332428) (lf 14966972619) (lf 14966972619)) (lf 17248952513) (lf 1053942377691824182)))) (node (node (node (node (lf 548899) (lf 109960223096904) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 8486322023603420708908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 9150621008329054142554) (lf 132506252353681) (lf 132506252353681)) (lf 3211535)) (node (node (lf 1433735) (lf 1080989262411497483) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 8633977045384704884788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12986944728738332016672) (lf 828744804203675660) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457353)) (node (node (lf 1269787) (lf 8412580072309605793816) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 8265123229802647207990) (lf 1581245) (lf 1581245)) (node (lf 1117024664420122824) (lf 891803991590617126) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 136348502523915)) (node (node (lf 8264866511433774596240) (lf 9150404801462079504412) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8486430125394151096454) (lf 1080973869248512072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248952529) (lf 1053936877918584843))) (node (node (node (lf 188423) (lf 119852807847947) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 981879282807177260) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769369) (lf 8634112179761805312100) (lf 66526963769369) (lf 66526963769369)) (lf 3522845)) (node (node (lf 5436219409) (lf 131950456062064) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 8855419039062914973748) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181459491) (lf 7305631311597431685142) (lf 7181459491) (lf 7181459491)) (lf 3277151)) (node (node (lf 10537361549) (lf 1116976278525280280) (lf 10537361549) (lf 10537361549)) (node (lf 11732696719070564040734) (lf 9150611981338590085174) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1071986469458690218) (lf 909831590682116158) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1008889888475185176)) (node (node (lf 12013887651) (lf 8633977032190565351452) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 8634103157169387765832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447) (lf 981883680853491723))) (node (node (node (lf 900803498022609030) (lf 136347495530507) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449468967) (lf 8855446056262632734764) (lf 7449468967) (lf 7449468967)) (node (lf 745549) (lf 6493929528659879837704) (lf 745549) (lf 745549)) (lf 3375405)) (node (node (lf 1466515) (lf 7379472332187444281368) (lf 1466515) (lf 1466515)) (node (lf 135802505322647) (lf 9150620987438333214772) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789605) (lf 909828290133966874) (lf 15369789605) (lf 15369789605)) (lf 3441003)) (node (node (lf 12819112095) (lf 1035911485635477528) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 9150485886046581620800) (lf 141300197744825) (lf 141300197744825)) (node (lf 69826572574799) (lf 936853182003937342) (lf 69826572574799) (lf 69826572574799)) (lf 864776894657298443)) (node (node (lf 1026919682631049378) (lf 9150566931048665137180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7449747535) (lf 1080983764853276748) (lf 7449747535) (lf 7449747535)) (lf 2105581) (lf 864791188308672523))) (node (node (node (lf 85771571798154) (lf 1026943867054456843) (lf 85771571798154) (lf 85771571798154)) (node (lf 62126769446957) (lf 8633895980591412068404) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025195679) (lf 7305703361494888349704) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 12282175639) (lf 9150395792063801491480) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 8043681236124437119030) (lf 12416622745) (lf 12416622745)) (node (lf 16711999717) (lf 1071957877390688292) (lf 16711999717) (lf 16711999717)) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 7084360458003596869660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1859779) (lf 8412724209487914467392) (lf 1859779) (lf 1859779)) (lf 1080995317913600174) (lf 810742494416699403)) (node (node (lf 1515685) (lf 1053928083168247836) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 1117021358502264908) (lf 16040845519) (lf 16040845519)) (lf 3318163) (lf 100064014286859)))) (node (node (node (node (lf 1204363) (lf 1008916277022687304) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 864785691555921964) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 1053962168028708954) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326223)) (node (node (lf 1695919) (lf 125352782102539) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 981883680853688372) (lf 12282405043) (lf 12282405043)) (node (lf 141302345375905) (lf 828752500785184780) (lf 141302345375905) (lf 141302345375905)) (lf 3375437)) (node (node (lf 120407194837147) (lf 8043681219631762702360) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 8855419040162426601526) (lf 12953559221) (lf 12953559221)) (node (lf 1630363545429098538) (lf 828759099868315690) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810731499300257803)) (node (node (lf 8265006124671490523280) (lf 8043645193033766928412) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933166964745) (lf 8412697192288196706376) (lf 48933166964745) (lf 48933166964745)) (lf 974947) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 123151745384459) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1053936877918847020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794139) (lf 1053967665586847844) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 14026940557) (lf 6715317487938654404632) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163571364) (lf 8486511179185817124916) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789603) (lf 792716003695263766) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 2214846491) (lf 8634058094784834912280) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 1035927978309894198) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175177963) (lf 936857586492899398) (lf 16175177963) (lf 16175177963)) (lf 1053925884748972056)) (node (node (lf 55528894275619) (lf 981870486714155036) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 8855473093253559795784) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130791) (lf 1008905279020367883))) (node (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 630813) (lf 675614716802023432) (lf 630813) (lf 630813)) (lf 3522861)) (node (node (lf 1253523) (lf 8633850929201975492632) (lf 1253523) (lf 1253523)) (node (lf 9076626847213796245654) (lf 1053941277307781172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906676901) (lf 891813892027105312) (lf 15906676901) (lf 15906676901)) (lf 3342703)) (node (node (lf 14966579355) (lf 9150666008041444212760) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 1026926274868248640) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076833839) (lf 1071965570348023878) (lf 61030076833839) (lf 61030076833839)) (lf 85767007469579)) (node (node (lf 10847144907794593103878) (lf 8634085118581622439964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 1035951066443415628) (lf 6375989319) (lf 6375989319)) (lf 69826438225983) (lf 900819990360948790))) (node (node (node (lf 385055) (lf 1053965465221333003) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 864790089602433076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967070879) (lf 891813890416492552) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 1253401) (lf 819738700165857304) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 8633977046484216512566) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711999689) (lf 1071946878650351652) (lf 16711999689) (lf 16711999689)) (lf 3187075)) (node (node (lf 123705863954589) (lf 8264952078723155656732) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646787) (lf 9150611986836148224064) (lf 1646787) (lf 1646787)) (lf 62129856716849) (lf 900814492534374444)) (node (node (lf 828759099600830600) (lf 810742496027377708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750395977) (lf 8412724223781565628506) (lf 53331750395977) (lf 53331750395977)) (lf 3547567) (lf 105558217064459))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150283) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 8633886968994110799916) (lf 11745468587) (lf 11745468587)) (node (lf 101553310987325458780586000) (lf 1008926171754922074) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260681)) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8633941016587685855284) (lf 12953460909) (lf 12953460909)) (node (lf 6510338081) (lf 7674701293364533772296) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 10805780631) (lf 8633895965198249279512) (lf 10805780631) (lf 10805780631)) (node (lf 12819259547) (lf 1008906378532192310) (lf 12819259547) (lf 12819259547)) (node (lf 16711983305) (lf 891813892429758502) (lf 16711983305) (lf 16711983305)) (lf 3408255)) (node (node (lf 123705863938193) (lf 810733703289798684) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027628456416746422278) (lf 9150666030031676768320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 132507192107185) (lf 1008900880973791239))) (node (node (node (lf 1597603) (lf 1080973870792310856) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 8265042159511796252716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16577716375) (lf 1026943868799320160) (lf 16577716375) (lf 16577716375)) (lf 3293463)) (node (node (lf 3288473613) (lf 1080992560946429963) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1080962874132234292) (lf 12282388643) (lf 12282388643)) (node (lf 140752589553824) (lf 855785093665898508) (lf 140752589553824) (lf 140752589553824)) (lf 3342673)) (node (node (lf 8043492070650799079562) (lf 8855337958876459368472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 8634085132875273601078) (lf 1564735) (lf 1564735)) (node (lf 130307900334251) (lf 1071957878195994672) (lf 130307900334251) (lf 130307900334251)) (lf 900803497418096664)) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 981894678385999944) (lf 1646791) (lf 1646791)) (lf 2023651) (lf 900818890580885556))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 8486484153190006341676) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287405265141786) (lf 9150666050922397696102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 14027071633) (lf 8264843990133075312664) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 8486529193584326639668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442787) (lf 101165136805910) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 4228112411) (lf 8634085116382599184408) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 900825483691229248) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 1071967774337515594) (lf 15906676909) (lf 15906676909)) (lf 83571944439832)) (node (node (lf 12148056227) (lf 1080949679992700956) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 9150666034429723279432) (lf 44535388921869) (lf 44535388921869)) (lf 2023607) (lf 1053941277911760948))) (node (node (node (lf 1663115) (lf 1080983764853276679) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451407) (lf 7305649318299359805448) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 1482909) (lf 7379508360984463310872) (lf 1482909) (lf 1482909)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 16040911075) (lf 936836689329520672) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 35736342749213) (lf 8043555121041219354652) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 8265123235300205346880) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192090831) (lf 1026906483658555403)) (node (node (lf 15503646887) (lf 8634103132980131954716) (lf 15503646887) (lf 15503646887)) (node (lf 14966989007) (lf 1035953265466703948) (lf 14966989007) (lf 14966989007)) (lf 17249018081) (lf 1026920777309929483)))) (node (node (node (node (lf 548875) (lf 1116998269764829248) (lf 548875) (lf 548875)) (node (lf 15772000427) (lf 8043600165833586163756) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 9150612001129799385178) (lf 132506252353743) (lf 132506252353743)) (lf 3195149)) (node (node (lf 1433739) (lf 1035953267681312868) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 8265042163909842763828) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288929) (lf 909801897425715208) (lf 6510288929) (lf 6510288929)) (lf 3260743)) (node (node (lf 10805780617) (lf 7379562404179991855128) (lf 10805780617) (lf 10805780617)) (node (lf 104466222563482) (lf 1080963973643862070) (lf 104466222563482) (lf 104466222563482)) (node (lf 2040049) (lf 999900283486847014) (lf 2040049) (lf 2040049)) (lf 98965106622475)) (node (node (lf 123708011454617) (lf 8264961085922410414108) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512067) (lf 1026930672914759752) (lf 13490512067) (lf 13490512067)) (lf 141303419363505) (lf 1026915279751708683))) (node (node (node (lf 2483134469) (lf 1117002668079775816) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 8855337969871575646252) (lf 130303739125925) (lf 130303739125925)) (node (lf 16510402710) (lf 9150639026026098540640) (lf 16510402710) (lf 16510402710)) (lf 3326235)) (node (node (lf 5435957257) (lf 128651317035019) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 6778806339) (lf 891789697939456012) (lf 6778806339) (lf 6778806339)) (lf 3391835)) (node (node (lf 1279039888305635340) (lf 1008889885857775640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216672815) (lf 8486529194683838267446) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407411765419) (lf 936845485422542896) (lf 131407411765419) (lf 131407411765419)) (lf 83567984181259)) (node (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 1646729) (lf 9150593976835685220424) (lf 1646729) (lf 1646729)) (lf 2023543) (lf 98965106819124))) (node (node (node (lf 110511187435657) (lf 131950455947340) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243499) (lf 981879285223211052) (lf 4228243499) (lf 4228243499)) (node (lf 122060489179290) (lf 1117021358905032810) (lf 122060489179290) (lf 122060489179290)) (lf 3195179)) (node (node (lf 1812127763) (lf 702645113209454616) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 1026919679543509044) (lf 135802505339063) (lf 135802505339063)) (node (lf 195719848542244) (lf 8191246163922941165590) (lf 195719848542244) (lf 195719848542244)) (lf 3457383)) (node (node (lf 6375858207) (lf 1026904286380720152) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 8486403099391829803072) (lf 106115691421881) (lf 106115691421881)) (node (lf 69826572574827) (lf 130854232637528) (lf 69826572574827) (lf 69826572574827)) (lf 810733698323546123)) (node (node (lf 15369347237) (lf 8412697168098940895260) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 1026940568519524428) (lf 5436465227) (lf 5436465227)) (lf 206716307161176) (lf 1116991672695062580))) (node (node (node (lf 81000834017446539126980612) (lf 119855828156506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 8043600170231632674868) (lf 62125695688749) (lf 62125695688749)) (node (lf 12913288357932668928030) (lf 7674593206973476683784) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3473717)) (node (node (lf 10256632915856673923078) (lf 8412526029114077249560) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 16577781959) (lf 828759099465662500) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 8855419045659984740416) (lf 5033746499) (lf 5033746499)) (lf 1080995317913796814) (lf 1116978478555529244)) (node (node (lf 1450151) (lf 1035913684658733084) (lf 1450151) (lf 1450151)) (node (lf 16040714443) (lf 125352782102604) (lf 16040714443) (lf 16040714443)) (lf 17248821441) (lf 1080963973643681803)))) (node (node (node (node (lf 1138823) (lf 1008916274136809479) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670280) (lf 1035947769519194202) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3244303)) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8855337974269622157364) (lf 1466419) (lf 1466419)) (node (lf 141302345490641) (lf 6272586616372495335436) (lf 141302345490641) (lf 141302345490641)) (lf 3490121)) (node (node (lf 10404098780955983101962) (lf 8855301930079440338968) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1548469) (lf 8412697182392592056374) (lf 1548469) (lf 1548469)) (node (lf 1925227) (lf 8191246172719034187814) (lf 1925227) (lf 1925227)) (lf 9060728843)) (node (node (lf 8265006124671624773784) (lf 819740902544556060) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646665) (lf 1117002666804346952) (lf 1646665) (lf 1646665)) (lf 16174948529) (lf 1080958476085461003))) (node (node (node (lf 319495) (lf 119856096297036) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 1008900880974053420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426767385) (lf 1035953267077333092) (lf 66526426767385) (lf 66526426767385)) (lf 3178785)) (node (node (lf 9731940489) (lf 136348502573176) (lf 9731940489) (lf 9731940489)) (node (lf 20669964324) (lf 9150566944242804670516) (lf 20669964324) (lf 20669964324)) (node (lf 15504023779) (lf 828753600967917590) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 10805813389) (lf 83571340050456) (lf 10805813389) (lf 10805813389)) (node (lf 12953575607) (lf 1026920779055136822) (lf 12953575607) (lf 12953575607)) (node (lf 1071986469458493610) (lf 936853188446388286) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008889888743620632)) (node (node (lf 15235113123) (lf 8855337961075482624028) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8855464086054305038408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800679) (lf 981883684142137396))) (node (node (node (lf 1138699) (lf 8456339467) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 745501) (lf 828744803935240200) (lf 745501) (lf 745501)) (lf 3391789)) (node (node (lf 10403111059) (lf 8043555118842196099096) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1035926878798266420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1941733) (lf 101165405241370) (lf 1941733) (lf 1941733)) (lf 3457387)) (node (node (lf 14966595743) (lf 8855491081263790243864) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 900825487046672448) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574767) (lf 1071961172301512766) (lf 69826572574767) (lf 69826572574767)) (lf 900805696441352220)) (node (node (lf 1368103) (lf 981870489130188828) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1117012562409111628) (lf 5302214727) (lf 5302214727)) (lf 2105533) (lf 900819985864507399))) (node (node (node (lf 94567664820362) (lf 1035951068658057312) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695672337) (lf 8855256909476329340980) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101321423) (lf 7674638242969750470664) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 12282159251) (lf 810731504266543128) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 8265042165009354391606) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 891802892078989348) (lf 1892581) (lf 1892581)) (lf 3473785)) (node (node (lf 87046201075363972919820304) (lf 7379508363183486566428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 1008911878103760960) (lf 13624729795) (lf 13624729795)) (lf 1080995317645164718) (lf 810742500255236140)) (node (node (lf 1351817) (lf 9150666010240467468316) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 128651317035084) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 900825483422728199)))) (node (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 9150666044325327929434) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 1053968765702455398) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1482931) (lf 1008905279020564532) (lf 1482931) (lf 1482931)) (node (lf 140752589668560) (lf 8781388846397831544844) (lf 140752589668560) (lf 140752589668560)) (lf 3178833)) (node (node (lf 10537361555) (lf 8265042148516679974936) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 9150566945342316298294) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545428901930) (lf 101166478983210) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819738698689216523)) (node (node (lf 1335331) (lf 8265006121918684200988) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 8486484168583169130568) (lf 48933703852041) (lf 48933703852041)) (lf 974899) (lf 94566456066059))) (node (node (node (lf 1368199) (lf 123154631229516) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1116987273641558060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376087627) (lf 9150666049822886068324) (lf 6376087627) (lf 6376087627)) (lf 3326241)) (node (node (lf 10805715081) (lf 7084252369413516525592) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 8634085131775761973300) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 855785094336987158) (lf 15772475619) (lf 15772475619)) (lf 3375461)) (node (node (lf 2214846487) (lf 8855419023669752184856) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 8855491097756464660534) (lf 12819292335) (lf 12819292335)) (node (lf 15906726117) (lf 108863999901766) (lf 15906726117) (lf 15906726117)) (lf 1053925885017407512)) (node (node (lf 55528894341157) (lf 1008892084881031196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053955576127045770) (lf 1035937873914544200) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2040055) (lf 1008905281906409524))) (node (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1026915281496997932) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 828750301493461000) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 1286291) (lf 9150359763266782461976) (lf 1286291) (lf 1286291)) (node (lf 9076653869361651826838) (lf 9150666023434607001652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 936849888300892192) (lf 1892455) (lf 1892455)) (lf 3375473)) (node (node (lf 12819095703) (lf 1080947481909264408) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 1053947873035124800) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438324303) (lf 1071967769371279434) (lf 69826438324303) (lf 69826438324303)) (lf 1008892084880637959)) (node (node (lf 10847144912192639614982) (lf 8855446047466539712540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 1053965465221333068) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640414) (lf 100064618446902))) (node (node (node (lf 647199) (lf 1053965467436007520) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 8043645206227906461748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008928926708908190) (lf 936849886690279432) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408193)) (node (node (lf 18143619768329) (lf 8043600154838469885976) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 8855337975369133785142) (lf 16711622809) (lf 16711622809)) (node (lf 2040039) (lf 828755801064947750) (lf 2040039) (lf 2040039)) (lf 3219847)) (node (node (lf 123705863954585) (lf 8412526031313100505116) (lf 123705863954585) (lf 123705863954585)) (node (lf 1876163) (lf 1026926276613275712) (lf 1876163) (lf 1876163)) (lf 202317723713616) (lf 94563100622859)) (node (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 8486511200076538052698) (lf 62127843418185) (lf 62127843418185)) (lf 3383707) (lf 981890277923356683))))))
set_option maxRecDepth 524288 in
private def p26292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc33446f5814e00bc10f86f48cf3031c20c42df8b8e0b6216bc2d70b520b7a0f0c1e11c1e0e22199c6790665012e019804a8deb016470546eb806e1baa274c04109d117ce01c85f28ddb04fc6fd46e79b2e10b2075c3d301d51b7609f8e308c9304fc32446db87a238da366c0591c7101260198048808b00cc02240478066011a08bc05b022d076e01b81da80df0164037420380ba080a08cc05b02310e2601c838880d7016403543b780be0eda1c3c039070d0e3601c838c871700e41c541df806e077a0f0c03703c103b601a80ec81df00d407743b580be0ed2036c05900d901c602c8070840b017410246c38dea1b3233ac6f50ce91af637a86c28caf1c0432b46318e0218c2355c6ed0d551a6637e8e2c8d0f1bf434c46858d0e1a12338c6870ce11976343865c8c6b1a1c31a46bb8d7a1aea34bc6bd0d2d1b5e37386d68d9f1b9c36746958dce1a52362c6e70d891b4638286d08d931c14364467d8cfa1b7235cc67d0d711a9e33e86a68d6b1b6c35a46ad8db61ab231ec6db0c79190637f864082e702ac01981729caf16fc2e9425f80ca097a1dec067077901e60308078877f019c1df43c380ce0f0a0f4c03f03d108560328214872b01041ca40fb807a03ea02ac03b00a9049e03181269acf00fc6b34e55826e01d2729c10502e9043601e8153021a03ea0b9c173008937b60a9803d020e37b2025c493073e012a728c4c50051393e1148e098cde196e373865a8c9f38243274e4d816e37da03ac061017201d235bc45108fd19ee063841a86d31adc33d436186d2175c1b04cc39a120b0c66146298dfa18a2725c059014e087c017806a9c93034c0144e4782a6027a722c391085d1866131857883bb00dc0ee40818c320202721c0b71bf939060648e3f87ce027a71ec285013d38ee34486009c331ba4343868506993806345869b8dfe1a6a346c06504b2027a30bc0811c0203b2309c0810c26185c37e86ed0c021a340238009070d012e0258e1902f1004616180109c7300ac0374e35879e00cc1b78e349c6f00cc71ac39b0711187630e80809c67020430986fd0c020122718c03301fe03b26c9c48d1b2538be30286a29c5b184c04046eb9bbe07722d2c7010dd61692715c0ad1bb91b9601986e49c5302ac6f5c03300951b9601680448c9303fc05582470021189e01986e481d712342044011806603ac35b864903b600440038dea81d700cc304862701d519e636d86789bdf02046f781788ca71adc3294e27835208f2349c67d0d25185630a80809b2702042048d930c2505ce70c81729c4b1814308420180ba0802711c18f094d388637986808beb17d43534e1f8b621732357c7010d5d1bce37a86f28c37186c0404dd19ba20ac270ec18906cd1c0e38287031bad386e1fa847e859b00f40af82cd01f5193637e864c8c8f1bb43234e198c76181637686049c2f37442e6465f9ba61732307c6ff0c1d09f632f827c8bff17fc38185e29c2b35c435f4e0d8c8a37fe37f864e93cb06241b5407780c202f403b4643806e38322fbc96b130206fc4f243c180ce0f8c1e045f5810217dc30e45f38c8619242f985f50c021a446ff4e138c2e02026ffcdff00913846376868c9c1f192435b86909c1b06940ee40eb808a00140754e0b80d609ec3078e098dfe1982703c0671c0b0f8c04f4e039c020202311c6ed0c45380631186ed0c2d199e2fa86669bff00241c44dfd80c201da30fc6fd0c3d37ee01a802d015603fc372c04501021b94300462d8db618b26fcc3a5070537de03080749bcf379c3214df584ca0b726f9c6fd0c8518ae37f862a8d131bf43444df18c6e05d26f7c6e50c6d37b606880fa9bd703ac0228de98c3e379e37e86009bcb17d43244de3831212926f0c7070da71c043694ddf8c9202042fa861a9bbb09ec32fc0810cbe1b9637e86128bf717ec3724d758b62373c2f046778b6235d22fec5fd0ced376e0d881b30b59373e6e787029bb303d416e4dd78b62178a6eac5cf1ba70acc6e8c6f10cd71c0433545f98de617e434083489b9f17fc37785ce9b9b09ac1a44dcb8b8217a417585d29b9316c42e74dc7835600a26e2c5b90bc5370e0b8834a8ce71c14339466d8cda0d2c2fc86809b831c0c38286689b7f0a641594dbd8bd20bec2e94dbb8312129a6dcc5f90cea0b1a6dbc30f06220aac10a4db58c6636ce37a866c84bf097c10a4db18bbe15fc210c7030e0a1b7a20bc417011610826d7c5b906520b126d6c30f062601940d482610429363e1bb8d8e9b570bcc6d4c31d0579369e0838da581a203a26d1c3190625368618f85da9b3f022c04d81949b3b01042e183948c4b00ec05f810f00a913be36d862489d30e5427484ef0b59366e18b829f057936660488097005106ae0d581ad0b59365e2e1842b00820fac1ca46b187ea027a0cec6fd0d61065e0ce8087032d365606282949b271bf434f4d9184ba15da6c7c06707d60ef26c6c4970bb5362e2f785da9b1310b421585c31b0d360e03383731b05361e1f28041074a0dc41ca4d858076030c1d680549b070f8c1de4d818b6a10d42e74d7f864a176a6bec3210bb535ee2e684cf1af31bc4360c7010d8135de2058413013d35d62e685e11ae71bbc6b8c7050e0535be2f382f10ba535b62da85ce9ad7167c1584d6984ea160a6b3c1af04be07a2111c275044535961ff840517c5) (q (ReplayFast.packedGroup 6 0x3ebe25584cc9f5b06fc2694fab89ae0e0a1c4c53d077d001e00a800707111a2e345806c9927010401d8c930736356a39ac735080a1d02732c2991cc931b6020803f00760e641cf8c6c9f533b447784d638126010401e8cd11ab20b0c2708d550dfe358a7d3c041007a10ba6d8c5b70aa236c27d2c041007a16fc2174fa39902040462b4fa1812602147cfc19b064206527cec097010a10627cdc80b0652228a7ccc03f007a170415282dc9f2f0ca46e28f9586923e4e342870c9f230c541b342e1854a0b827c7c03f007a0a7416e4cdf807a00ec6628c7f01fe337a7a5c097010a3d2a7c6c6070d1e0e6c1c38009008d3e2e12386ea8be717cc0ee4e5b880e396c3514f89816e01527c3cd9907290fce1f983949f0b022c04485789f070dcc1de4f818636176a7bfc035029a186a7bec37b0b593abe75785d09ef716b4295c3ef0a560dec1df4f7985ce0d9277ac3151de93dde43c83829eeb1bc47b9c6c109993dc618a85da9edf16cc2e54f6d8b8e16b26d0c5ef1b413dae2e082ef0ba53da625684cc9ecf171c2164f659eca1b14267859d0b4637442e64f658cde1bdc7b1c2b50b3e173270ec5d90baa38727b0c5d91ebf37f409d4f5d8b8e10a27adcecf05653b662568ed90a353d662a684b30a353d5e194834a9eab0d8c7a9c26b0b013d4635e86e29da33b4436341d380c201942a381d3047d32ee65d8d030586348a651c21f19453d3e1ff857e9e9b019c031844e9e97162c20f4f49831e0daa7a3cd710bc13d162a185da9e8714e429d853d0aed3d062a585e09e731b14337428f863e0184032828f1e713cfe17c82f301d13cf6190806100c63cf2722c5c31c893cf60c4813a89cf139c2d64f3786463cda79dc2ff1cad3ce62a2823c9e6f073411f4db99b721c2279ac2c70bfa1bea799c06700c61142366c02b008e38943664f3180c2018c09d4eed863e3bb2797c5bf0bd2174a0dbc0f5085a10bc1f88e88836b06d40db85ac9e5b16b40db83129e570174122861a9e5301dc1928df69d130dc47444f27819e185a792c05f07b21a62791c253029e384a790c5b70bc13c7e0628155013d3c760628f1b82ae027a086c10d02aa064c07383008e071c0c3774f1989a63c5e6bc85cc9e1700f47854f15895a1342789cf09013e018c1894f119d3a1472787c5811e1b17ec37b42cd9d5e35b2086c1550326066c2df85e70ba60c6c786810d060e0b3428984ff085a10bc71cc3f11c710436786815503260c6c189811f068602740864e919d220e1a1bcc3bd0a7504362df819b0bce174c08683789e1b05547724f0b808210aa1bcc5bf0b5a10bc1bc851309d1340601583c700d91a1e22283b48c1b092c680425184b60d0a08bc145022d08161ed851904a202a41e3806d0c1a193434383b7002a0812784c06504c2027a30bc0350c2d3c1e10d81a504013c160d1821d04013c0e2608f018b8a16b277fc08b011215d2327c24504f6193c1004edf848a068c10c82029c070fac76f40ef827e380c0774efd8a3a3bee19381ff06193be61838e749def36cc3404ef5866e157e152830c88cf119c2af85de9de73bcc1b54edd831e3b72779ce41094d3bc625584ce9ddf139436486be9ddb0a1c1b54eeb839a0af2774c5e90bb53b9e2a785e09dcb09841a14ee388e60efa770c53d0bb53b7e1bb83949dbb129c251836b1c820d9276dc5470bb53b6626686bd0da93b5e2f285da9dab06fc11486591b661af4769c2b50b46134275ece9f1d7a0f2a768c67105613b3e2d184cc9d9b0a7c1894ecb8b8e0b6a754c5eb0bb521e62f58411094d219614c8329058d212618e85da8ed31da475488651092116443c8ec982463b1e238844c9d8b171c07a82da9d87083c6d1451f8a9e147a760c4b90a653afe0c483649d7b1b4434e4ebb8b8e03d42164eb98246113275bc6f10b9d3ad62f685da9d6712f425d80289d630c642ed4eaf9c420d2a756c18702fa027a3b4c76908ba2122755c275044d3aa622a88489d4f19741144ea5841e14d2751c20f06193a860d482149d3f017c02e86909d3b1bcc36a4e9b850e0d8a74cc3e7082a027a348c4ad0a41003601b86911c223794709800d03b93a5e03080b9013d3a5605e8df68d17183c3454389871238ec0244e3f82ae031c71f4e93897e14ca748ce3b008d3a3e23d844a8c7301ac31c81749d1b042c07d4e7f8b5a06ac01484bb03a939a6238844a9ca314fc7344cc3898e39421afccc31a690d761af835d0bb5379e09b8e7e8dcb06843728de703b53a2e14e82bc9d130e9c1ca4e8787a61a62742ce2500d93a0e08580e89d03058407d4e7586860c6c73a4e7f820e064a723c03d1c8d39f62cc85930bb539ee051802b008939e604e8418822f033c08b4e77857e0d0a73ac2a5062539ce19d809e9c83096c0b18e409ce3058c3584e6f8aee15d425f85389cdb124c20345678ace027a31cc60f0c7139ae1fa8e308d6309a43584e69897214e2733c53d0a713996158866b0cfe0d22731c3e5083116562ca85910bb539861aa85da9cbf009c1c14df18d3237c271bc1a51c6d39760d581d49cb718140244e5987e638e61b883949c6f19341024e3184d215da716c15f0477034407d42378476176411b4e0f8d3e101a705c371070537ee2a0823c9b2f1a141a5470586ea16b2380c1490d311bfe1348342859b0b3406c83128dfb) (ReplayFast.packedGroup 6 0x37b2642c4530f6931de29e87c90a861f0c63ace9f0daa1af47b44c6f80b2017463787cb0a8a14f42a187750f921f0c74f86d90cba089a637c05f00ba31bc3e48c750db2197436a86bd18de1f2402c805d044e1dd42a38f690f8531d628f87d298df016402e85410eea089c3d886590cba1af4374858307fe1ea463785010ed131be29f8faf0f8531a618b830c8c27184c001800f1d21319e74e85ce821b0d4c08645f3853e0c5c187457387de098c2978572800f001c2f94c6587ea058c23f4c6197762efc2a68bc4977715442a78bba8343068412981da98bb16b43828c5b898600a2388c5b10e210fce27683f284bf06bc12f4c5982a602e46f348b587da112423f4723864a15c62f58d20859703441658e8c8adf15bc04e85708e2f083c11c464589563bc42a88eee8c8319043224715875e0152389c5b309563dd42e647119b9e177a37ac449024d1b9610086531e551a3e13a834c82cf059c13d46499e1a15fa037c21f00dd0fee0d081da8743154427142b98aa20ca4790417382e60e82008c0110223117c785404587363522018c39f1a79004601883fb073a0e6c0228011057235746a48111094d190e0df82b71e72134a15cc0110571125e04b80850d1d0ae61cb801b05710fee022803100220e5c020801b1aba0fec1cf8f4b1a790fee020839700363d2c69f41b7849a190a077c5c7036d0046020801107f603bc324849703f234b2324c04103f234a41cf8d2a87f70e6c1ce83fb092e35646a443fb9a9a07e469840118bd60e5c04b8085007e00441cd839d07f6192420d8d608c9317bc04a8093007a126c24b8ce719a2192415f82c3068635521fdcd1b092e3462008c041007e03bc0088d17092e1bd2077cd3f1a820e7c24b8d3c802303bc12383fb015a010400881f519ed0046081839f0dca052c00846e58bce17bc04a809300821c4c1a186e51f560bb43a246e585da1d1a077c24707f602b42f385ef012a024c02080ef0e223164081839f0dca0afc16183430e251c460d08247015a192438886ed0e2a1c5c70f8d731b890fee020803d199a333c1cf8497199503be12380ad0bce17ac2f7807f01de22d439183fa916b17bc04a8093008222d462c810300221b9473b871298b3356c24d8ce4916b010401e8cb50936333a391c247015a17bc04a8093008200f41a3871306860afc32486e5020a3332389cd51092e354a1fdc80d101e204c70f85b10aaa35cc2ef40ef8bce17ac2f78041073e324c1ea83fb093622d440688b119ca0d1c33b4031808a0e5c020803d00763c2c6ae8e370062323437a8c8b18b207d463381a11f4217bc2f585e7093607e46308c75020202cc39180ef068e1c441fd880c81df00ec0208095012632141768342806338dc01d8f0b072e006c0778c9107a207d46348f4b007e00ec63881a1007a317404a8093006217bc2f585e7093607e46328c79027e02cc123871119120d0c15f81db0c8e384c38a87170e2615f46ba4711848e04fc01882c3068e076c3888dde81df38dc01d8f0b072e0254049803f007a0e646378c5b1f4217bc2f3849b03f2318c63b81010e463eec0778c87101d3eee04a80930076204c643c34705da0d0c64340ef816200c42d88e1f0dde35c42ef85e307be0d1c38880ee8e471c8c3a38745068e3eae3818e1e9f43006c7a5c4a702220ae67d585da8223044400c82b9027203a271bc041007631f4640839918fd37ce32086609ac7087c13e4d5d810a0e5c04b841b00363eea690c5450bb5344e2da8cfb9c2e36fa34bc123054a0c3a170c5c705c101160228fa50d2e2212636c6f1109f19ac6df4697872e006c1c1869710751bd6020803f1a2a31b468946978a0a13dc440887707fe16cc2e686f70bf615fc2a888888d1f165420d455b88923e0a005c68f1c2213bc709800b01d9011624080451f4a213c690839700763e7464841dd8b4e10ba0b9c6970df101167de884f072e156c1ce86f50ba21be437d86bb0d0a125422d81f5012e021420c80ab007e00f46688d1919f603fc09f802d034201140b98601068a37cc0ee834904a600426acc1f91a5d077601f8d19007a3344123864903ba0afc6b146f58ab60e747de884f072e3e9404b8085007e356420f8d1903ea33ec01681a103f234bc05682470dea1d1402286e505f20bb43008d631be6077237ac03f1a32091c01e8cd10126021407e80ff19ce06540cd8129026e0d1437a8cb09ab3156c4278fa509f622846ac8505112e12ac7d388b70b5e177c7b987069ab30e741cb8097010a00fc27084191a31156e7d2855b1a4310c4219874501c6116c3b7455b9f7a3f0c42783971f4a025c04280411ab2107c7a585971aba34ac7e288a103ea141467b855b19ca04447d085948ab700b4020803f1a2a1c540568255007a333407f86ed0e8a01142ad82f50c0222a471b8fb3041e34827e2c041007e34546ac85971a5600f466685d10de21be433586bb092a192422d82c10b2a0acc15c831b0e993f0e2e18fa69f8317b47b84fbf8cd60ada7dec84f072e025c0428fbf0082213c1cb8097010a0e747de4fbf883235227dec4191a79213e1fe8405072e006c4278fbb8a0a0e0a7dccf750ba13ede2d885de81df0b0c12980ee9f1706847c54fb58036150c1c14389812e006c1c443b586de0ed2793c1451e4d3ece3cc87cf037e225a7d8c66b0561))) (q (ReplayFast.packedGroup 6 0xad479c8ef0a07f0f8c81ec373077d40ee0df8a46a07311642298bce87130e247e98e52a06f116c5135035956e11545545033a06611542298be2a067301422c8bd6a0632c7c5b883291845130e2e284c30b5940be607845318492ab654f84551559097e12f830ca05b0c4c187826104292f965f2845308b22f625f2cbe508aa301a1c4c389200940ae229845916b140a65ed902188aa2ff2802c37307853fc61528f6c8d7b0c9c188448f8b560c321c4c389091e3f042a18eb90d7a1d6a1c4c389091d3f866bc85ca87133f042a18eb90712405435ecfe1204d0e262f690211fe23f042a183890a8a3f5c75c83b1203e40742d886bd200a40a422c8969131e3a360df8e8ca05312b44b281bf1af51af6814845912d21af44ed50299386259435ec1bf0d793fc67e08543071215142f68fd71d7240847f8502786e60e0a810c3731fbe0efa7f8c45b08ba2f9480f845b08ba28dc0df83b10d7a2f748028b071d1b0a644f4c2b10cde1b147b446bd8d7a3fa2247c44d1d7227a4247844d1d72406c1d8901d09e64084746901d1fe23fa422c89daa043117422d8e7717b9123e2268eb9091e27a680d875a8bef27a422e8bec891f123c75c85f7204140962e185ac8bef113480d9025203e1c4c7fe84fb0bed409680f845d08b628dc811c1bf1ffb3ff47b45021889a3ae480a901ba0360efc013801b1c91406e2f58fde9fb30a9419f830c891f15147ec8eb9091e1d6e3ad89c908b227823adc45d08b62f8a247d01b0a8a3f6475c875b16b615147ec8eb90762407473b848f204616c422e8cfb160d123e22c845b1316120e1948487091e120c1a58f931b89121e1948d6d059a1bbc2438d711b89407e80f845908b627025add02116b611744cf502188b2116c4cd475b8a8a3f647eb8eb9076240743ad8e7720421174811c4fb13b5408627d8bdca03f2f6c22e89d88eb70a9403383b108b2116c3ad8e771faa270a80ed01d17ca11744f1501d88b2116c4e5501b8a8a3f6475c9015a02a406654f901788ba25f280ac45908b625e2809caa108ba25fa7eac5c51faa316c2d65011854a17042d645f98bf21732807c343061939de2d88e771fd140361948e649e2f3c5c7b4500b960a0c9c2af4eb78ab216dc2ef45a58532169475b4fe583ce3f92804c2970619401e10a830c8d7b1b5435e8ef0a00b17140338ef5036a3f540144fe18baa3f82801c6c90ddd400625585b31af537361938dcc9fff0a4c1b14ffd9e720ada7fdcf951e513fe604c81929f973f2c6b64dd1853237442e74ff784be0b9c34e4ad595c6156456a4ff58b860e442144ff38b6617327f8c9cb1fd2270a7f7c18f09453fb60df82b49dd30c547744feb837e0ada7f4c4b30ab2146a7f3c315054a0cdc1874fe58b8a1a727f1c0110fb13f86208849e9fbf0f8c24f4e9d86523a727eec4cd1af237227edc32706913f662f58eb09faf04942264fd5854a3c0a75ecebd15b93f4e1bb83eb077d365e6cb870c9fa3073c11c4fcf9b460c340ad81269f9b004440c4fcb85323742643cc87085513c62de84f09f93170c2784d5b863e356a7e3cde70b9d3f162d185209f7f019c1b98ba981be00a24a2cfbf175210dc4a24fbf886210d44904fbd81360d0a724c06706e639227ddc16905993e8617382d69f1b0c7c7744f7581a603a27b7c01110613d86008882c8ff300443fc42cd86520b327a5cf6f15ad0ad614c82b49e57179c2ed4f298b720ca42f04f238b8610a2633c5b318ce3d6278fce5b1a6334c43844eef8aa235d216dc2db1d83056406b81269d7b0ca453a4ea79ba2174274ec66d1b7d3a362d88e778e1e1b5272dc5b70aa2177a729c5bf085138de53d832914d52ef62a78559177938762a7855915a5379e7df86f09bbf00a46e7c2ad0b5936d62f584a49ac30a3412047038e06173a6aec54f0e21356e143824097772eec5e04d599ae234b26aac54f1ae9354e33882b29aa331b46b64d4d8ce236fa6a0c51f0a9e34f636b870b0bc134c63798e1e9a5b154479047a780221e9a694cdb5056d348674e851e9a3710142c1419982a2066268bcad30ab22b822bac2630ae933de0578e5a8c73029431c404b815e012a1d0c5b70741339e0578f8c99cb00dc7914cd18156394a38bc5410e2d01be017806e999f096c78f40eb816603aa45ac15d116933360ae86f499970ca46e24cb582c61bfa649c0bd1e5131a614f8c68991314fc76041d38646074a63bc5e71cad0bf617e8f2e906b114c22c883498eb1d8422e883c98df1f246fe400789c2001a3e4c0890116085401383be8f6b06fc11447a98f521e3c29f87948f53151c2a088908e1f1bcc2e646b19d3e06fc75386d88d3b0a9416c42eb8d621ea463b87cb18de017c02c87b107fe0bac3d182750eea151c2a087c31d7a1f22175c7d318de09ac3d8845d0e9e1c3c3de8e1d064e11543da82eb0fa23eac1e5c45f1d710bae3d8845d0e9e1c3c3de8c6f04d6387419385d50bb206241b586b10f5231dc3e583ff00be016417584a30f42117c1e58dc51ae21a72358c6b10f7a1c3e22c87b08d6331dc38787b107021ac42a4470f8a8e15043e18c750f911ac66378c770f9615043ba82750f463224135870f0baa015c1be845d0e9e037c0c48e1d0052129c2518163098e104c2058f610d623c24224853a99171af42674c898f6a11543d84c879eba) (q (ReplayFast.packedGroup 6 0x3efa62dc5cf0de21bbc3698d710d2212d46eb4c05890e0a7c8364be3890e0a5c4f4c1bf13d1121e2438be32172412a5f1cbe31fee12b424390b9218e4184268905e97c7121c860906117c6431c82b90c117c913062608c5a97c7121c17e90c117c63012863d0b9090e039c55650c18636048c79685c721893746091830e890f114c2434d818b86317260ec1ff0da6429a381c5b10e05121e86090b901c6432c243843511ae408c49e4487a196121c85c90c11b02292460e81bf0b6237447fb8b1a9b03121c7fb90cb21720c6c07190c1201643348648a0f11ae360437886ef0da635c477e90c7148d43368648a4ea197121c7fb80e721722acc18d8ab901c623ac860900b14de360437886ef0da635c477e8ab1218f170c796811b01f6427a7ffc249016a3772746c2e70bda3ffa243d0c101ce0c6c24385c701c63cb40918e8d218e42a40df90cb086a3ff449e50cb8b6206fc7e350c78636121c2e38f2d02462f92746c31b0b8e3cb4091906c890f430474690c7218a038c82b8a1f141e121c46b4fb1837e3ec2864c4ad09a23c82863ce8d2182039c8628a7f14de038c4758487886a121a746d0c7218a42a48628c1d1d1a2c82268c1bf05320ac433786c509a1431e073906d218b0c6c75c90bf824642fa861c2751ad212441a650c185fa40cc85cc31b024642e48164e4f8532393a85fc47d1dc942f60e38028a17735ec0dd8daaa173048c0138eb9211f11ec84750b78cae19fa85ac4c1204942ce22a8beca15b092c13e45a58b6a1692810c5cb1af23c5217ec2fd209e157c5edcbdb10b640827a3cf470dbd3fee194854f1ff50bf682782fd10b6412a17ec0e705fa413c830902315591ad604086b508d5097e152825f0d393e5613a8f94a0170c6c011900a85fb0c6c09185bf1d723cb423d847d0d6e0a9415690b305fa42b2859ceb90636048c2df8f2d055a0a9423d847d0d6e3ccc6db8089215a0c6c09185bf1fa610bc6fe8107027542c61558fbe9ea317a47a850af8aa233f2856c0fb0b7e3f4c21750ab9c2a3c52827c55f10b640e4229885b01ce1164827906d204628d2854c4591469393e0df8e4e9a7b34f4853c4ad0a393cb6796902c9ea30bec72b4e199c32160a77bcf510b05370e6e18ef705654296091902708a1428e0918450a1431c141c1509f885a10bc1f8847ea13b17ec341509b813610625f1c45517c541962a78c009cef419473b50998a9e3ca2772c3131dca0c3a84bc2750b011b2636486dea12b09cc1368080a127153c2dc85de9b6f0d0c6db509187da0efa847c3bf08a142360ff851c9d8b0ba4762508b8a9e15fa844c45f1d6d421e13a85f89e233c442e64e4f9c9e0ac26c4cded1b1142162d98ad68dcb0234372508380221c9a00bc063002e41aa840d009061941fe031801f20592cf62d885b50b662cf22afc0e70abd41f6008905d902a116440c47bb8f7e1eec82e455f90b6157a83dc43111cd41e62008405151541de21b8a8ea0eb12cc2a6851ca0e71164555507188b22a922afc55f20df41b45564f4b9b923d2a836c45908a62a72835c30f06220194804506980c601941884f31810602340cd8f30a0bb0c6c80480292017047c816500985560ab40144f2188b2114c5824b9b84ea0d222afc55f10b73ae4091845110770fb481e46bd88b22fd2324c54f1f6d157e5f286bd1e42157c827883b20660e04324483b90b620ea2afc6bd1e420e04071845f0abe412c8048c03180a24e45cd854f086e1c42804d04b0d7a3c8480490329e430dfc2df8fa501be20cc0148d99011a11fa419c2ab097a16b235ecbe50d7a3c84229845917ae20cc41b905c9e430e0435e885b209e1926229845917aa402c5c5854f080a19246e44efd8966156477e8f20a0cf10d421880e3124920ee18d883b2065402e21a900aa05705941b0500b81c624b242dc5431f8213cc18d904f08a616c422c902b17a212cc2ac85cd0de21bbc3698d710a3a178479481ff20151af635e8be49077150c76b46bd8abe412c41d8c0310be216c2a78381179a2e6c1ff86bd20ba3012831cf950bc120ee825900908aa40cc41d883f20bb0e041bf8e5301be41742df8029055616b282ec4bd096e3e1a804c55f0636417422a854f146e387c33b8c010de2412419382190cd607fc80482b0a093153c37886ef0da635c428f843f1f6d30067878e1e96cf15442bf455f8636412460085431dae30142d88fc116ce13cc2e68bff0de21bbc25985590da635c428e8f211e5207fc193855f1629412618d90490a863b5c83183b320ce2f8a832d0651c3d419e2d883b309e62f742e690658dde35c421f8eb6a0c7150c76b903309e639dc22a8bdc928f10dc07189468dcb02640b18db68d7b192470f44b583fe1af2233c54f0b72387c33b86f10dee1bbc19783310da617ec6b8851f0a3616042bf8467096a02d437250619486115451b505f962a1154583505d88aa2f827fbc3371dea171c7fb505b8446196c3418348a0b300a41558c5ca0af06fc2d88fb0a0ab16c42da8b42a0a709d40df8e649f63387c6bd86f10b463ec21c4c38920094146825904f88b241362298bd2a0973004824c45517bd406e4c1845d15490e261c4901b08990e2675c8389208541162a28eb0a0874114821504788b22e4a822c45b08b22712821cbdf08ba2772820cc3b14c6310c5a08f39837e) (ReplayFast.packedGroup 6 0x3c342e6507f8022140440c506d807e00f4833c5ab0b4e0b727e6c5131f99415685381bb03fe08e2751c3191d453c9e13583629dbb3a94107848e9d4b150475246458b6e1912673c3d119cd159629e85649bc717bc6f1471786321c5a037c0a700dd35be2e08d6e9d2317bc76e400b806a002a36ec0ff19ce0e6c27786dd00260014748428d80b63c9a141c28d0506027a775c3231dd5014e06180530835413e4c9845d1619410612e8f1c9ac301cc6b0503581ee10bc6bc842ca01703dc16e4fb3859e16b27bcc06300ce023435b8f4c903b16a484f40178636018c032808d011e39d400b47378e6e10c421a872a8e6f1cdc21b881c9eef117c2514f4b8b8e03d42174f3588961144747815d013d3cb61618cc89a6f3ccc69b80289e2700a408f906a9dc70a9467c4d1d86363aa22b2c5650a6933ae03180650625328e68e8ca319d5375e0338dd69cff058c1874e739a3e3db2090c1210899096612c825d0a6939c6043909a9bb30c9c33b415982b2035c07d4dd786e600a2336c66d056136de13485789af30fc41ca48658b7221926bac29d1ed935161dd8c889a6f0484847844b089a0efc0908d988dfb0ad437e8864823b04742264d318b623cd46e44d258b8a347c2d642a385420a8c0144d1f854e0aa40144aeb95da15645754cfd9a96177469b4cf98b8e3762676cd391a4a0d1c67046138072184a66bc11d08a119d633a8708980b01cc09d4b858b9a387c842401b864a12e42a0820f0a6a006c5c28123089a0c4413481631ce92f6e6988fb694eb01cc11e401b8972150410785350a720fbc03387bb003616a453a8b85841e12e42a085390a6a2b561f78f82951b0ce47394a758f760c94091844d06223e9c7384a3d8a82368200dc067064a368c186811b02460ce404f801b07791eee1928073051a08f23bbc2fb18ed1cfe1938ee68b4b0fdc0b284a68a1b0ca433b444193d21c1a1e0c2fd06360f042f785db0a920bf418d85ef0bb63cf40c48879094e128c20784151cfa16947da873e878314342d482ad054a038c53a83c10a1a110415582ad06fa36641df90a314791106073850d055607541e085c9054a038c18082ad0b5233cc3bb87bb088229d61c183710f6710bc740842888830bf42e482a501c60c0415682ab10f20df409890091b320efc5c28cd70f6611046a247bb81ce0f04286831b0a92176c3dd85d10de21b04546477780ca01843bb8d1f043a32aa46cca2308aa2892286c8d90a1a29d2546cf69185d143617e831b0a1929d617e85eb063633e43c34a63951a115454548d98782236485c8a3d940e3d940df8a3d08aa2922503c5d10de227a63608f6891b30f0407388d9217230bc256900b063641fc2e38fa718ba13346bc8f4a91b30f0407388d914ea2b645438a070b6a172c13a86fb0d0a3af41a448d98782039c18d90b90f122364376cab50a33115455343c181ce14641e0829705560a94071850f03aa0c046798fb3180a3efc6a290a30dda298c0df8ada8ddb0ecc55b89e914990f0617e851906360f04286c5c71e5a1c140988f768783039c28c82fd0bd6143407190b920160c6c83f85db19f20c0443c84a3094e33847b085a5078216146c28e991b0203ec6a28d4f1902090c5ed8cc700be2b541ed86ed1ff9143628685bf214130be5528b4188aa2aca3c4cab908aa2aaa28cc0e705fa0c6c6768789054a41fc8058ec90b8e3db47d3870520b2132473f856f036a0f0c28c8a6315b6312c6278c43037e42ba28cc519185e40d23c4c0e719da0bf47648b410f1240d267cc31b02fa04c477247898f123ff422a8c0499db0bf418d85491e5530762a68a609283250422a8934970b3ae4771845096832d045c28c4f0652307262dc089010e0d0a617cc05037e11545264c1d94c62b6c5a08c4b20a62e1228ccced19f2146467e4c05947e06fc5544be3881e1054789451b895a146a5edd04115b52b7e17e8aad8bde062418d83371ef1295621f851a94a742f415e495986520d2246cc54f1aea372419386f1183a0c32456c54f1e1e37223ddc2fd0bde0a9418d81231d72114423a849b00ce04ec6db878d811237f23c4cb71149a2c7c60f903120a51e1e2ca84a68e7f027c19c83668e7b299c0df8ade8dcb0bbc63b410d8306043235ec077094d169618d811b0dc9157e13a9062890f0ca46cb8f2885fb157c17e904f17b5110e22c8aa085fb0bf42438297053e0a9435e8443157e30bc5298b27037e0ac433886fb08cf16d42e644438d7a121c15682ab052e1cfc22180e308ce27a43c4878d11b200a421b837d144d119e243844301c61cfc35e829f055623b43dd843706fa2a3a221c8ad0e7e1af424382a50e7a25643c38a11148629642da85cf0de21b4c2218a55146e0ecc7f484fb14a1110e25685a51aba110c2334959837e3f2c82f473d915a1cfc35e8487054a0a5c18d81231d72114422f83b113d21cf2456c6bd090e0a7c55686bd090e0a7c39f82a514e216d4562831b02463ae4228845f0762316a39fc2fd0d7a121c14f8ac317c6295a39eca1114b216d462d46bd890e0ab415582fd1bae1af407188ad20ce10d41be873d0e7e4022456c8ad11522564014843306fa2f0a35ecdd7090e301435e82a5052e41546ea46bd9bae0bf435e4dd7890e0a946eb8c052192412e22990a8980b30146ebc487055616a409184511f4e)))) (q (q (ReplayFast.packedGroup 6 0x39bc29b40178042005a7e0c5d7054a33aa2a1c5431f813d0e048808f00ce01947a15109825605d2883c0210705436634990d89d9b0c541884e0d80ca018c18b8ecc836f38340db51058a8a3b5a6a9cf691e2e1b1c2cf8d529fc33f847b449d793ae116c6035103805204948354e518972009410782ad1d4a39446d183ef024a0ef2880c06500ce394287fc20f06321c5c87ec23f017637da87dc323039a08e287cc2690a6943de77884e50376075c0fe50f582521a2a70bc5b51c2e0ad2879c1231fcd38ee71d90c087c70f8c20d50f18312128a877c20f1de9084610889e28d1702a486083c70d1543b60f481fc99ef0f1c67b50aba1563b9a875c541097e14d2788c4b30a9a3c4274dc2fb1d3543a622e892ea1cf06fc7b250418416368a77bc3f5208139fe77b84d298c7057473f40ad815a02c405a8c62a1cb12340bb50e3806602b41228080a1c3176409d50df8b623c5a86ec54f0a39159625f85649d170b94745400787be001a86dc0a3009143660a080b30c3943567c98f56a1a3127c06384a29e1b3c342c14fa3805a011a332c63d0cc932f67d1810501fe331a62acc55020a03fc65e4c55a1a23152869c3e7062a3e22868c10118f1433e2f78f7080d700ac035496788aa259a866c0cf01d942ee0678118a15f0c541b25091864204ea2adc3ed0ab53ffe1f68f829fbf086c122827a9f6f09246f74fad8c7a05e27c4ce7d0192106a741c0d11d053d5601580469e4f00a41bf81d49da3068c10c864e9d2700941c14d33931a11544c54b779da23eb2467cd07058634ca375c3250a823caa0b7c5e7094d005600780150dd505ae0b78b77123205ac4d4416f82de278c0b4894a82df05c40b788ce9cdb0e647364ddd8a7e42ba2efcf8903f9118e2aa84630bbd27862398fdf08951a3618a8a8d18d21a341b149dd862a113422883ed06e62a3483549d9864e1a724cfc29f1b550dee226845106f642423afc3ed07791cfe2a88ef121961b0419386e11ea913461ff82c78ebe15fa108c99f04223c9c26889e10a1e277c2ea85d913b60b1c13585510e7e277429f89d919fb12ac2c0875f9ee61b8239fc5d50bb2276c16382870af6145c2848548858f0bec1b183271a5a1c2c163850913b1134679389db042233f44cf84d113be1cfc29f89dd137e387c37886f70da617ec7ac83c516cd1cfe79389db133e084467e84d113be15443b0875f13b21cfc17386771d263fcc4c78331065e377239fc9d909a2277c2e4873e89a315142a1853d12d227644ee84ab09a23edc3788e1e9e4f13ec4cf821119fa3c9a7dbc6c121a23c52793c4ff13c216c479382f312fa13dc4ec8fb112d2150478b89dc9e4f277c27f873f09ee276239fc9e10b6217642ea8e1f0dde35c47938969050e15041b1873f13b93c9e4f085b11f62433a67ec99f037613644ec8cfd13b613fc4f08e058b623c62268c2e705e6263c268897c99fb17642ea8e0513be33f428789e09d2716dc17982fb12fa3ec44f04e05895616dc2a88ef121961b041938d7b0dc227842c082fb1e4d33f677886c50dee387a3b1c3d3029e3ffa357c32703ae0b622d0c6cf0e15111e1ff8b6682e705cc2e542e3863a0b8a163c4ab0d8a1332108c99f219a1bc437b86ef0d8217ec6b8821109fe0bec2f489db0a122764163850f13be15446968ef10b020c9c1358363063e434a163d0cd0de214244ec84ff13b61b040dd8ef0842308444ec82c70a0a277a163c99f219a0b1c28589af0dee17ec2bf83ff137d0b1e28289df0aa213dc4ed4211933e27842d890cd0dde35c437b85fb0de21b4c86a89df21b225a47d8897d05e608447db85e10b02117c193826b06c21d8c40c8c691b3617cc0ff81c701a605448538029024e2774112c3bb089508464f085b121aa277c4b48fb112fa42ec17990cd0dde19cc6b886f70bf61bc435786570d821d8440c854b0a9e15542ab855113ba276c25f8e930a6a07fc6cd8213042206ec26785a10962111c2f18cfd066e263c16282c7029a1bac13b85830152089267ec2f31b36152c2f981f306c2348c702857d19f9111e1d8876310320c9c2ee85f3022a034c22380290776273285dc5a3052e42ea86cc99f21aa277c4f090cd0dde35c437b85fb0de21b0418f828721b2436c38b89dc9bbb1bbc6b886f70bf615fc7db8ddd0b01436e2a79054a1b3085c2d8899f0ec21d7c0dd84cf1e2a12a44ee820f1d4a3bd42a5898f0afe3edc2f090d78b02053c1978ddca1ab433437886c109f63ebc4ed50d392d243460df90cf9b3625f2866ce1f1dd22782865cd2d1c2a3bc2171c2e31d15377605a83d31bb9415625686c50dae41542674dd98a9e37641b3826b180143262a28fc08dfb16e437e4db98b7236e46e24e3f9c7e0f9421450c78422081c17e4e0582a2018c0638e049c6700cc71950c187ae0dbc1c3435b8916050c668435186b60d442ed45758a5e15d2857c4b90a6934e668682c31a71427e10b806aa13712fc752508586523eaa0ecc1d909c941fe18d830ea0bb17b47704fcd8a5e0efa6e9c511083922263898738910b12142bf4847908e16fc440c81908b2214a423c5c31032220422c884691032204008905d0b8e0e0444282991ba63fca442c7130fc9220640c84590f5d21de17c811290333f34442907f10ee20644408889022315440888bda9033004428888189e1b) (q (ReplayFast.packedGroup 6 0x26c28bad0091dc93ece68f8fb2a2bf01741228e12883f032420f4c439886457a700c3b51c0243028b9c20f1bb9365e6cb8d2ca2e30b1c1fb83990942117c2d049d588aa27528b7c457155d042e2df810a9c733d2c71c8ebaa233116c88c511788ae445a8b6cf4b06e23f7a8a4cd1f0052131c7b6511988a611644de49c388b2270a88bc455137d44261f783bca1e311e488c50e380c208da710c34b1c42387a86dc4551395266e86d899d08aa266a86dc45708ba2d626fac08f1a3e37d21ecc05b088a0f6435a4ecb838a00a2332c0b104f619940bc4df58b8e37d476550cd82ca3dda4efc45908ba277a858c5b51625093e129824f19fd211e4238fa6a0e337dc11b41e99ace07a41338ddc9fdf11c44f090d09fbf03740144ad1827a2b42783c2471e0d002e059800a9eab02cc88b4f13814e3f7a74dc31f1d353af602e90e29ac30c846b043c189960f021dac3d70769398e2f78fee9bf317bc878428f9e7a0a3a6d2c1091b49358e0518f549aaf00ac86d457587de15d25a0c13122912b7618d8f128097041402544c3854e130a56dc31520d52b661d28e6295a302948844ac985fe31da55fc145219901ae10d806a9567029c6b14aa582b63c22131c2630a5e3a820f0c25503c12a561b88df88217042c72b4a878a8a35fa4c1c32522091f1e2a58bda821b04348388abe821b04344c18aa508e2115c55941878bce174a086c10d0f8e2b6c2f38aa508be2d0456c84ff094e2b7456883f71b6104363e38adb0b7e2a943e38adb0bce174c0c48a87030e117c5a08ad909fe142428982ef15a22b2454a810d15ba15bc75e8db10aa216841cc8d56a0371b04787c4a909993bce2f783211de63afa3e3c7c715b930be78785cc8f8f406c552845f1f560c9c61787c70636428c09190b1061d2a96552845d08aa260c75c8ab2a2d7154433b51698aa216dc7a35163a07e112a5a0d16307122a948b1844b1681459e2a28da0a2cb409c2255163954a11c45a04fd18a8e0c7c1438fd0a1a3434420d849e84cb09946b3830ca2c306fc7d44c439886311c2ac8c4a9887153c2a88c42a2bf3124628854d189d457616f80fa83c30f7c27081e09e6b3cd41dc809f023b11f408e45a18956396c2d083a0a2b714e429982630aed3d1e7a3857e858f15441634fd59e6611c47638e6901a63c2c1b9903f0dce12846f68c87054a3f547014d89893e36242515159896e40928abc42f01a21eca8aac2130371454e513915188b2288a07fccd9196e03fc635426584ca07a281bc15b0685356681b89628597115c51241619ab21afa085c383004a0dd41b88429085e058408580fb05963db287bc18b1c353d0625587070e121b0436190f69b6f06fc7694cb5895216747a0853498cb0ec42254c5d85e2395a2c7ccb50b1e317419080d300c6048c1838c651b0236da70dc29106d532d60b1858f196a31742f78e1b1cd6162c2534e1b9f4a0c9c2a5850122a132d60918e1a98bb32d42e38fa718b945460088f610cee20c26dbc3f51b6d31762c7812318ca0fd418d8c5d1b6f39ac8a38db698bb32d42c785c7023e0a940318c5ca29f12fc7b646dd87a21b728a6c13f02e9163e18d813a8b0f163c2c385daa29701a410d8ca29ff302247fc50938882424a853c54f214d1a1e1ec868699f3079467c4fcf8632083c728801b1f9d186630c8db706193e362a08f8ca293034c0a88126a28f17ac770514588ea04728a1c541041e3ee618c823e9da71b043358ed29b830ad46e08f288acf15a42b34eaf82d23aba437c5b30b6a16c42d7886f1642305c4398fb9128603d40f382ed085e33e41c98d1e9f7345142d89143182216747dc51458b6216cc60b84370a022e9a8a1c5b10b6613dc60b514186460734745513f939a11745e64f1b804a03a21f6c06707da3c6a89ec5d50bb20d8a4a4c94908b224d289dc453123d3afe2f783211d7d44e60698126a26f12fc25c8514997b151420d42c789560b1a62fccbd18bd08861108e099c120ac289ac54d0afd44ce2a58ddca26302c413e4f538a8243ac11c854b1ea544be2ed853d05f944b62a0820f0a710d561678355068544ae2d585a705b144a61e9814f0d313ad61908eb4a24f0c841b34e8781663a1a892c56f0aee0fbc29c446f891a11ba30bc39b2239002e1e8813f02020e64005800f0c2d002e0808399027e002a670c37119c13c960a18f24802b0fb422483bc801b003400a838c9bd337a40764d938286364a6f5c0ab020a011a005c00b070d37a66f48deaa24702bc7194e47818a391a6c9c3d31b25448602e824f1c25447e3828028a23b02bc024511b816a09541cd8006846708cc03b44e789d6139a670c3a707e532ce22b8bce98bf338462f81031965445618c91149d97347c765511981f23d9a88bc3d109260e6420446cd81461b32888d111047d38be057839f081238bc02346178c2e002c0098386a22b368c0ad830c82ff05fc25044f1897e13c2885c47f1ef2027a7a1c169090d3cde5d884591731399e48d8459123d217e579845d131120fe03380651ccd20de03080651e6d15967998836851f0a3c032910b05fa16ac2b28f42906f217c41f8453106d217e22a845910bd444600f91109da302d476850d5a1aa332a889c06100ca37ea888c28b03a93de60488f78a21f175c798510d80c201942ea85d7047d442e18a8cea9cdf) (ReplayFast.packedGroup 6 0x35da014c00700511cee39d8b4687830c6c391914707811cee22a8b488e73024c752473588aa2e8a396c45d08ae2e2a393c3192319123e107848f225913c6298831289b3001c18d812321460eec83544978dc2425a20fc007044a00a2160c0930b59094e22c8b90812f0ab414f80e8812b3ccc1bd8093800e330a042c00714a50106347909d212d00fe0398be0807b07fc89940198a82176a008c1510262064a003c01101261ddc0034011800e144c83e4007800e006404980110756211c01dc5ef1b7500460738018800f024c00c8007031217bc1908085012e3e2425340079ec2024c04a8819000e0bcc173801121061e9c3ec84351aa1001e40c8f61010a024c149809504d6001c3a087270e6a10c42c186e30de637243a340078022021404b80930526107c40c8827000e0d5c24b8cde800f20647b08435003200fc01e82d70fb216d40038cbf1a0a0b040738dd50f4d001e7b0803d007e0b5c3ec85b5010a024c1498827012e107c1358041007613646608cb718ae331412980af000e30ba26cc819007a00fc16b87d9010a024c1498827012e107c1618d0b092f100440a401981260064179831d010a3e9c2d481f30579006600c809501d1044612a9176812b024c01e803b0f8e13c2042c0950756024c0428321092e0252042c111003203a404a8097010a20343d78dd31f39044604a811101260c7417985ef06d612642ca809721a20eac04a4111812a0eac7ce40958e5a044404a84d9012600fc01d82f30a1607f43c981bb01261fe478c884308ba1d92396c111012a1364049803f00762064179850b0a2214040fe81bb0f2603943e084350e821ce439d872d08020b1c3a347c18b961bc436084d308b2210a3c9c5af1f1e16d42d985010fd5044604a84d90f82025426c8111012600fc01e803b0f260b9c7d081fd0a220c9c285850103763d94449889b22d6223a3c9c50b0a021f7a088c09509b2142c28085110b6a1734378866b0d821f3c3c981108f9f04447b487cf0a823ebc44f47cf8126368442341119126044444747939fda1c4c3c9409589b2207c44b85011142024c04a82e70fe2203c3e788219f5e3534363481f8a16136204ac097012a00fc01e803b03fa14442858501037622c444b88a11de21afc6b888210fe222dc2bb881f1a592086049803f007a2082407c5110a161404407889690433e8419390cb116d203e450880f1161207e2a88f2d0c89203e049831d05e6220401f803b03fa06ec04985ef0e7e22da26cd07d012617bc01f803b0032129c0c7818901d2203442481fd09b23f0c7da8514901b024c00c8f3e8ff317bc19089e48fcb117c6fc47c7831e21da3d7c093007a00ec0c781128f3342dc111477d8bd63d123abc54d212d1d3614f8ee48d2f0c6c34b474587a20e1a170c43d077907d62a38d7e812700440498745104207d417047458126144c28081f511410b8627f8501105907d6008809303ea0b84280883085c3010401e8f0b03ba117c3e341f5807e00f4785845f11463eac1938f9b05c21faa049c77d0eae1d3404987af101a1d1444b851103f212ac45881f50ff21e620fac757101a1ebc28888b1012607d40fc877d112e214c3f287171151203628987ae8ff31fe47b9867e8fcb15344f486e10afe0f1476c47af8eae3e947b0477d8eae142c2848f608eaf1c4c3f287af101a024c0fc81f50022207c40a85b30b9a1bec342874d21061fe43be85470de21b4c22e8757064a08e40ff90750e2e208a406c50b0e261f9408887ae8ff31fe401e803b04ea315434741118222226a3f2c71300221444282881e8f5f0044413850b11251dbe3608fae8e9b024c176874c8ea316cc2a68c2e8e9b038c3a8809305ea0bfc3a6876f08ba214a3a6c5b50b9a1bc43358dbf0e9a11743d747c5864a151c795475181c61d42278c0e5108d024e04987c5101e13c43a28fc30702222439d47c580823d2c40687c5101e010401e8381085e3f0c2d7865f05321f7e3f287130fd51f1640780e50f830e047e187c10e261f123a8c75108ba1f7a406c03b007a044c27880e50f9e05943fc880d116e3a743f84cc7828605d2049c03d0076024c62f48139a72331a049c093010a03f40c9803d026204e402088131dca16a42174813a0da3fc2407c80f007a01042e3842e901f00443ec84f11ec21fe441883291e16117c7d544f19f32143c284880f0a261fe401d88130b720044413881f09e23ca438585fb0b0209ac27f8f41104113c6020803f0a9615442a7882109e2208a409c5131edd203e2898fe2901b00fc771480b99e233a42708cf48ff3204c40687f9008200f478581dd08be202c289880e90171f1c78f880a8f8f010401f87c71f91203640685110ff130160c28c04a31f084c189518d841e3b0c18885ab054a058c37f8ea4a3170c2c2d650f785f243da6efc8331bbd46266e78dc6a30f17bc2514c9d8432327264cc05900be3262792c48d1e490e2e1ef838aa30b0c64186518388aa2faa8c0c3d50afa10228bfc4a702ae127a8bec5cd0de21b4c61782190a393c462d98f10a2f744b41f78ea48b3711640c6c45d0421032e0c680ca882b10542cd51798a82131c10685349bd3040c6f44be18632083c6fd49df93be271c22d8be09f9b0fbc7e6470180b61c02792c3cf01663c9470751778146001a6b9cd6d1ae63ca24d8cb8f08ba))) (q (q (ReplayFast.packedGroup 6 0x11548528b9c9f4b115422c8bfe9f43117c8b24c559faa1cb25eac37f00512d863248c550a3d274e17e8dd2938f2d844e3845513a52d8622e845717a926965b0845d13492f8e25b85c306fe2f8a7cec45d13093e6e1bf82a29f3311645874f8f8bd641127c4c4791b113dce4bc845512f52c1e22e8457160924be22d8b06831b10dc218818d125d2c1e22e8b069edf43dc40f4997962611744cb4f618b860e0c7a4c39322ad3d165848455162d3cfe79f88c89e832c8c22c8b089e7f11744984f35932211745844f2d8b621782793c3291dcd3c76253807702753c667648b169e17062417e4f0986fe206277bcd3909413bce1bf880f1eda276c4494ee388aa290a74bc37f1d2d3b7622c8ac09db317bc6be4e8b83a23a2a765c4031be13ace2a38da0976739a47e98bb29cc3072401449e19cd227841df434f869e398274bc4b711353a3622e897693b7171c81a49c39386276a4c0c98108ba2a8a724cb5d08aa2da24d9c9b308ba2e42720cbe71dfa2fa271ec28b0e2d386e22d897e93b7276c22e8bdc9387116c4e14db9862a0cdc7464db59b0e321a6d5cdfd212135365558459158933c6105823898cb0cfc1a0809e98ab117c6324bb988862aea5dac74118aa027a16dc2a5066e0b6c7f34bb388e23d725d6c0e10051063e2f782e9031e2e824e0c9cf08aa27025d0c337215d258e22a8bee924f0cdc1738fe490cb0e447a547e586323b72234c85f1a9a0c5c6658f5708be05942ca8db4859707fc86e416d90ca11a4165892702da28bc82b8a9682db249c165886508d205b43f2896308ba2a4c82b8a8a8fcb2e8482b87e5199d2e863f2915119e1289675c8a2492c725dc82b89629727064470d4927859611a42d8816d053e1e9c6d547e5831217bc2d887e5094e0c9c1fb8e7304d63c32432c865059611a40b6892721be2e4c22e89b4924f15046d08dd290cb0b2c234816d124e219486f8b9fa08e2eb2432c16d059621942344a299e2e2f02493c2871ce622a619387e490cb16c414387170f4f06ec78c473b85f222a2348c2f91c9119ce14f82f31dd511a657c82cb0b6211a467d8a908adb0be43d3446981ce26c2165c16d17722c0c2da82cb1536439c5198f6503760a1c38b8f1717890b2e07389ba82db38f423482cb0d2216d470f86ef0df635c433986850e7615b4414882516a62a5c4db83291e52332c7d888651eae0d241f0814d02da42b22b6ce1f0de219ac2b68dbf14f51cee5db873b16991a4654d82991d2d0b2e2348d4d1c7a11a43488e1f0df61a1416589b71eae05a407289268597387c37d868506523eac22f86770a9615442a78e2112b209d41658fd714522a4e4b1845d144528a67068a290e7205a4072892485972a4c1658962952728a422b8b9f21362e82514c9b3213626d239dc3291c3e19dc37d854b0aa2153c3428bb3176a256484d827514511a464dd846981ce36e47208e3d0d221cec70f86ef1ae216d41948f2919960f842b68829104a2e8c54b84691f6217e4710824b226115b670f86ef1ae23ca42a583290df61a142da82b91dce31b4549856d13f51a46091831b0b6a387c37886d31d662d4c53d905714363b2c19390a306220ec40ff820f0d222d42765ce1f0dde35c433b8d2d1dce152c5a7909b16a13ace3778d7107970f2c6654c6d98da387a549ca9321360432756c29f1d86047c39c4db99c8238f45a6832901ce2a4414c8ead173a3ae422f87031b72435408080e312413ab622a8b8e9b83152c0dd8dc09c8338f472086f10cd6039c6df8a9a9c7b217c57c8aff160638f475c845f01ce29ac5ed90571416152c2a8854f15f6426c57e4e9d88e210b271ece3d15e93a661dd85328bff17fc3344e978b6a197c54d49bb937611745cc4e91850e177c6ad4e738bde06248934e498bde3d22454c1891e7a22a46fc47e58fca3eaa720c5cd1c3e16d4581456d84ea25622b5c56b0ada027a71fc45d172d38f622a8af29c0f2a1c70349ab88b62a3a396c72d1355246e460845d1235381e18d912e9beb36044db4ddf9d2603a26ebcfd701d126b60b4868e935726b422a89aa9ba7374c22e845b1719374e4d784591355371e1408289013d360622e8b949aef2e5c22e89b89a9b266422e8b469a73022c04d81929a6f046c1414d25972e347e22a8ba496972d1c22c8b4a99e32a3c8738a2684a7094c5d54cdf972e11645d74ccf951e11645454cc58e2a07f2661d00115252226148888898ab06442534007800e46225f1c0071bbd2ea6003916c9717001c8a44add800e371a56dc0071d952a960038fde951b001c56d4a53800e3eca4f2c0071be927760039174916f001c79a48b1800e2a92454c0071de50fb600383ec8983001c26048a3800e36022b3c0070acd22860038e06913f001c88f489b800e349244bc0072205224e0038eb2911f001c8854889800e38f2440c0071e4d214e00390808507001c1414849800e2772423c0071c7d1a36003868c9087001c77b4831800e34da416c00715b9209e0038dd69047001c739481f800e2a3240cc00717510a8e00382a2902b001c5f1480f800e347a406c00721791fc600390088fd7001c83547df800e41623ecc0071c911f3e0038fbe8f8f001c78e47c1800e3c223d7c007199d1e9e0038e908f27001c74b4777800e3ab23b2c0071d311d1e0038e40813f001c04f4741800e) (ReplayFast.packedGroup 6 0x76212ac10d0ba21bc433586c11eb62cc20e1c50502d6070459881c320d604344b687131671070e0b581c1063215140e1899308b63aa459341c382d607043918b0c838309540b581c30382074a12ac16b0382174437886c11ed23cd20e9c3811faa34ca0e1c16b125e070607381d302d6070c12a85c906021d342e8837f07021bdc27b85fb0ade353c3a881c108aa1534373c11d1cd211c411d86e68a9b2c742a68b188ea32bac57846419e42417a12ac16b0ba21bc436081d30bd62e7428284fb1ed22cbc59b8e77162d074e17e81c38c8205ac0e985d10de21b0418c82170b920c047b4874d039e151c27b850b06fe07d467985df0ade44340fd81ef1a9e20646408d0d04aa067c01681c307f51d362e886f10d823da43778d710da619ac5398b33166e3b24159854f0c922c5c2d18a548c830c640b581d30ba21bdc2fd85c9060219040e7854709ee142c2ef826b16521d442c18afb164a0ff4585464182d6281c7a041d38632151475484fb0b9214142e886ef1ae21bc4360831904f606ec78a8a73166e2c8c5978ea71d6e0a5c23090c5162d068e2a788ad1aaa19243b1857e82d705ac3a688370c82068c2da85cb0df61a1437b85fb03a6237453289f5135a256a0e9c95713e23eec62641a3834625b418c8641106e05ac3a689a3010b151c0e98084934716d42e586fb0d0a25443778d710e26268a4a8c9eb12a22d9462249a3987230d415c8c3c8e9b19040d189a30bd62e747c49139062e1d324d1c16b0c82410a41bc16b1346190607381a2878b1c4c5bd41a38b6a05ac2e586f10cd6065e6df810c82d7065c2da8df30b961bdc2fd864102d625b454281a307020f147ea89c720122f4c7cc43c593be374c4e18c670eae44d41e28405146d068e6f9864102d616d42e586ef1ae21bc4369896d150a26945ad89a9070215bc7ea854f0c9240146af843f062e0a7c77e8b6a832f19042a3816b106e0c64042c37f01c20a8c5d6808503f2082c87d416b950a19040d190511be613dc2da85cb0df61a143778d710de219ac2e48301070215bc68b900902d63f546df878882d7065c0b5868f183a338a828c5b50c82172c37b86cf03460c642e481cf09ee09ec3778d710de219ac18083811b7e414268bc66b1b7e345a542c0e715093e665278757182d2a165428df30c8213dc2b785c9060216d42e586ef1ae21bc43358d4f1b7e345c2a68f98a0a316d48288d179a2e3ca45705051a1063e62542c0e7034737cc32085c9060216d42e586f70bf61b3c378866b099616d426d84f71b7e33cc54481a31509403e2b78d4e9be71414320427b8602144413d46418c8235b437886c101ce37cc7b48b0f1faa270277bcef7138137ce32080e71be6407a587c9c106fa3bda320cb0f217a19046f98d5112fe414447746418b6a172c378866b1be636fc17e8ec9201e2abc22a8640a17b16d42e586f10cd637cc856cdbf15052c3e5878df30b920c047b085c90a2a0c642a2827b0376385c55084591d522aea6f9c5b51fc12c3e28885b50b961bc433586c11b7e3da4807427b851615142ef41d9a15a30ba0e0cb0f141a1d5c58541a389660764788854d0ea244d40d1917d016a09ec6f981c0961b2c9c22c8b0c9a672c1c69950af91da116447448c39186117422b892c9187231422a88c2917722ec22e88e883b312cc2ae81d8a15b15445a1509d82da2d4c0e79082937f06ec2efc2390482359c2ef49bd937e26f2841c4b31e2215343a881ff09ca09ac11b81d70bbd211e04e88469ba33ccc6e84ead9c1a3ab220ac5eb0829301618f8c04a10302d48c0406b814601aa237c3d308dd39b60598e6ca0db02cc83646dd81561b727c4d0f11f11123e18c848e82ff11e40bf4e9b8bd23a6a64cc05b193121267998848908f0244423468d9c1a1a3283ec26b22953a1e0a18e8688df050c23748979e66225a83ac54121fd39b61e88e6ca0db050c8724853a0d2214a835cb3121ce285a320c3c11541070e32081c2a0b30ffc6b450519d5e0ca45675047a2de25fa807cacf14e62b2c8048a829eaf115c54e4933863224ca5b2c1691ead24ce88a900e919724cc22e88ca96bf41447b4902893472d7c22e89a288d311a44dd49a9935211745b24ab380b22aca81cc115025d25b64b6839297a7115c86d496d85ca38346cd829d0b8a0b940f382dd01ee3c0c40648dd86522f4c6b4896d1d5e23721c9c0e50b8603848ab83931c1a1f7a4f1c9d708a6115c4f14bd392b215f46b949d197a6274422a89c497a7115c22e8bd2a06f0df45d64dbb8312034c84847418bde37e46dd847908ee104c3a0881f050a39ca81ac6751dcd368e06f837d0fe22b6c014820b1b4604d411b5029a07240a2804c54f1ae53e660868a8521322b5a594cf9916513f960918ee49fc7229c74f88949a2f345c0864ef788e239a48b18ef7077d27064e08cb388ba32ca711c5ef1c453f7e2388ff4937f114c4df4691863e0a1c348499188b6264237fc15b0dfd3f261be88189f870df45524fbf823e00a27dac5b50b662cba7d9cc2b086a25527d8c0e307213e9e1be82a29d43290422c8a588723170c1c891569ba30c6c3f88dd0931700943d9415f82c6057c215492f925e262a634c29f062e366c63490371b5931a614f83171b363a84186498f8132085419d8c689317262c22c898e973b11c46c44b8f971e)) (q (ReplayFast.packedGroup 6 0x23264ad8c6a8d1b08540448099013a1a32088c8fd1191040e4ce89a10206330464a8111199126866558d3f0222353a4cecd0d020632da4c9d1231c66028c654496782da24a2022cd3f008a32024adcd070736342a4abd1250a6925464988d91224a13146cc49318a6a14dc0338092922f02946f7491398e234541cd8d189223022404c819491fb318447e4907815605e2480c5ef172523fe2a78f46806300c463f839918f900c61ce803091fb2ef45e443fd87fa2fe220ec0c708392376621900e9197136c7cd8da891932eec5e248c78b8e03d474e48c39126208a45fd0030b99217e7d28bd108a62f723a6c74d137a20de22d845717992026404845d12cd20264b2845714691fb60b5837308a1065e78184c1113502160cb80850ec6413a151cecf0cbd074e23888371cd107060dd8228810b02140cb82a30382038c0e942a3810a03941518197010a038c79a42a3832e0a8a3d5c1bb1ec907060cb808501c624ba0cbc19701ca02120cbc5b50b9a1bc433581c1032d09ee091837a847f0194030823e8383021407280850f561fb43b181c1117e09ea0e0c7630f5616d40e0838110111fb63d585eb10be1fb42da85cd0dde35c4378866b1b12117c6df8ccb0f1109ee2da85cd04f61bc23f6c7ab0ec6217c2da87ec917f16d42e686ef1ae21bc433583811faa36fc4e390990f1109ee33586c101c609ea45ec54500ca0184888823c90bf39a42388388906f3f4c79148099faa1fb63f68cfb14f91fb622e845513391eae04280e50b6a1734378866b0ec636fc80a476381c602123a8c327112d1d3622e845508b22732373cf7308ba3d5a318cd1320250d36071831919d60d3455245f3935625da2a6c083011e0a52234c54f1e9d0f1618c834d8556082c189911522710c8e013828b15b6151418c8cf084ab09ac68d416ba11e1132042c16b010a0954483843715fa0e441c08b390e262cc212ac08506460954465432384aa05ac21b80850b6a0c8c2e686fb0d0a0d344da8b6517890d362da85cd0df61a141c8838112a21c4c4f38b6518790c8e0428b5107222e041c083c484ab02142da80e719f60432042c08504aa05ac19188fd069a117445e434d91fa0e0447d837f0862115448086e711fd0c8e042825512063c5c2d8890c84ab09540b58437010a0c8c1c0885e864709540b58437010a0c8c57c90df16050c8e1c88b3d1e2e3cd212ac16b010a10dc21a825506460e0457984551d922bd2191c38115ed09560b580e7010a10dc21a825505462c2422a8f1885473c5c6a985b114f109565918af707221c4c592408582d6095415180850646230c1c08fd5203a1d4424190e88647021412a88bf08ba2442042c2a304aa02142da80e70646173437886f70cd617ec1c085051b7e23cc46888e920b2239a191c0e70b6a33ec47242a384aa0a8c2da8f171e7d0a8e12a80e70b6a1734378866b106e36fc4774255810a16d40b58437086a095415185cd0de21bbc3358d7106460e046df8c550702039c28287ab15362f8c2a6432387022e3417e85f2854709540b584370b6a0e041bf87fb16ae173437886ef0cd61b4c6b88dbf14f62f8c15183170ec509560b584370b6a173437886ef0df61b046b8868504aa039c1918f69161e11a40b6432384aa039c1a642558b6a09542e686ef1ae21bc433586c102d610dc7b48dbf15222b3c1c88f290ab22b1a12ac16b086e16d42e686f10dde1b043698d710382039c3a68f6910122d345bf845d1f4e0e4418b8e40838316d42e686f10cd61b047b490ac810b095419180850c62070422e88371261070631881c10b6a3c5c4644751918e10c4460463184aa0c8c042863102d610dc3f68750906f16d478b47ed8b6a173437886c10c6207041be8f691ded1d8e77e8b4e8ea33e3c0b6474d9e2e2682318c16b086a10dc0e0834d07022e342f9c45d135d0d362da8f17203d09560e082551a2622ea12ac25502d610dc0e0834d070231521a6c5b50b9a1bc433586c104f73da46df901284ab05ac2da85cd0de219ac1a682548383039c0e0827b0b6a17343778d710de219ac6df8f1711de14144798f2711ed177e475845511d109ee0b585b5038217343778d710de219ac13d834d086e3e3c00b838117c636fc54d854d9c3a3ca21a6c435086e0e046df8a8e84f705ac12a84370b6a17343778d710de21b4c33586c1064a3e3c0b6839106fa005c6df8f690fe22b3c77e8ac684ab10d42da85cd0de219ac3608dbf1ed22aea0e0c1c10b6a05ac13d8f8f122e173437b85fb04aa244448c854f1e9e142c487427b922610c4487838104ab3c5c48a41c182d610d421b85c906020c942da81c1039e13dc13d85cd0dee0e04367909d169d070619285b504aa1c8c0b685cd1e2e07045bf42559e2e2dd20ecc20b10a5070e75c90a308e640f20e0c8090dde35c437886d31f620df45bc87f11df905ae2e4816b03822bb448385d10de21bec318868503862cfc0ec899302d23abc347834d064e285c135831904aa073c2a3824100d2153418090390be5153627b81cf0a8e142c2ef425582d607042e886f10d822cc412a810d12da3ebc59c42558ba21bc433586c11eb50766073816b0382070c59f8aed0ba21bdc2fd87ed04aa076450b9097168615445f18b3883b305ac0e081c304aa17241808b3f0632073c2a384f70a162ce42ef85b304d6) (ReplayFast.packedGroup 6 0x7b415042e58ace14d215dc93100ca024c74c8028854303846cd4281a1961abc32242159e660b020e8c5b1210d07360eb84ab09c9049e2a8909681c30b94018c0e701c2073418b81d10a8a0a2c1208901072600c46fb8f85082900c607083651202021401840e181ce0e4c1b280e1042a0a7c18b861901361a341f783f50046049a10ac0e10a960c5c0e883650a7a3aa410a81910cee407210ac1d10a7a0c5c754803180620bdc3ad41e19ace20fa070c36500620bd418b829f03a2144428280e103c217ac7548591094e3fe44678e5f0429078601882f706ca07440708812813340b404c913881c314f470680e11262024c10988270a65026604c8215119907463ab81e103a20a7c18b803105ee0d9415d808505422e1c6288b4505ea2574625856f1886311c79484b30e0e1b4c210908d05011086794870d0d0a1c1c36983291896299c28e848703fe0d240b483130432086c4fb8135193d0a8607382a105760d94042803105ee15e2150c1e10a1610840f083650576021401882f505ee1d5c621837f0cc623e4465808505423e4c46f48f984160a0246fc95316762d944f648cb91960ca446f8994919716dc6968f470e1617ec84b8a3107fe28fa3abc4f703c110860738365057600c417b808516c611744d342bb86ca07840e8831709720a7c47e910101c22f520f0c36500620bdc17a88cb11f20aec210828104160782140c1cd053e0c5c1b28933062602241408237026a37da306ced10b0110860428c43084225745c38b4518a2121c0b48904884318340428421189e31245348b890eae27a43704421810a310c48480e71222108446fc8df1216243450c48df86520ae46cb870b02d217ec84b88de9223254c59d8f4313d910864f9899512de42642108756921b05a40204909810a242407389a6921311745b1490581ce27da480c29f06ca07341078717050224ca15dc8cb053e0c5c706803106ca0aec0708093206e23f68aa8213107f078c467460d810a183441f8c3f14ba2cd46208b7d1f2a3ca247cc5011195049e2258126919f0c341a188cd861a056c18948cb80620bdc1c98514915b380c72c8532907f2df459a832918811e1e8598c0e8d1b02742e990068c1b183461f467b88ba2fd2331ce0d175906465ad81912039100626384008cc3096414a4031862e00c2200c0930802019449845e382460eec22845d3813a3ef2296cc2908b22fc2291c089011615da200c56f012614b4291808f092900c607380308737097414a42bda1fa08e2150c085188631245c18f29167501e66b28400806303940188079038e0786706903683230ca4497407980620d9415e80e10b520a840c88079206e020c046910d0326129c1d287b283230af4150803106ca01e481b8083011a023c0c988790a020ebc3304079806201e415e4103907e159c49840798aca3e9a018c9a103220d9414f8d9b1dd6071c0e8878709fe143c0f985e7053e09943318d9b037638345d6836d06e201e4081891b03c234e47fc867b0aee00c20f0c5e70ba616bc251816f08be0f9c1fb841b18b61a340f08f3f09a60e6c2f182c3119e0e7463545e391fa315a1cdc6bf0d8235c437085e3123223846b4895e83c32424482890322e22432081cc5f1a723fe433d857722fe0d0c018810318d631ec6418c7d18ae0b0c0f040318062244c1cd8d4f1902352488d8d3e8f0f0a7c775819106ca22b42f58ee118d23fe43c348ad9b360744339cf610a290646706819106ca22b42878673102522b63398365053e366c0e381d101c2152444f85db0b7e17c2409c0850eb519ce3398d9b038e2eb429e84c510260eec2ed85890a65204e1b2829f06e200940938c630cc610aa346cced102623e2339cd9b038e2eb426281d1053e25b42d685bf0a29049e0938ee48cc70564716830e8cc30a54876460d9882153c61d457997f611744fc42d79392115c5eb41eb86c607ac16b4529919a117449a4495898a24c46cc857686d714a418943659c1a267c0e3903700850c761dc8e8e85e72fc422e89ec834f410c4ef875b115a4072021c2f3008506460e68d9a8087268407380428303101424a404380860b8c2e382f3053a060416e81a703ce064213fc02513b50646070842f0e0a3e1a0c0c2e30b8e0a7407b8f6d0356227c26a910680870c741798043030217bc1b581911c1a0d8c2bc881e8303010c706827f050a0c7402182f3120217bc1b28181013e15e623b8d8884ff0c741ab85ef1359010e1798f2f04fe0c747458043124e145213fc2f31e5e09fa1cacd79072a268c216427f8726010c1798e0d11961452021c50f0526039402141559aae1824333827f1e261832021c31d0bda0bcc1b1833705e6366c0e882f31b360c742f6836306d6055411d829f032a02840418d9f0cf224443c9857b068a25b433981ed038e3b8434685791b5a263c07087d9087a227c74485af008600c46e94043808619840818921124a3f84494466198a632446478c8d078e3802021c9130736091c13f86630cc218146ff89b512b6010c73d495b92b632c2021c0431a92185c69f49b598a63c1c63949ad894e128c0648e7d13570f9c20d49a99f06456a4d2c4bf2049268e04d823a873731e4697839b1a5510065e38b9708022eba4c7c29f063a40b44c79138934307dc6cd495b873e0e6c65748fd873a3302022c0310089))))) (q (q (q (ReplayFast.packedGroup 6 0x38406586430062021453e8a6d154e16d4555850d0652152c843909b13f9032e01880cb0b6216d44cb40cb88ba032c15185cc819703840428975130a25cc2da89870652421c83a80ca8c8700c43218b3d0b9a1bc4335870d0e2636fc585470d8e262a8a321c0310c86117438989ee884303840428e3d08421c34018876f890e2aaa386c03109f6190e3a687368843190c07080851c7a00c421090e70e19190e07080851c7a13ec0188e1f0de21b043218faf13011d8e15285ac81e700c480a40e181c20634079901e8d9713943b786ca81e70384079901c8eaf439c52c40f38e9a03ca3a8d0e7146d063e873896481e700c480a80e181e6063c0c680f305c60b9c0708dde8e9b16c43a0ce1f05471bc436082a28e6f1c4c4c040e18bde171c7c4837d01d2008c00e80d101c2279423b8bb48e1b11744b846439c3e1bc4360905708ba3ebc4b540f38bde06340798b9d13821a4430b86431011185e01886e681e703cc28086168d5f17bc5ce40f3967a00c42f78b9d01e51a3670f86f1101236dc3734323803e0c8a332c0311cb90f660a483d88cc702cc6c946619e7a1d02322cff51b69107e7a6841e8c2f00c40c68dde8af3150438b91431ac201842bc881f22f616ac049811f1d8508ae2f78f81066e08ac77a459b90fa164622c884a8af3083c2478ecd0fca0fbc69b45678a82083c75291150ad6255a264c71704d6083c70f86f70bf616c45608c2f1ea6154455e42098a820822243d0e7148110b62f68e06884311744c34415a1b20e1a065c96108ba27f2027c413009e032a0c6c4f703190d767998e9686b33ccc44d417d8636021c0be811b1ebd0636026818d00ea0c761bf80df002e230a0c6c50b03190ba68268bde831b0134018818c850704943f6418d9c720d4203ac50b00ea0a1c03a818d0a0a10840d3c03b06b237e20c6c1a7068a0a0c174818c85ef10c421b894a85d3013427b8ebb1e960dfc6bc428380ea0134018835d05d101d603a81a7009a038c18e873706fe037c4614075809a01d40188283009a0ba627b835085070bdc02682e904bd069e1418287034e1054210c2f705f9105617b804d1d663fda1fac1891b55069e27b81a686b303244d541a7809a069c0188350834f0bdc141835d04d617241ac81a686bb398c8698e2286b30a4c141434f8bde129a141c35905060d3a1acc04d069e01d62a3831f04820cdc173807506c10d3e02682f7069e097e18a83370b8e097a1a8cf1b13b603a21a7c2e700990c7617387f885ef013414ac4b906fe4404411428581c641ec476409d83fe3c42026c04d013a0c743b182838a8e35fc886837f1032082c7e84211a096418204ec04d013a0a0c17e41e98426206204ec5c90506027402685050be214fc7c0409d83d2013410884b9220214fc27b89a9013a255c1098f0883d30134108853f0642176c88081230bc61fc46e882f7134a0d3c1a8835903d2424472181fc85070134141854707ea0d74141c04d05061d8c26b8ed88507013429f8ed909720a0c28280310b9213dc21689a9013a022c14a80e306023312141c04d05061d8c1428ed887eb36843b1435d8036013218ec04d0a0a0dfc88087f110320bde25c915509ee10b2141c53f009a440476c831b0246178c8a289dc841304746b08325063a22dc141820904710a1617e81890246438403b803a8433376454d42118a7e3ad20c8c96908ba28da087c3ff20f22a3a079c5cd0de219ac1fa404d81e6064402685051d66277a079c191009a13dc7e88eb301e607fc8218f11138503ce0c8804d0a8e356c726828709ee3f446b38eb30a1607f417c8345031a0644026854709ee356c7e88d670a0a3acc25c806106fe37dc04584871351013628280f30a1601340c88031050a043c10882191e660dfc3f68125005220cc2d78cfb125d043e0188191009a043c142c2851e661fb409283150ada03a2142c6e71a2634ca10cc2190862374a10cd1171799084654f8431151503ce07989df01e601340c8834500620a141088dc92162172a108c6f70bf608644e28211139635742a7888484331bbc6b886f10da619ac2e49015106e407449781a72086116c15a8b61043228da142c191021f0d142cd40f3832217bc0188b9d1a663544373404d89ee14140c88415063a10b417b853f22020134142829103f60d7404f80f310ed013617c853f0972142c27b88ad0a0a043c0fe815f1c6201343e08ddc85ef142c17b850509ee10540c8842d0842277c1bf84b922020644243d01d13860c543f88eef22aa1d42216c53f0972359c0f481e312ad043e17c81fd021e0d82210c345031b06346e944158e9a0bde29f90cf0321078612483470cc90646042907509ee14140c8808522020dfc3f84191810a0e0425c80310a7e07844ef8b3d0b9a1bbc6b8901d032234b44e141e1915a07844d4809d011611dc4ab842b1b4a034474182f683c32e747348ec70bae1f640f0915487eb34cc6df86e6857701cc2b582ba872717bc4f04021803e008426443659d8210b2115c22b1ce50c5e5f6845918490bde0328d67012619840fe42d785ae11744ea42f5841a0af2150c5350a6e13141de40e180520344216403181c2450401841c7805a185a070c0310b8e03846cd8317053a0a846d680d31c1a071c44f42a1854200c407082f5053a171c7b682dd098a03dc706880c85eb) (q (ReplayFast.packedGroup 6 0x158e0b187c0809b2f246c089b70cea2f1c0268b530086158c41c816c8ac701345a98043152e19d45e38e1f0de219ac6c089b70ac606ec5ca82b508aa2bfc8798ba28ac719d40c68bc6809b1cd402683271b0226dc1948aff054a41fc08f882b11263db2026c7351b0226dc33a8bc71c3e1bec34288291056209433b8fab1c420d242a5824b07c2050c058861d0cfa21645e085630972377426f8031109a084c7f8804d01be220242cc4f717791cd633a8bc71b0226dc0b68031107119d66fa8509172a429439a401b803641d2162c5b9058a19d46e2485385320ca46e1484d8a9645cc088483f8b7e0dfc1ca915690732a5c41c8bb71792415c517882b007d20e65e485b114522eda41bc8091c2d20ce0e7818c892f36dc24b4823864e118240fc1ff054a4612404c1bb03191eee2dc903505890b2616483008f63173470f85b3177d1eb60e580288f4f208c07d43fb848e0fea3b7c0d10e0a2b723b2c2f701091d5e2f28e068ea306a401881d487fb0ff472d47319d8616ac89642f985f23bb237cc423035508d66498077046a3632053c0a722bd1aee0448e788d2b234c472891520ae2462339cf1b01d2203c805457787d215da327d0e71a99095668383dd1a1d03be17280ee830309540c0442d835610b21c7cf4b071e2a9211bcadb046d163e2e3858e830f17040c3459b8a7e3b622b3c2e51c7106062188dc90df21aec381876f03010d06541817111dd096612c8950867f3f0462e42e589862ea2153c2a705523f240744289854a0a2c2a28be11d463b0c10780730682166c172403f854a3a8c761833f0b36159c144803e8b37047c049458f8552402a0b0c1611f5d14ee07b8b8a89930ffc73f4461854a3a8a1fece151f5d0e6e291839a80f301e461983fd178d10b60da82bc850b0a1421a9076883f0a9c67c43a39c3a04321a7c3370d390cc603290e285ef00c401d42e98242107a0dec5ed150d068e2f6853d1af901ee3dd881e807710b401d807b03461a3426581bd01c60e443898fb2837b05b407182f6834701ec1a7868d0ba21bc436081bd10b22c4c2da81a31e2e2fda0dec03b00f60d3c22c868d0ba21bc4360888d165a068c2da8f171861068e2a08579041e13240dd87bb103e20cc267407b869e0a1c216868d099606f403d8435086205b407184590e62368a03dc68d00760d3c1438e1f0de206f43778d710d82085c1a284cb066211640d1807b08c221346d190a505d1068e3468345069e085c70f86f10dee17ec0de83310dde35c422c86c10f5a1ec40d1846102190cc6346842d069e387c37886ef1ae21b042d8833108c23c5c5f9433188b206f670f86f10d820d3c216803b037a3da470f86ef1ae21bc436082870d1a132c230887f1b46251c0b641bd807610b470f86ef1ae21bdc2fd86f10d820d3c10b83450d1a14ec0de883d1072068c2308bde837b10b401d834f037a14ec2658e1f0dde35c437886c1050e085c1a2868d21be1184593887f0b3621ec14c83311f5619dc6988557029a0e8a198c4cb21be1a3470f86f10d821bbc6b8846110f6166c43f8b27050e085c1a28331065e0e8e1d18da302d90e8e70f86f70bf61a542d883ff1e9e3c341d185551c5514ee70f86ef1ae21bc436085b10d1a118478b8c2c88c315042bc820f08c213262bc8ea3091e07141568826837b00ec216868d1c3e1bbc6b886f70bf616c41a7821706420d1456087b90f7a068c08687a7099101ee70f86ef1ae21bdc2fd86f10da616c483290211d3e429c0de81a300f6193a230c1bb064e32d4267434f8076163c29d832700761a347d5845f1d720d3c230867321ce42a2339c46108b22a722c7c58f20e6439c750458f8eae2b1229dc03b0d1a0bf426c834f0d1a0bf426c853b21ce412a29dc68d05fa13648374413901220b21a7d06f21ce3b8c3a841a782b203ec156907e80771a3479e81a7050e39cc1a7803b0826102c40f434f834e1a4421684cb0b9219ca0d3c42d0996069c2a48ed90d19069e34686610d1a10b40d3868d1e7a06242f783211ce635f43b2836b069e02f46dd90910612024c41b858f1ffe14ea41bcdf90d190dae09185e321461fc41b547658d1a39cc19c833b1e7a10b42e4881f07ea0c2401d83e9114244dc29d442d8d1a10b434682931ce63cf419d83391bf21d9401d4833895245ea40cc1bb0e19203610788ce9013084c42947ab856a27ea3b7c32720551d362a5909a8d1b00c43a0868d14da16d43d380ca8d1b117434687418f56032a346c987019606ec70240cb8062032c0c6901f031a032c34687411382231c2388dd68e83032c0c687379a263cd2346c18d0196404a243cf0f1ed9032e01880cb0d1a063e80e85b11e2e410a065c4870196063c34689cb08ae2ecc5ec468d831e121c83a876e831f063c3a685b1032f3c5c086418f819616c424380e1031a063c83a88090e821a3479982a513fa203406e81970e6d203670f86fb0d0a23a40b4868f154e14446ef480994fa439c50e418fa0ea063c4bc470d9d46373438b4643864e09ac2fc44878062032c152845d08aa121c87387130c8620243868bb31e2e16c480e480993a221bc78b470d93ea27ac70f85c50de2406c2d64643854a41d48a7896a890f11744c38e1f0de21b0438984cd130210862548f00854712fc44d40cb8842032c151874d01c2021483a84868547) (ReplayFast.packedGroup 6 0x11c0628d03017e31ac02c803900fe342c1e983650142022c043808305aa14ac67f8373048a0efc28b80a70ca237fc32986050c2a3dfc6b18149196e03f466980d70f4d029e10d82450072080c0cf882707be029c0a4814d19a6035c65b40c3808e016401c807f1a160f4c1b280a10116050c0618e871c26185434f81ef1bfe101c63583c70182342468183af0191030e023807f1a160f4c1188c6b0182340c12482451a0a33fc06186a10d360b54684836f078e1a1c30442d586e63f32061c36500fe342c050840708120f1c2bd80c31a1108c603f8d0b07a60d9405081ef0d460f2420341ef80560d943028626808f00e403f8d0b07a60d940508d11008e340c0628cd9046234241b783c7080e3c9435186a105aa1a6c0f742319a22011c68180c1018a336401c836500fe342c118837701d61a8c34f82d5033a15842374377808e340c0628cd9028601fc68583d30116154c2ab82d50d6611b421e8f8285ab0d94708838a846331ac0158cd900b201fc68583651d0e1804313404780b200e403f8d0b07a60d940508087049615f484086630d461a7c66c86050d3244a438080bf00a205346828cd318d6162c65b8d631a12035c07e80fb05aa06ac413400f8006341c01c8d0f06ca01fc68580bb0172340c66c800f1a12017c0238d11049615f433140479a1e34241b780b919b2050c05d8d03007201fc68583d306ca02840238cff22be38441c340479a1202dc635807f1a16011c02881c7845a04b626d875080a331ac0e38ce8808f01fc68583d306ca0284300860b0d121a9c71a840909be15ec291400f817233640a180bb1a0600e403f8d0b07a60d94050800f0c02182c30286890d4e457c023908119fe0db47e68d10801f02e466c81430176340c01c807f1a160f4c1b280a1001e1024840857b1a22030c67f915f00a2384402340c39f9a15cc2758f7c80a302e466c80b718d60d940048626808f0d9403f8d0b0176340c8408d1107a60284204857b016e31ac36d84df0a45003e05c8cd9007201fc68583d306ca1a8c34f8e11008e3a1c0078386808f02ec68180b718d601fc685808b049609146888cff0a5e0efc3e4836d04621b6c26f86188007343c00180471a120ddc0288ca10176030a028cd0f0006011c684837700a231ac06080c39a06092c12280c31a21014603f8d0b07a604b468180c500a104b61b2812d0d460f7e3028d5680a3011c684807d00fe342c1e983df0c02067402843df99b200ac1b28626808f01fc68583d306ca0f7c3518605008e340c05d80c50182328466c8c6b0056189e6f58d0c8c130c2466943df86ca01fc68580a1080e0f1c65080bb1a06011e1258608800701fc6858d0f07a6012465080b7017602e4681812d18d6336403f8d0b06ca02840b380330d461a7c3028e870006011a096c36500fe342c0508409210215ec1ef8d10809301fc6858d0f07a60d940508059009232dc01a814d025901466c7843d08d5012603f8d0b06ca028404580890106014466c80bf1c8e31ac681802b0092182c35390810c133384688458b98d600ac03f8d0b07a60d9467b40519a1e050c02c807f1a160f4c1b280a100a204b634c86b50d3e10f420383c7025901460b2836500fe00cc63580510942205a1b2c07f1a16022c1cb8d0d0732341c1b8836509d113b62768d0886cb01fc6858d0d0732341c1b880830fe104b66c78d0881930dcc7e683bf070633fc28b84db1dbe33a2061cfcd19fd01fe05e80c3194231ac1b28e7b019234440618c6b00fe34341ce80c799c2341a03fc6010d12193405e8ca1018e3364096807d00fe050c0a0813d027e343c6828cd3196e0c2467f8f0519d2189c2128d06825b0eac09644ed825204ac66980d30de904b605e8ca1018631ac0648d111a1a181c31e80c719b2162c20b8481025a3342131c6cd00de085c10d8ce904c633fa1efc4ed0a450d960618c6b018e33640b3c1051a1903260648d030496030c6358033017a32840158059018e336405083651a0e0f7c686839d1bd6180430186090d121a643078667028604f409f8d0f19a632dc3138ce91c96087c0b3462781ae020c213838706da2b721b2c3a501160dc46ce8d870192340c12580c318d602f4650802b00b2031c66c8d0d020a0d942128cb70c4e0f6c6848d8308e2105c27983828c4f04fc050862686cb030c63580c719b2343408280c91a06092c01980bd194201640508d0f09160f840a18df10d6a04a4095843d06ca334a41cc23b01fd20ae2dd83290aa2418a414c54f110a1922393c1230e4d203613a900c85bf203c16f452da252383a179c52d05e51c9e3938eb88a5b14b45f884551d923052306cee70e1617ec69e90ab0c1a23fa33ec80d1d4609a4756453b8a763d9a133c56f04ce359c4ab455d9c6e2a6a0f1cd8501c63a520d8c1e30362233a1dbc45911d90d3e5408ac104ea280216dcaa908b22b0a0f9c5eb1f02032a08bc629022d07be2ae83b683db0bf4070c33705ce19f40708ebf0b8e39a416d40e181c20cdc173836103de0d3a070c0e102623f9a070c2a51b7219f417389271fce0cdc0f9913d10520384415853303da44aa415c2e706c205442918ec5032920a66e5875a904b2fc45fc8e5b17f507ce6e5875b03e6032a39accf51a4e087c656467d9dea19d62988ff0830b061404f434f8b8e0d3a30ec9bf0e7d))) (q (q (ReplayFast.packedGroup 6 0xa416f825b06ae064c00881b51ce9012e1b983711a121a2c683404980ce10a4160883a808f03f40008715008e00c465080a90006336463581fd0056447426d86030c1e26746f68da70b8e04a484f8664808f03f40008715001f31ac004c39f1a1900161ea83d31a22210c687400381fa059c63587150003020c04380030b52011c0008ca1016e0024094800501fa20e414e8672800b000465080b718d602ec68180051a1e011c66c807f1a160d940508049001e33fa024c03302860f4c8af86051c51003e0008ca1016e31ac01980bb1a060014687804719b2050c03f8d0b091a0f4c00185ab0b5202848c5830519a6341402d83471f6d00260008ca10176340c05b8c6b000a343c0238cd9028601fc68583d306ca0284004863b0c7a181475e8cff001e3e8c0e38ce8801f000c0008ca1016e011c04380fd054a20e2004c0011942002405d8d03016e0014687804719b2050c03f8d0b091a000c050808720da05d41a380fd1a0a0b4441c4001800a343c0238cd900fe342c24683d306ca028402c80c3080e1a8434f86a50c1e18f4007906d00da0004017802b1d0e33a463581f11a0609b4038400f808e33640078087025204ac0374047801e00146878b4119a6052400180870112022c3c98ca100b202fc635802b018a340c03f8d0b000a343c1e98365132609241228d05060a33fa007c005087a113403f8d0b000a343c1e98003010e0c1c682830b054a053c67f800f194202dc05d80b918d6340c66c8ebd091a0d1c31e890701fa20e2007c003060e34141858cff000a343c0a7807f1a160f4c050800f1a0603140608cd918d600cc0f79120801f000c0078129061633fc02e83071a0a093c0028d0f029e01fc68580a1008e31ac05f8cd9091a029c1a3817901fa025a023c07f1a16001468783d306ca00ac891400f80fe342c0028d0f001e012c66c80bf00a232840028d0f018e01f4024858b1a0e011c68440c780fe342c1b280051a1e0f4c0288ca10096336405f8c6b08d60f7c359404b80fe342c0028d0f07a6000c0508087091a050c0638d05009632dc23586b90c7e05d40808d0c818f0014687807f1a16014465080a720da0d1c68180c118d60d6c68640a7800a343c0a1807f1a16123402c83d306ca028431b863f033a1a9c23680eb080e17742bd83c71a223bfc684852f049e012434c80391a0d014603f8d0b000a343c1e980030142021c05b80bb017231ac6818cd900661234004804b1a0a0d841a3824920da18dc89484a11009012e06c814305a203ec23580fd0d7218fc0ba400980fe342c0028d0f0172336424680b7014232dc07f914d0c761814004402d80962672002c07f1a1600141ea83d1018e3442004cc6b06ca38a2002cd0d000a000c0168c6b001204144ce8cd905a237b2016c0030b52020c016842f06e21fc2016c0030b520b4406c842502121eca004c00506ca01fc6858c6b00123364249802d196e10946838ce70d5a10ea016c00919b20d9401684ef009f181c714402d805a000a004c00306ca022c04380890f2632846b186010c3e002465b802d957e0c1c669400980060b4406c8e810316316a002c00306ca01fc685808b0112020c68280051942002466c80bf0f8e31ac6818249005a051c0a58cd3196e1094683804b1ac61804344874521820db400a8d08809703f41528158805b31ac015805906ca028471940099a0a05940048c6b01820d84686800918d603046818347049205040028ca100b2000c1b2807f1a16021c0418493005a03f40808cb7084a08ec683880f00720db420a402d80b2245c40187f7009e1c82004c141000a328402c800306ca01fc68580a1006600ac6868493020a37ac30086070d3218f41278ad10616334a002c07f1a1602dc05d80b918d6340c66c83470282012c686400386ca01fc68580a1000634340048c6b00a2328405d80b91a0633642498105014e00140168deb1a0a181c1a381411f59029e1ea83d1079e34446838d0908463dea016c051194234340048c6b01723364082807f1a16124c05d8d0300060014717857b0afa34442738e6a800b014465080b919b20024635800300fe342c0418005005a33a40538d070dba32dc213876e814f014465080b919b200246358d0d00060d940508425196e04fc6f440518186020c04580030112029c66c87c71a060024635836500a21b3410b821f043633a40968cfe80a3030c041808b000602240538cd90f8e0024635807f1a1626740688427084a1c1456e80511a0d030e03f83c91a15029e0048c6b00563434001836500fe342c2498deb020a180c303860b0c1e18f43538ad119a6029c1e380c2814f0d9403f8d0b0142021c0368407079e13b2004c0091a0e022c1b883a909d1002605b8ca100b202fc66c80c11a063434001807f1a1602840418009078e34241b9883b1ffe005421e8cd3025604f40538119019a033c1608427196d029e1e88039092618bc31686290d4e020431b8f5504e205da004c07f1a160f4405f8cd91a1a000c1b28e6d0d461a84708869b0c1e029c0048386814f02dc65080bf19b20284043806d014e04a4095843d00df44e466940519a0633a40288e2500dd032666980c38ab63422053c0a1010e01b41da84ec800701fc6858d0f0006003e2448d0c8007343c0018d07001e32840618cd9017e011c2c58d08808f) (ReplayFast.packedGroup 6 0x37dc004c00f194204dc66c813519a604f4094800b00020024015801503c631aa00acd070902000c05581750c7618f4302801519d23e8c1ce8d0c802b01dc119822d046a340c67f82551d79002668580091a0e003c650813719b204d4669813d001612040018129016605d431d86ab1a1a0e6421d4009800200240278c6a8013003c650813719b204d4669813d0016120400181291a1602cc0ba863b0c0a38a40048d0a801f002c0948481007231ac0078cd90066342c00480a30006358c00a86071a1e18f466340338066334c0078cd9007231ac0058d0d00c6028c0948481000600040158d07073a358c30186070c1e18f40ba835b0282343c68283e711621d1c67f806b1a0500ae1d283e5005500ce0078cd9007231ac034800b0902000c000811515a204ec31d85d70c0a358c1cb84a71a1a128c1ce83e71a0e00ae20d8d8709e62a52007c03918d600ac094800b000604c46698047196e37b476380331a1601440078035078e342403383c31ffe14ea007c00f1a1500ce0c180a30066120400184991b06343c6868d0900220f642228d0704861ccc1f28776808f000c0a280470932343c55f86210c5642ec21e84450111011e08b8d0b18d6000c30080091ac500e60058001007233640c187148073011c685800b0072000468681290902000c0278d0707320f440098cb702121c52009c13f229a004c31b404f8752038c02a404781c6361201cc0a9014a342c66c81831b0900d66b180a31d09004e344861f070e004c07640158166000c6b186030c0e183c31e8d0115a20322005c0030072342c68680150016341c0238cb7009600d463580af009e247c07280e302262a3c4d7816508761aa4356861f0c0e2afc6b18fa31a5204ba027c00b1a0e0dc401c8d0b006a31ac0578d0d002a011c65b804b00060004249848919b2343c1f881571af236740278cd3157e13bc3038d631f4632846748061026e1be45528194809f018c06987de806b00e46858d0d002a002c6838047196e012c3128cd90926206c09f80b3006a0dc40fd83f31a06344484083d5049617d2025c03500020e7c63581f703f6338402a862519d2340c68880e319b20f54125857d027e2acc024cdf71941011e00a8d0d0072342c0008047073e31ac0848054808f343401c8d0b002a002c68384251a1e1224001891f021231ac68680391a160e7c0058d07002a000c2128d0f0912247c21d81070d5a013c66c400b802a343401c8d0b000600041c2839900160344038849309123364687862502ae011c0838ded084e31ac650872b032a00ac0088129009634244078048801701f468680391a160e641c28015000232dc215842f08be171c03f8c6b0c4a015466c80e50926002c5478bb115ee0cbc14c82c480ff000c67386dd09de336455f8b4119a501f668680391a160e641e88385002a000c0008f3300fa32dc215847d08f6027c121800b19b2189463580af0c260a340a58cd31a0a04c419c819880fb3ccc00a8d0d0072342c00080710926122466c8d0f0c4a055c02381071bda11ec650819b00a2027c19e82de80e3343401c8d0b07320054001891f087604243568ce718d500561cb8d0d0072342c0018001074e341c00a80e301be1c541be8c6b19ce13bc356843b0926122466c8d0f1caa055c0988ca119a6004455f8d09196e019c03880950f4d005601c83a71a0e0e5c6868d0b000600046fb8ca106fa0ebc6358ce7002213bc3568d090876124c2448cd91a1e055c00a819519a6041c55f8cb680e30ef41e1875f01362e2c11d842a80730eac0008ad91a0e00e468680031ce21aec20b8419114215ec1e683e91a1234442ca85971926340c650824b002231ac312806d03ee336465b8ce9027e2aca036c1091b0900461ce8010805b2afc66940119c76358a001c00319b20044685807118d626746f685c7005a01b4423867880db000c66c80111a1601c4635899d1bda171c016800101fa054c068806d0272127424c8847085243443be8e0a80db064c02180e8805b000c66c807118d626746f680111a16000403e840b005a01b40318c6480db01fc681800319b201c4635899d02a60044685807d0816000401687c119fe091424c8d0f090201b465080a30066334c76383d90113360c684402d8022342c0018cd900fa1264687848100fe340c0388c6b133a37b4068815300da3284051803301fa34148ae8f5d049200b203ec00101fa000c66c80111a1601b4650807118d626740a9807f1a0602246f685c700f902261cb80a30af61044206819b1f3e0d142f685db06c616143e0815480ff01c4635800319b226740a980111a1603f4000807f0822164c2cc81951afa066a03fc00319b20044685807f09321912016c02d089a363c66983d91a1101fe0018cd900e231ac4ce8ded0b8e0044685807d908e1072038c0111a1603f46c24011802201b60018e5519b1011e09b8c590086369a008c01101fa00044ce871518d500460088047000633640a980fd02b203ec012800100da069c546819280db054c07d801d06ae174c3d740118b1e000c66c8153008e328407e80010e2a0144008806500ce33fc684806d0252064c0748357053a4572036cc6b005602a41fb8d01040a18446888e1119c2341c46490c080a331ac01583f706ea0dcc1b88d751a12341c46490f51b4d00462c785c702a6)) (q (ReplayFast.packedGroup 6 0x2be0518ac1158a028472d8d2d08be02a418c82a5021a12cc77e86d50d860e841c28e528157144c25580a315822b142a880af151d02a641180a0814717940508a9f150e405a050ca0101462af40548ac1012a29c40558a81158a025e2dd85510141025605c85a7012a2b0c6de809515860bbc05480a3157a025c05c84b915762b045008a81069e2b142db855120c6425c19386e3225602ee36181cc817302ac54080a91582028c55e834f158a20ac7f88a708157025456182fb012a2b0c2f480aa815f134454f40ab812a395c56140a9812a2b0c04b853d0bca3e0480c40a3812a13fc56140a18652157a01ec5cd0de21bdc32b85fb044600f484b4095812a2af456280a3158240540508f1e814f00d417b40a3812a2af42d985cd0de21b042828faf1575028622f8eb920dd025650084f71576025453882f70b6a2a045628329210e13ec5604095813613ec04a409b897e3fc204acac109ee2aec04a810c812f0bf480a40358b922b0c54f8ac51c3e1bc4360845d12fa0c843df803501c63da47d784d3021a2af40dd905d012e0b9c0f385411d21025e56184cb057e025c55e85c5158a387c37886c11cba032c17381e70002133425881df0c961a4c70f86f10d822b0426684af153e1bdc2fd85b10f7e00d45478285021e3d3c0b985550719025e55d87131585025654f808b0a9e2b12045c08b158602542d88ac4812b145c0cb408b895a1344044c513151d01e614383310e2e0c7c6e58fe71dea249c6dc833705ce082c89e836306c2356c2f780b9026605440ca856f1f86032c20b80791886352a024c049003500662f880188073063406e803880ff3ebc36086e10d7e35c42a88d2d058e396c15c90d680fb1544600406f8376032a015c031002742bc00985bf002600ac2f384ff1ed6238c47888f311ee36f447283291b2e16948b4402d8d9215fa009c8f5002623bc015806f11e500ae28288ef0026143c47a40138026172417b808511ee00ac016401391ee004c2e4802d00560384009c5c911ee004c47a402d91ea00b447282f71fee23d4016807111c900b646888f50b621c7438d8e1f005a1bdc37d88f10bf61a14474845d08b213ec4798275212e15542ab90871e1a1a3c1968eca805b1c4c47a402b91ea2394015802d11e240047d581bb08be032c75c85de805b083c875854b005901c607082f680df22ec037850b11cd01be03886f70bf601ba038ce1f11ed01be47483ff031a160c03888e500de043423488f680e309d40e788d080df166c1db406d80622a62035c08505ad01a62db906280a70cec7c840518a9e146c1d890a2809f153c306404b8ad6426a001c13b017a000a024c4b9225a072c72883bb005100ee55380071db900d62e380e3054e037c7b482c10219001e0038acb00761f3401a80e305ca1a3201ac03b000e2b2c57085b1032e269401a87cd11e610dc02682a70721001e01d87cd031a12dc2e1837f000d011e070810c80772b4c3e686ed1d8e034c3898acb031a00e61bf8e60806b2a9c28c8ab5006a00ec5708039064e0d74023844d08be2f6c1d184d91f39011e5708dc90dde35c437886d3006a063428c8ab5154e2b4c023854b0e22117c75c8f9c808f011c644844b21120432023c3b108923fa40868ddd03520ba47ce403995c2146455a8035031a1f3433b8fab0a96117c225804707460eec01c8ddc808f13dc01a403b95c2146455a8035031a00ec26e90ce807729dc3e68a89010a35cc194853f0972152c38185351a8a117c01cc1a91fae00a201ac519156a2b2c01a8a7700761a345448d6d0dde35c41e58ae0806b2b2c5708fdd095212ac56980338b8a1d8a017c0d3026a03a2015c327065200aa016c8f50cee1434193802b88c2238a009c10d0b62387c37886ef0da635c40098f1711dd005636084868027004c0868eb71fd2117c1d8843f089623aa009c4f711e10046193881e801316cc45f84e4800b0ca48314003997a01da000cd0d0012000c0028d07002a342c74a8ca100023424009801118d5004e01580051a0e000468483d7001200546858e951942002c2408003075a01b43128cb719b20294009812b1cd210ac23c806e805700146838001001200546858e9519423434005848100060e5c1ce8c6b00da361431281f703f632dc66c8ce91a0604fc017821f03c218e4682812b19a6056c89c8303089611cc2ca80528003005468580051a0e3434000802b18d60e7400080151a1600ac63580091d2a32840018d630c0e1ab4686800b0902000c21d402b875a409c28283e2802b00146838d0d07320f44004800b0902000400a83731a1237dc65080a9078e101c3518e11218100566838d0d07320fdc0058481000610ec35486892182342400784710ebd003e64384a0800b3434004800b0902000c000800518d60ea402a8625021232dc0078d0b0942012c21d86a902fe11c430f9139005900160028d0b001f0e946c383e500022a54279841a800b003c6508015000a0f1c684806707d6209c1d38e8917c6397a002c0031a1a0e7c6b1860b0d4e181c31e86030c1e028c004800b0902101c1e983d5079e343c6888d09199a019c1318cd31a062b440028cd8802b0024000804906e20e9c0688cb701a6334c0a280d5019a34340058481000603b431184ef0c76181c5688cd90c4a31ac6b1839f1a160f94274400f8002) (ReplayFast.packedGroup 6 0x2c8a06ccd131611009e01380c98a82131c06440c58a82007c032808f1e66031407b40c9841a03da012c02506fa0c640ec802506fa0c648348aa4818f00a43f89040804b0e9c0af802501c60084063806506620a1c06440c781ca057c1be80e300420c6455287f104160f1415e85d5018e369c17c80c998b6094483840c783ba10ac0dc847b1ede06c2012c025074e057c1be80e30042031c06e834d078a1fc46cc808f08fe1a441a140c781ba0df47998ada804b0e9c1be8319085610a407885a919d62b6a010c105054a008c2e3802501ea044c722802101920e3a012c105054a008c2e38117004a008601085ac804b044c01283a71eb9009608985c7004a0e9c21740258226043c1be80df0052045c2e381b501f2008c41d8105004a0a9406391852146368c1938dc708ee117c06c8fab17c9045e2808112822b1bc43608b5e815b02b413e8247049632e2089c105054a04462e390a0821f00c400e4107836a3ee2082c547054a0c647b6915909aa08fc0604025854a171c01280f5067e0bc416e8ddb1751009617782a50b8e1c147b683190062007406f8f5118ee395c0128f310baa06b40da81b305be08e47dc906704b600bc07c8e74803b00740744023854a008a07bc535221214e2012c0291e6203a2011c5c71eda008c0128541051602e2012c31922260b02011c0df003b03dc2e3842f074e0074018835109ee3a4a00ec023003a009455240fba2ae3c6c1ca40ed853206fc5bb40998046037c06a809881d73c5408640d985e61e1c7d786bf1ae2209422a8c1f07fa308a067cdb70cfe1b84861407f80620c02015c5b50e1d0016002804d00561414044402b805624a400280fe8057001403f802b125606ec02680cf124a415c71e88d480ff00c47b28012800b00ac00289290af601fc044892b1c3e1bec342905711aa259c7b281bb000a24a4067892500e20a94386890e80ff00144948809099600144948e1701450016002807f1b9623ea03fc92b057e00142f480cf124a0bec27f892300fe23542a08509063e0a1c30e808880ff001427f89230086004c14c80cf124a4584044853f1dd1001648780d912560ca401880130e521c94284808920a6001403f8922800b243c018801301b224ac19485090112414c46a800504d6033c492909b1b821c5a002c0cf124a16e441580050e9a248a06cc0d911aa00c400988fb054a24ac2e080a305de06fc07d40d98632033c49285411e56399a067c0cf0a12033c28b8089125603ac06c834509fe143c74d89230222013419385b70c19036649580cf01b216dc07640d9819e00c4009892b121e0364026810511f60bbc08388c108b6061c48f4107819e00c4009892b121e0364026810511f60bbc08383270d2e247463b913a820f24ac04480d9009a153c22085e0820b4264081c84f0e0d03fe287804c81f70a04076c4ff124503ae044892b0062004c06788d501d6243c287804d0a9e125a075c031002602240df892b019e17a417d84ff1246036402683150e7d036628780cf819e00aa06bc1bb00f1033e067804d0a0a246c49480891256387c87386f711aa0c942a2828b09f641542ac8922819f24a4067808921be24aa067c91b1252132c4958e1f0a9e419437b86ef0cee09ac2fd8d71064e20a448f8e73121e4264051408b9c3e153c83286f708b619dc5ed824908ba17ec045857e8093440402440cd81c2097a064c2ed083d031e0118322818b12fc24a40c380ca07a2060c3811de502fe29e8102817b0b9c0f540b9897e1002057c5e71fdd02ae2da83290bf1028e04e80890a120a5405140a9863633ac7df902c8147028c0548b9708aa216c5d240a9854a028c18d8ceb055e063441981c91b5a047c44040a39aee06340e4872d05060dfc799802881432d5413a8a30813b0224040cb0301022bca045c0b507a614b2040c5091602387c37b85fb0a0a013427b8afb0aa219dc78f814f0fb61f5c0c6807d16ce073c124840307f2282c0409097066502265c789b080eb01d45618011014220cc0538aba80eb00d42878ac0806b00440508089158600d417b8abb039e01d201ac035021a004487780a0811300d408680a11f1a004201ac011011200d46e58ac2806b022c55d8089006a0042045c4f7157a00440508fd10a1207fc7888ac28113004405080891576022c56184f71fa2027455e408b8112142455d408994e2004417b8ac3158a2a7c25680a1042e1ee43de854f09a22a3c27e807f15790046008810d01462b04562854f01122aec0458a9e802340540088abd015202840518ac1153e02ac08780af017239fc0dd9142817302841358be0815f028c05085411afe17c405080ab00222af43df85bd015e41bc25f85410b5a0d6426182a90776335c15d40af958a028c5608a9f021e02840088abd150229c42dc83290e9a3d1a055c011157a13f405085411afe028c2f840a989ee2aea051c01109f62af2044c01109ee2af2008c4df15022b140448ac3170a1bbc6b8801114e23ca4665854b08be02840428541041e45cc3f28abb0ba61a3475c82a08023028426f808915862e1437d86850de21b4c5628a810022043405486770a96028415291731576206480040118966156428e80110ced022656280a315822a040558a71057202e404440ab81462b0456280ab1576141c54780af01731c2c2fd8447153d)))) (q (q (ReplayFast.packedGroup 6 0x11d4665809f0fe6081c7ec410581a603ca078c0d300be017474f88990a0a041445940c5818a034e061810701e2034c17e81190b820bbc08a411981a60bf402b81178246178c18d811d13b90456152831b00b6017c0918cd5062614c42d640f580b2017407a40d39306034a089c1131115034e0788115022e0464069411b80621e8a08cc72706f6404408c84590ff90466089805f00ba116442587e10b720ca46a04117822a017c02e88051106222c393837b10fa153c28f90110dae1f8c3858f28822b048c078c83501e1044e22c8856809701cc393811b023e083c38b804b004e02e412c410f9caa1af2083c513020d042e18d8f2a820f0c6c79584d701f3179c08540f78a1e142444a40f59d5642dc34740c39ea2030c063c0c70ee1030e07b80c301ea28f4455407b8a82083c03d40f581ee03d419380c300be017419b88b90fe616e46a09167116503de3cd80f71156030c02c805d00621f4407c86550cd2089c13587f905ce36fc3f940f981f2226428288b300be017436881058a3e22e207cc05900ba1ac207bc79b0186016402e859b113200c407087d11c9e1fca07ac0c9018639cc143879b1172030c75f8e7304d6017c02c805d05ce0a4c3f988b30532088411381bf0caa2264368859b0a3e22aa079c86b08aa2152078c85d08aa20f2072c45b01ab11643ae40d388b22142062c0c5110d032601887d08187030c7a880c4818f117442a40c588b22152061cf51110d029e26580a705ee1d940618001018a28442da85cd0de219ac0188dbf00e9031622c868d00021d9406280a7146e132c2298a350bc60e0a062c0a70eca0bdc26580c39d26397c41380bf841e150424787310dfe14da053c0bf0d1a0004071800501ce3ec4053871314c2285446d8853140902fe17b868d000200147d88713144102b614f867c814f00043898a50814b178c091800d81861fc418940018062193c38980a505ee0b9c056905701ce029c70f86ef1ae21bdc2fd85b108b22a8c27d81e7007600042318501050a333c83c81811e1a05cc232826f04ee0032052c0a5015b415c07940a5842e0bf401880ad0bc60292056c21705fa005c18d80df0fe2030c20980931716233c2e990c504d20de2052d05720dd01ae22d874e80ab0194033808f012239ba022c0a3153100be18c800500160dfc0178e512202151c3d682f5005100be01080191faa0014035400b800a00640108383204e0dd4005802f1cd20b5a005c01907060dd4813800a805f44b4042400b800a00848968812800b001406f80630632002c0718019004200bc6028849008a1fac0638e2d06763cf440e8cea808b038c06f837f06e21ecc2e18514805f0c6400b80c706e21ecc2d4907f02be3b92002c3190032038c005805501ce037c03180210a0a06f42b888bd00fe00bc0428005018e0dc43d980450b5239c4772402f863222f4049802f018d00160028b5517962ebc5808853153101563128055016e04ea031c0e3004216fc8ab837101be3d4400580250bce443c063400b81c60084031815901be04d400585bf085e0dc4012802915ba1754083400b8016018c06f84c10042409403185c301c63d243f8400b8016006428a813501be018c2a3837f1e121eb41058fb880170a2c2a280e7026a0c6411e8d7f0bd6002c45a820f0711002e2a2813506320904078823d219200846bf8217041e038c2f2807f0bd60c2406f8063005204c409a8159061642d4132800b0b12021403f857b014a02b46648ce3058602fa056c08505e601fc27080ad06e23372056c03700fe15ec0a080bf19760d7c16181f70b2a017c1ed80ac817f2bbc48581711655029601b8cbf194e34d46918cdb1a7604fc02c80a5048e0f6c13e402f86e644b2012c31900323b6c0854019804200941c880210a26006406282f7005e02fc51e875a817f00c4012802f01d2034c01085130032031417b87ed05ad00be28980210032031417b80bf206600647998fc901ea0a1c01740c580320df418c80d501ca037c82e80c51f92032407ac1c5041103961c0801901aa28f480f40d580320a1c07280d50a260e0401780f5205d00be06f801900620df401283191e661fb4418802f026203c42ea9127061208da07ac38100423ed406a81150b9903c6713824081cb0e0480f80d5870200641be8393138202fe33080198a260e04010801901aa02fc078808501b21e1a06ac319003215c42898025004201fc07280d501e30c642a0857100620df401280df017203147e4820d22f2032429c83ef1b223b1c0178dfa81cb12041cb808511ba310c2b784390d521a2406c90051a8e43041d38d4281b339a4238903f1fa6003a06ac031004a03a40698ec700421a3416b40bf803200c401280e901a63b1c1c089c08033144c1c0801901aa407c1c08031063222f41be802500423f2406f80d9010a02fc08e80c881b32b345be894d166a30944298c4081ab144c00c80d9206600c418c8025004203946eb80e91eea11f406a8ee481cb0c641c08031117a3f2406f811d10b602fe2a2820d22f2131c05f858714e903661c08031063222f42a280210d1a02147e4820d22f215a4013858714ea22da00cc51300420c6406c80190109036606c85130062008418c82f305b63ebc819875b0d8e047433882b3052e3f9206cc513070200c401083171772036422c8fb519f6) (q (ReplayFast.packedGroup 6 0x3474053401b806200bc01980230066006c0dd802f0e2e016c0658033008e0d1439380270632083c02f825d119e16ac3e7912c8037006c335805b1c3e17346b587d2805f00c4035802f0036195c019805b00ae01647f985cd0ed216d425f8ff10ef10166023805900ba3aac3e581bf1129015e32b805680d7195c02d818d037600c402bc0c7003619ac02d8f630ee900be00d805b1fe6027a00dc031005e006c32b804700b6016402e82eb0eea3aac3e580571a3a01bc11440578eea016c00085050f8500be00d8033008e0d14018802f002201ac3938c84805f011c1a2805b0b9200ba00dc01b008e016c32b8033068a015c02c805d00e60634065831b012a1ed43bf871308aa1da43c184bf0bc63ae43f88359217d025632b8033008e016402e878f108a3aac44a853d1a3a116443a40738cae06ec76984db018e1e3a00dc0330cd6011c02d801b0dde35c41a2805700e61c9c06581bb0562168c14b859f1d863a8c09283270e72152c7968d7b113901ce02386fb0d0a19ac019807303761c3414b82b280e700cc335801b01a63d9402d401b803606ec158829700923f3a02fc033008e0d142a0820f0fca1c9c06a403380be00cc378405f80be01cc02d4033812a016c0238345010a1b0438984cd0ed212a4019409580be224404a8505114d025602d805f1122063402388af1c3e1bc432b805900ba3aac0e7879480bf016c02f86d50de6387c2e685b30ed2215c22a887108b2074c445405f80b6011c1a28085012a1da42e2805f00ba14842548762812b017c02e84b30a4101ce70f88ae808f016c02380731fe61da2039c05b00e6025417b804709ee016c70f889c812b011c039805b0b9a16cc4938768808f01cc37886d3012a030c06280310da6017c02e90c9008e0c5482e88910a4212cc04fc4fb0ed1011e369865700b6016402e82f71d3e027c3da804681a7218422a8844818b016c44a80711fc5030e01886f10da619ac061854300b61f2c07287ee818703846dc87cb114e030c0dd805f00ba3f14158409580e6025437880c501a6016c17b80d7112228f443a84591089039640482b481af016c41980c481a70c7c02d82f70da6017c02e851f113a3b6c2f78112818b016c17b86f10da6017c02e80c50a3e227402d818d03761b4c02e805f0a3e1e7c32b80c780b2017411440c580b60bdc06287a90efe1164867878a818b031c01880c4818f1bc432b805d00b208a40dd805b05ee19ac0c68dbf0fcd031602d82f70de2195c02c805d0f860704061c18d00b5025602d86f10da601cc04a8e9f0186439c0188046818701cc37886c1012a1b4c74f809f0186016c070810d01ae3d92061c29d05c606ec77884cf08421da204fc05b00e21e5204ac09f0186027c18a80e1012a1ea40628d8b10f90316070859080f3073c03c40958de2195c02d805900ba0252061c05b00ba3c4427b8768813f038444880c3113901ce08d809f0ef6016c02c805d21ce201c03986f10cae0252039c073054a016c2e685b322b21da2061c05b00be01746908e1e813f0084039c11b0faa016c02c805d00e61dec07888070056196404ac809045101ce02d8085012a201c3fe804900e5025602d80850d1a1ff4393807388aa1ffa02dc0c300b60314039405b818e025402d80310ee9016e04a80c700e6016c22d878a80b70254063805b0f2e143c04f405b812a01cc063809f00b60164069871902d204bc3198db31b7e1b943bc40d3812a031c04f8d6f0ef213fc3cf85090ed20ca40b0878e812b01cc04f805900ba02540698eab0cba1ba422d84ff0ed2049c44540d380e6025404f845b0a1e220a04ac09f012a034c07280f301ea1b9438f40f5813e016404a805d01a6039475580f309fe1da432a8d7105721d22079c05900ba3aac32e86e91ade13fc2848769212e15443fa80f11139039607280f701e3016402e8e4e81cb039428787ee81cb143c6b7874281a70254039809f00b201740b480f51daa03da04ac481006201cc063809f01a6143c04a87cb02d203d2069c031013e1e8401884ff0a1e1f4c3b480970f95025604a8d6f002501ce03980d300e603c4072876c81e301cc02c80c30eaa031c3a5805d1d56195436886591b66027c02f87731b7e147c3a9876b20223b5425c876681cb031c039874b013e016402e850509f21d9c3b487b5037e12ac645865881ab174c15040c7818e035422e885681ab031c0398772819300c43e940c7818e116c06440d380621d3a064c07301aa031e0638541013e01cc18c8f2b18e9031e03980c7019203940698319013e01cc02f805d0a3e153c36c86d70c6a1c2c84c80f108ba1d842f38edb0ece12b426885130eb103c604f807300b601643ae883d0fc235bc3978169025d034e3b5845d1095032618c80c901a620f47c7885081a7027c039910508ba1db2064c07301c9031e03980c30eaa031622e87fc813f031c039c0d301e6027c32d86830caa1b4406180d3102201cc3cd805f00ba22e406288b304ea147c4558fdb09b1031606980c5013e195418d86d10a0a226474f91471155027e06980730f36030c408805900ba3aac459850511321ed40644073818a034c061805b00b2017408281230e4e22e44558073192e326439188b30aea153c64d407381a6030c0828727115603c436b870b018a22e418c881100ae01cc75c845f08e6) (ReplayFast.packedGroup 6 0x114519802716ae006c0678db7176219fc370868f00ae35a2022c027008a2d1c00d80ff008a00945118497008a154400d84ff1721011600d80ff008a1164012801b08ba115402482ef09fe01b403880818aa2125a038c01b030e2eaa036c01b030e289a024c025099615ec2a4801b0092289c05788d88093176413a81bf201a26243ee836b15e9011601284cb0af6152401385d90ff6117422a899906d62d22012c01b0baa0092013cf51003701140138031003602243b280c10de21b040638045003602243a08005008a009c00d80890eca439c06086f10d823da4516401b808a009c024801b099620dc051401b8a0a013401887a5021a01b44bb801b153501b6018810d0a0a013403685ef0642062410c406d806220cc4fd810d0a0a013453d827520ca2a6a024c049011201b401389d280930114013876501821bc43608f69173d009e0248027008a05b406086f10d8202241528486809f084c18640278092011429e8027009201140278071008a00c404480810be63d940dd8e3d1ab102067c78a9280e301140248081009e02240389153002e0a22040c0c50111013e04480c50001012614a8505008a013402780810b6a0324024407b857202c2036c8330089013e02280310996027402786f10cd601b40c681bb056a333a036c4cb013a06340dd82b514f62a2c2cd8e8c809f011426584670139012602284cb013a16d42e684cb00620274378866b009206ec0e787aa80930634022c06d172e347c0228bcb011238fc4dc804f16aa03940268049146202840df880d16020c6c09182a50d2e0c4c19381ff0f32034a024ce3f000a26e2022c045172e38fc4dc845908aa2ebc5d280490385011602780e5009a028426582af00f6034c33f866b008901ee1938b971c7e26e40278b5500f619a46b88455174a3ae434b845f1602332c5e5407b89960abc022cdbf0089013e6bb8cdf00862a64072804d155a2c040828327179616e40278bc302063b9a027c0431532013c518810517960c9c5568b010bde166c0448fed0cd235c46e2845f1b11013e5568b01020a2f2c2dc83270bde0d14072804d03ea022403d90cb009e06ec2bc8bc280f7085c5e585b901ca0c9c0218a990532013441782f300f62f0c2a787bb1a7a069412681b7040101ee03d84bf22f504167398291050e0fd40918d2481d7141408840e59a4a14148528d76804f009c04440d58556463a00fc01f22020752019cca30066327465240b19e52332c1f0832905321a1433885fd06920d2c15a8daf0162050c07540b5816a0f4c06a40098aa212ac15f80c100123c7c03e90010cee1bdc1fd86cf0bf6191c1d08b6707a202d407240f58b6209d401e9065021903062e685b31c3e008407a88a514c200c456b90e7018230da07ac0210b9a167c2ce8e1f020a03d452f84cd0d8e19c401880210566282207ac0f51c3e0414083803900621e248738962820f39a47ef9026820b387c1c0835d0072041422a8b98820b174470f80f7886e115c22a89cb01c624da07ac0211c3e03dc08380f481ef041401085d11c3e10c421a810701ee21944708001129d041e0828e1f06ba2f92082c0210ba217342d985af1c3e22945308c2b000210c421a8c37177e25540c681ab071d02ce0a083d501660cd41b480d481ef02240008a3281eb309c0008a5881330a940108bb30132228a045cdb30de63d8a00dc01b011503ce00d86b481e3006c84a40eb80363e2a072c01b19c9035e00d8e1281ab006c30d40d386922d52064c80900790316062853d01a607ca062c4fb0f621bc43608031018a031e7b4810c818b1ec406280d30bd606fc0658a87145a28ac5118a330dde35c437886d31d6e3fa41d9845f144903167b285eb00622a6c70f86f1018a14f406484fb018d034e01881bb09f6034c06286f10f61034e27d81bb0bd600c429e80c71eca03260188eb113f5031e8738cc2818b1b040758f151b6e3e3c51640c384d216342bb4059853209d473284b500b1027e2388e62812b40ec558407392721164496406f89fe2ac2035c03120dd018e55a8a4b21ce303202dc9cf08ba2f3a02cce090445011e54e845d12f500e60238c230072144c5d3405782ca0fdc0b74047808e015c527805921ce304202cc03907022e9a02bc03900322e9a01cc0391846015c2848c1080af015c02c805a80af016c01c8c230062015c564806313ad017e0378fc680b7016c6118039806200e443785cf0de21b0455c8fc71baa06ec2d1818d099a304202ec2e71741016e0188ab90a12304402d85e71ed613fc5908c17053245840128a4e80b7250c6038f5116e605c42878c21080a386413a8a4f000a278a01cc05b182200e44a1843700b900e602d8c11007201762848c228073016c60888730071016e1cb84cb00b6250c21b8433184603e4603405b80ba016c590405d90e603ba02dc2bf00b600c455c84ff1042305a02bcab9057e016c52781bf1fda19bc3628ef100ad016e61180e30d190166590839710e6159a02bc4ff182d011e0188ab88067328c83e821d19dd00be4a085291d92252200dc057008e00cc02d801b0de200bc2e685b30ed212fc2cf8e1f031a06ec6ba80c71c121f4a02bc04700b6006c3788e1f113a439c064404780b6006c3788e1f0f3e0084017c05b005e006c3788466805f006c378805b1c3e1fd2013c68d0047))) (q (q (ReplayFast.packedGroup 6 0xfc026805d00122dbc434802b181a2c742da802d200206ec04e402d8012017405f8c1315aa426a004c05d009a00f403580390116439c0048a1f013600b433b916b0a96426c5b5402d80ba200402683270059026e023805d009a01ac04590e70012287c400803e80130134035808b21ce00e470f86ef1ae21bec03d80a3141e002404d8a4681530f4c24280f2814700f402383250a8208fc01f804d0072011c192803d0a8208fc2d8805d013b1c5c321802c8117013401c8e1f0dde35c4018805d14fe022c0518a6f0a1a0ae42a5809c814700e404580310f6e00fc023408b80ba00c453f804d1c3e1bec34286f70bf627fc13a812712b22ac404d8a6e80d700e40158863009a011c70f86ef0df635c4045803f00d5022e0268e1f0df61a1437b85fb00ba2da45228275024e2564604809b162d00f60dd804d0056017401e808b1eca2da2045c04d0056011c70b8f6510c62c5c060808b0de21964340866b05620a5c18d803f148a02861118efb173500f60dd8039006200ac5578e05009900ae018805d009a00ac53f80a103760a5470b8ae6805701340c6804d005600f458e80c10de219ac0188ab503760ada01ec0a10376013401580390b6200f402684b910663fc450740a1831a0132015c039009a011c419803102520ca40508867156a292c01580ab0d021c24139834b1e52332c0a183e101e218f440486fd1f960404245914c81430134055804d106600c413a883713fd027684d8ab080d7011c1928b1700ba2da401c80ad057202c4557405f80420bda02ec09d00ae0174070806a80bb017c018804d0072017470f82a50de20bdc3358b171b7e2aba04ec92700d7013417b803100be2abc6898b1680bb017c0268039008e0c8417e8f0b1c3e17bc37886ef00ba1b4c6b882f718123bf4605405f808e027402f859b00d50276026804700be166c07088370c81017e04e804d008e00c402f85050bde062455a805d106e2c7204ec04d008e20cc17e804d0072011c19085ef03123764018810d00ba20dc58d405f809a011c41982fc809b00e4023804d000a2932026c05f163e00c455b804d01da303a02fd033009a011c02f81891db20384115854910f201a202fc86d008e017c2888069854a03aa02fc05f183600fc60f8b7100622adc0268c0f17ae29340df82750992006c03485510a020bca034c04d181e00c424b8ab680bf307c5b88031156e0134607854f00ae125c526404d809a015e0028046809b141460f8a4d10da011c01c804d1836153c02b809d15be2dc413a806900bd02762828c1f00ae00e40268c1b163e16e4773870b0bf62f5c436850b0036111c02fcbe305e5015e023804d05fa0c9c02b8ebf03f239ca02bd031008e014615280271fe101362828c1f0072011c5eb853f0972142c00d83ff09ee0bcc8b490331db23fc4818404780be0b5c02680571ade011c4c6845d1609011e02b85e7008e014401c80719b7e009619486690cd635c433f80251995013602688c508ba24b202fc03100be1a3406086f1019606ec76986e680bf00c4373886f00be273c0c681bb1bce173202fccb3019606ec0508837160d0136018805f003601c404e80cb03760e040268aaf0143379c060409d8c2e1d040384089962e140c58e407185ae016c02fc07105ae185c437843700bd01c602b85e7072e00c407e84ff0b7e3dac07d405180a2266a036c5091275016e289801a80a3446489f85ef00a23d4416b80cb066e3f9c18a8ec10179011e018804680af446489f40519ea20b5c699804d006220dc373404d8d1a016a025c0490d1a3cd2024c031057e1a3431840458d1a407a01bc037006229cc022832706360c3c14b85b10cbd011657481d1142500de0918f44805b0214107854106320c448a1804b0195009e25c84bb097a02a200dc03700350096866834a803700b400d80250216009c4d9402d805a00de27f801a805b094c013c0271e6e009c4dd80250216006a013c027005a006c0188a6b0b82143c02282ef009a02240b083270d3a075c0244027805a009c012801b057e00c44fd8ee9006e3ac42ae8a7b009a179c8b48d97092200d2016c02d0532009c012801b00a23ba401b8a1b009a0ae4383866b05650146002802500360c647958dd2805b009c012801b1dd200dc026802d14363ac42f38b4a806f009400d85e5208a3b5c18d8a92805b15440518049006e0584196832b005a3ea4778829b0d7e1b040ed8d710dc2379472d857f016a1602016c02d06560cb401b85510342191c06b827919f900b625585510b6e01442d084e307a600b2028c3d107ba36c2024c4ab0aa216dc3654027804e015c026855100920144012801b1dd2012402b804d004e2b94152801b0b82028c17781bf0501014624b80a28093009400d8ee9006229ec2db802700ae01342a8827520c60c9c53582a50092006c2e0804d0aa216dc84b82ef0dc602ec16c402780a20114044803100363ce401340578a1e006a028c01b012e03fa013cf5114f5009600d80ff00620094013801b05de061c6674027804e009453d8a6b00a204342a089fb15362a2c13a8f9714c6117422f8eb912ed01460128a6b004e29ec2ec85d500a2022476d89fb04ea3fec54d4051804a29ac013802514f62a6c84c87070da62a2c531845d00a225da012c02500930224022c5090035009600d80ff004a) (ReplayFast.packedGroup 6 0x3bd400c8006806f01140108035800200d480f8031006a032c18a85ef1ee215240ea801f01aa15b47ba4035806a001c3308035000e0c5417e80371ef2048c06a8fc8806f00048144035955a07b2016c2bf01821bdc37d85fb0d0a425c6b4868f1736095c059402585ce0332005d1830003000402f800a802b3c0c151400b8996172400580008007113400440018006029c0008015004a064400180a700020054108801b854a006a012c2a508b2114c22d800912ca006e06f85c70429005600182fd031d000e0128ec900060a9400a400380121154265800301ce3ec4389801a80570c6c05240258d1a030437886c1019606ec26940138bee2fb422a80090636048c85187cf06e603540b5401188aa0022003c00309b60634001c031000e1a3407180070026387c37885b10006029c012801100564214194845f18da27f4843803b0bd63622015ca6d1b6e2832012c0070d1a11548528008803728ec8738aa28027004c00480070b92029c00d868d01ee0092009c007214a1a32001c007014e006c34680030b92039c07180110026009670583831316170c1e08514802710dc34a4011800e001434640078006001c0188a831a262ba2003c031003600940248007159e354421b80e3129d001e01280030062001c0088013128a3542009c02501c60122008c04900220a1416680e30681001e0128003009200c40098085000e14f468e40078b6a001c5018a5b0b9a1bbc37d8d7100f5001e19485b5210e31b400340258006004c59b808500562c8c4c88b230fd2045c012402b8006021479a831b006e451c5994013800a012479a40038026000c17b801b005610dc68989028057000c0158d5105ee3d12015c2f70026000c35789451aa20bdc7a0401381c6000c17b873680070bdc02180031596004c22180348027010c00182f714e616d400d8acb0026172c37b85fb159e17bc015832103122a841ff858304d622a41b3402b80860bdc8094013886e10c400980750e76027c823400380860bdc864802b052617b40218acf062a2a8422e897f1d5206247398053064e0ce47d5845f094a20542078307000500ae03a802b08b60bf44bf402b8346386a012c4530011008e027889680130024284802d0056009402d801b00462dbc1ff8b58805b00ac012802d00462dba016c02b004a2da4016804d16d500b6163803880573d44004402580620094004802b0a122aba015c031004a002401c850f156a00ac2a8806e80570094004806f007212ac2db802b03ae1b2a015c025005629bc004850f156a0bbc01c8161001217044ec402b801200e40128023005600c455a89ff012e01ba015c031004a008c55a8039005604342209098805700c40128009008e1bac8374025808e038c00484ff007e00f4015802502e200e424081bf00ba085c004804700c601b4177851305fa395c13f8ff10baa02e2015c03d004a00e4429803d005a00940b8803f007200240448b190aa20102012c03f00720024012802d00d6015c58a80890bce13d458c802b0aa21b7c0208d7102ca3ddc72d406b804a00fc01c8009009a01ac2f3807080d700245fe8bff0a06025c601402b801202240938b18804b01ac0118039007e00242f38025005613fc036c03f00722c740408b1880d700fc0df803900c6300c4068b15054a00242e082ef09fe0a045ff406380121d5c0234057805a2c5a01fc057007d017614c83290cd900fe00485bf007e290c3c28039007a011c06f8853141e0bf415282c0809b13fc004403f807e013402dc5130011013607c8008807f132c01680090a0e13d441f403d807e00f446b81bf125a0024011893f04ea132402d403f80da002201ec217125a235c023832500124414023803d0072002422c8939007e1f1449d403f927a24fc2a78009095a134402d403d808e00243758072805b00ac8148509001100ae37280088047143c004c039008e0024026805d0056021428280230a7a34745fe8009009a0174015850500462da42418b1680470024026805d0056021429e8023008d00960128fec80570134004804701821bc437786c10da635c4015802d042e00f478a803106360a9477e84fb012900f6026802b005a085c28b80c10dde35c437886d30012011c17e850510c60c6c1528efd01323022016c02d054a013406086ef1ae21bc43698047064a00ac77e80090a8a347442f84fb001100b6015804d01821bbc6b886f10da60024023831b054a3bf427d8a46805700ac152804d002b030400a86f0805700242828c0b008e0024282831b228e40a2004c047000a0134004802b007a00fc0168a490072018c832402d809a01748738b69005a302a01fc03f00720024015804d013601ac832409b809a017404280c10df61a143788657008e2db45248b9b0446022e18d82a51df501ae02685b100ba002404280c10de219ac01e802b0dde35c4369804700c609d45b682b11dce0c6c15285a3064e0b2c1864063809a16c402e808501821bbc6b886f70bf6287c3c08a4904e209e4773908b0c920cb4054403f9012013201ec02b009a0174004803114fe04344ff802d84ea419401c402b805600c455a402b809a0abc031880900ba01340048c19010a03043778d710de21b4c335804705620a5c18d802b18263bf401c402b809a0abc27b806280130134018802b0012018c0048869008e)) (q (ReplayFast.packedGroup 6 0x117c08481fd04ce14cc003400b89fe3d442df850f07363cec2ea8ac901c6144c28480051c160e0c813842906ea14cc004c45f000f277c80f9043203a424c4974005800a142400380210049001e00380df001d001e003800500620c74074400781c6003a002c0310002002400e80050dca3d448878f6a800b0004004801d0042037c002800680130cfc0774007a022024c17e40058dca0006000800e8007001400080071fe200041bf80050016001c004831b0006037c00b82fd1db205f44ee4003800a000400181bb06fe002c0038009023e005c17e8ed901c601fc02f80290fe2141418d84f70ade010c01f81b91a8e07fc21f8048800f16ac01340038062001c76c8002800f00040028505001200ac22a80370072006c01a880d00a200f2000c0010007001417e80130aca0032000c02300620c6c0038003228e0014016802b0002004402584bf08aa3fc400a40118002004422a8035010200da00ac035006e00e4020880d0079001e0188019000200ac0df831b002a007c8a38ffd000d005600a801b000a15ec2a484550059005600a802f0035005601880151db20c6c68e8009000200ac00280330cde19ac32d867f08aa00d401b8041014100ce000800900223fac015402f88aa002200ac5ab000600bc00a830b0a71005676c831b0006451c0168001002a0a7c152800500560c6c22a8035006e00e40208059007900be18d8003005e03543e7402f800600b422a8003000a047c0188ed90636451c0158035006e09d401b800100720104806803d054a02e47b640178052084c498853907de0b8200ac31b002a3b64001802d228e005c000401586360014001802d228e000400a802f002f00c400b402f8312424403b8de2802f0c6c0158005005e115401a8017006d00be22a8040802b0c6c675830f0626098400280030baa318c78e877707e206241a191471b2a1d4408785270a4a0c6c67580010056001400a876300960b3c169803110161cd42a88046805b0c6c0168ceb001900b618d804d01aa013c156805d00ce00a2001c00308aa00cc01580012046001a015c00500761154002802b001a00b4001c04d00060174029903c801b0c6c026804f001900b6002802c802f09d4189830f03fe0c9c82d4009809a0022005c0171db20a3c02a82fc8013002c0338083011a023c048801700123b64447400b8636176c0058ed9008a0c6c02b804f01aa0014001849b0276390c6fe882d0052316c06880db14a6317c01740578b5613c402e404580ba002c76c831b0bb60014001849b027631bc3c6804480170c6c2ed800505fa015c005805b00b9015e18d90c706260c442d590f88017001417e804f0636035402b813b105a1fc401483130016034406d856302c6017401780b70a62373c1aa8c5e80af015c00481570d6d015e00282fd00ae013c18d80d500c2021c4168c5b0cea39d2030c3ed0005015e0bd8184809f015c02e4049800e012c02184b308aa14746f08048808b0c6c189831102c63be2004c04d0011008e0318df91ea2008c0188f51008a00e422a804e808b018c032804506a60c9c7a882e708be018401e801b0b7217fc6df4061862a17bc22a804d1e3901167a8804500c101960228f510ff2003a022cf5100ca0a440078f3d008a0574034406580ca461a034c477111101960c480639ea2003a030ce73001d017e21e83c28013113c004405d88a2002202dc3b90011015e1dd800880a711cc004404f88e20022026c123001100fe0d7803e808b00141fa403f83ca06c2011c005001d004622a8038801f003c2e1803f008a074c7998e69077612fc6e787de801f00fc0228f331d8e39a423880d9044a1f6429d8d890bae17ac00883811c061fc4109800f0046030c6ee4033806200e2008c04b00020044022803f006601340b083271e660df43f88faf07fa0b1c35f845f07ee1b44225849f0762175c7ac8023000d0136000804b1f420ff2019c03308ba00d2008c01108ba006a016c02d08b200ea020c039037e00ea009c43d008100060008012805f0004017404b80020bca024c0011049011e000873c808b000416b40438002310a020c001206500fe000875a807b0004588403b800228fa01cc001155100de0008b62806b00045fc4033800227da016c00114ad00ae000879c803f0004628401b80022fea00cc00115c5004600089f8800f00045fa80110002001c42d89f2800f19ec000c00109b60632000c001000e00c406581bb00320304378866b056e404a00cc0070095002e0908008800f002c00c80071fe212e4262838280170064003800b04f63fc2005c019001601a4003400b8012002c0c681bb1066006400380c10de219ac22a82b7006a00c401d8a7d13fa03d4555400b80120004005845517d22fbc00c800701821bbc6b885b12092022c77340198032142c000801f006e40a401a80170036045a00fc0e3006e00d4000850b0636451c00f802b005a392200fc035006200042e4806500c233ac8348791003e15341648032805b00dc015800908aa142c01b831b228e000451c8beb04ea00b458480ab17dd00b613a8001108200b403e850117cd00de01a80010a16021415290b9001211545ae8a3910822fa4288800b04ea41940164035806a00dc00382e700f2033201bc50b006b00d46dc8511000d00d601a8005006a00dc6d080cb045e) (ReplayFast.packedGroup 2 0x600140004003800a003c00284d70005001628485bf000a144c0038e0b22ad001e564850f000a142407185bf1e76001c7a8851301ba0c642ea842d104e02fc70580090851001e07185130a1216fc0028f3b05fe143c56484ff0baa19940058e0b0706409c214842f06ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26292 : (runProg 6 (evenMask 217) (s26292,get4 s26292 0) p26292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s26292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4440,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1044 u29 29),Z5201,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2044,Z5819,Z2044,Z2044⟩,Z3351⟩,⟨⟨(R u7 Z317 7),Z4662,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5345,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2454,(R (R Z6844 u28 28) u108 108),Z2454,Z2454⟩,Z3616⟩,⟨⟨Z553,Z4806,Z553,Z553⟩,⟨Z1443,Z5452,Z1443,Z1443⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7577,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3875⟩,⟨⟨Z794,Z4947,Z794,Z794⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5643,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4221⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1097 u30 30),Z5242,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2082 u102 102),(R Z5836 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3424⟩,⟨⟨Z334,Z4702,Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5367 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6961 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3690⟩,⟨⟨Z632,Z4843,Z632,Z632⟩,⟨(R u126 Z1542 126),(R Z5487 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7669 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3997⟩,⟨⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5683,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u57 Z2945 57),Z4255⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4529 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R (R Z5267 u102 102) u127 127),Z1128,Z1128⟩,⟨(R u46 Z2304 46),(R Z5862 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3489⟩,⟨⟨(R u71 Z366 71),Z4739,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,Z5400,Z1355,Z1355⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R u7 Z713 7),Z4881,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1591 93),Z5504,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2807 126),(R Z7751 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4038⟩,⟨⟨(R Z886 u20 20),(R Z5006 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1921 u102 102),Z5702,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z3048 121),Z4290⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4627,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5306 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,Z6786,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4783 u127 127),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1393,(R Z5416 u127 127),Z1393,Z1393⟩,⟨Z2632,(R (R Z7449 u28 28) u108 108),Z2632,Z2632⟩,Z3827⟩,⟨⟨(R u71 Z749 71),Z4921,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1653,(R Z5605 u102 102),Z1653,Z1653⟩,⟨Z2843,(R Z7843 u108 108),Z2843,Z2843⟩,Z4095⟩,⟨⟨(R Z942 u20 20),Z5040,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5735 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4448,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,(R Z5207 u127 127),Z1053,Z1053⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R Z4670 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5349,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2459,(R Z6852 u108 108),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u74 Z574 74),Z4810,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u93 Z1487 93),(R Z5458 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7591 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3883⟩,⟨⟨Z800,Z4954,Z800,Z800⟩,⟨Z1788,(R Z5652 u127 127),Z1788,Z1788⟩,(R u116 Z2909 116),Z4226⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4503,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5252,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z5845,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3441⟩,⟨⟨(R u7 Z338 7),Z4714,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5371 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,Z3725⟩,⟨⟨Z652,Z4847,Z652,Z652⟩,⟨Z1560,Z5491,Z1560,Z1560⟩,⟨Z2755,Z7713,Z2755,Z2755⟩,Z4003⟩,⟨⟨(R u65 Z843 65),(R Z4990 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1848 98),Z5687,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2957 121),Z4267⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4535 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R Z5868 u127 127),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u71 Z370 71),Z4745,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,Z5404,Z1368,Z1368⟩,⟨Z2556,(R Z7256 u28 28),Z2556,Z2556⟩,Z3784⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2821 u102 102),(R (R Z7759 u28 28) u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5010 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u46 Z1939 46),(R Z5706 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3071,Z4299⟩⟩,⟨⟨⟨Z247,Z4640,Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5312 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2417,(R Z6802 u108 108),Z2417,Z2417⟩,Z3563⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4788 u102 102),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1426,Z5437,Z1426,Z1426⟩,⟨(R u116 Z2642 116),(R Z7491 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3832⟩,⟨⟨Z770,Z4930,Z770,Z770⟩,⟨Z1657,Z5626,Z1657,Z1657⟩,Z2855,Z4103⟩,⟨⟨Z969,Z5045,Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z5739 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3303 126),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1064 93),Z5215,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2073,(R Z5827 u127 127),Z2073,Z2073⟩,Z3375⟩,⟨⟨(R u71 Z326 71),Z4679,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),Z5357,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2469 46),(R Z6874 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3649⟩,⟨⟨(R u74 Z584 74),(R Z4827 u102 102),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5462 u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7596 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3923⟩,⟨⟨Z804,Z4960,Z804,Z804⟩,⟨(R u107 Z1799 107),(R Z5658 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u116 Z2916 116),Z4232⟩⟩,⟨⟨⟨Z88,(R Z4510 u127 127),Z88,Z88⟩,⟨Z1110,Z5256,Z1110,Z1110⟩,⟨Z2259,(R Z5849 u127 127),Z2259,Z2259⟩,Z3452⟩,⟨⟨(R u7 Z342 7),Z4722,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5392,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2516 57),(R Z7027 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3750⟩,⟨⟨(R u74 Z679 74),(R Z4853 u102 102),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1572,Z5495,Z1572,Z1572⟩,⟨Z2764,(R Z7727 u108 108),Z2764,Z2764⟩,(R Z4008 u102 102)⟩,⟨⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5692 u127 127),Z1871,Z1871⟩,(R u57 Z3019 57),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4543 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),Z5293,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5872 u127 127),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4768,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1379,Z5408,Z1379,Z1379⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7283 u108 108),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u71 Z733 71),Z4894,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,Z5594,Z1635,Z1635⟩,⟨Z2830,Z7777,Z2830,Z2830⟩,Z4062⟩,⟨⟨(R u84 Z905 84),Z5032,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1984 7),(R Z5727 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4307⟩⟩,⟨⟨⟨Z271,(R Z4647 u127 127),Z271,Z271⟩,⟨Z1191,Z5320,Z1191,Z1191⟩,⟨(R u107 Z2428 107),(R Z6814 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩,⟨⟨(R u107 Z523 107),Z4794,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1430,(R Z5442 u127 127),Z1430,Z1430⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩,Z3859⟩,⟨⟨Z777,(R Z4936 u127 127),Z777,Z777⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5630,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R Z2873 u127 127),Z4115⟩,⟨⟨(R u84 Z1008 84),Z5051,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R Z5745 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3315 u127 127),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R Z2078 u102 102),Z5832,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3386⟩,⟨⟨(R u71 Z330 71),Z4687,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5361,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2489,Z6926,Z2489,Z2489⟩,Z3661⟩,⟨⟨Z621,(R Z4837 u127 127),Z621,Z621⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5483,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2735,(R Z7623 u108 108),Z2735,Z2735⟩,Z3983⟩,⟨⟨Z808,Z4979,Z808,Z808⟩,⟨Z1823,(R (R Z5662 u102 102) u127 127),Z1823,Z1823⟩,Z2924,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4525 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5262 u102 102),Z1124,Z1124⟩,⟨(R (R Z2263 u42 42) u43 43),Z5857,(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,Z3470⟩,⟨⟨(R u71 Z362 71),(R Z4731 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u74 Z1326 74),(R Z5396 u127 127),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u121 Z2538 121),Z7226,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩,⟨⟨(R u74 Z690 74),Z4876,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u93 Z1581 93),Z5499,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2770 u125 125),(R (R Z7737 u28 28) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4026⟩,⟨⟨Z859,Z5000,Z859,Z859⟩,⟨Z1911,(R Z5697 u127 127),Z1911,Z1911⟩,(R u57 Z3031 57),Z4285⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4552 u102 102) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5297 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6757,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),Z4777,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5412,Z1389,Z1389⟩,⟨(R u116 Z2599 116),(R Z7413 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3809⟩,⟨⟨(R u71 Z742 71),Z4899,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z5600 u102 102),Z1641,Z1641⟩,⟨Z2836,(R Z7823 u108 108),Z2836,Z2836⟩,Z4075⟩,⟨⟨Z935,Z5036,Z935,Z935⟩,⟨(R u7 Z1992 7),(R (R Z5731 u102 102) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3208 126),Z4322⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4655,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1202,(R Z5326 u127 127),Z1202,Z1202⟩,⟨(R u107 Z2434 107),(R Z6835 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3610⟩,⟨⟨(R u107 Z538 107),Z4800,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1437 84),Z5448,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2697 116),(R Z7553 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3863⟩,⟨⟨Z783,(R Z4941 u102 102),Z783,Z783⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2877 u127 127),Z4195⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5056 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2033,(R Z5750 u102 102),Z2033,Z2033⟩,Z3333,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5202,Z1046,Z1046⟩,⟨Z2046,Z5820,Z2046,Z2046⟩,Z3352⟩,⟨⟨(R u71 Z318 71),Z4663,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5346,Z1210,Z1210⟩,⟨(R u46 Z2455 46),(R Z6847 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3617⟩,⟨⟨Z555,Z4807,Z555,Z555⟩,⟨(R u93 Z1476 93),(R Z5453 u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u116 Z2703 116),(R Z7578 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3880⟩,⟨⟨Z797,Z4948,Z797,Z797⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),Z5645,(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4223⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5247 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u107 Z2232 107),(R Z5837 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R Z4706 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z5368 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6972 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3691⟩,⟨⟨(R u93 Z635 93),Z4844,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1544 126),Z5488,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2746,(R Z7688 u28 28),Z2746,Z2746⟩,Z3998⟩,⟨⟨(R u1 Z817 1),Z4987,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5684,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u57 Z2946 57),Z4263⟩⟩,⟨⟨⟨Z156,(R Z4530 u102 102),Z156,Z156⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨Z2306,Z5864,Z2306,Z2306⟩,Z3498⟩,⟨⟨(R u71 Z367 71),(R Z4740 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R u7 Z714 7),(R Z4882 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),(R Z5505 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2809 126),(R Z7753 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4039⟩,⟨⟨(R Z887 u20 20),(R Z5007 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),Z5703,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 (R u107 Z3058 107) 121),Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4628,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2409,Z6788,Z2409,Z2409⟩,Z3547⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4784,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1421,(R Z5417 u127 127),Z1421,Z1421⟩,⟨(R Z2634 u52 52),(R Z7452 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3828⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R Z5606 u102 102),Z1654,Z1654⟩,⟨Z2848,(R Z7845 u108 108),Z2848,Z2848⟩,Z4096⟩,⟨⟨(R u84 Z944 84),(R Z5041 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2007 71),(R Z5736 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3234 u61 61) u64 64),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4450,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1054 93),Z5210,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2061,Z5824,Z2061,Z2061⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R Z4671 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),(R Z5352 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2461,Z6864,Z2461,Z2461⟩,Z3644⟩,⟨⟨(R u74 Z575 74),Z4811,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u93 Z1490 93),(R Z5459 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7592 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3884⟩,⟨⟨Z801,(R Z4955 u102 102),Z801,Z801⟩,⟨(R Z1790 u43 43),(R Z5655 u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u116 Z2910 116),Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4504,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,Z5253,Z1106,Z1106⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z5846 u127 127),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3443⟩,⟨⟨(R u7 Z339 7),Z4715,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5372 u102 102) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2509 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨Z654,(R Z4848 u127 127),Z654,Z654⟩,⟨Z1562,Z5492,Z1562,Z1562⟩,⟨Z2757,(R Z7714 u108 108),Z2757,Z2757⟩,Z4004⟩,⟨⟨(R u65 Z845 65),(R Z4991 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5688,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u121 Z2962 121),Z4268⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4539 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),Z5289,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5869,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z386,Z4747,Z386,Z386⟩,⟨Z1370,Z5405,Z1370,Z1370⟩,⟨Z2560,Z7273,Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u7 Z722 7),(R Z4888 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩,Z4055⟩,⟨⟨Z897,(R (R Z5011 u102 102) u127 127),Z897,Z897⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z5707 u127 127),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4303⟩⟩,⟨⟨⟨Z268,Z4643,Z268,Z268⟩,⟨Z1182,Z5315,Z1182,Z1182⟩,⟨(R Z2423 u43 43),(R Z6808 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨Z514,Z4791,Z514,Z514⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u116 Z2644 116),(R Z7502 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3835⟩,⟨⟨Z771,Z4932,Z771,Z771⟩,⟨Z1658,Z5627,Z1658,Z1658⟩,Z2863,Z4107⟩,⟨⟨(R u84 Z997 84),Z5047,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),(R Z5740 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3304 126),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4466 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1067 93),Z5216,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2074,Z5829,Z2074,Z2074⟩,Z3382⟩,⟨⟨(R u71 Z327 71),Z4682,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),Z5358,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2472,(R Z6878 u108 108),Z2472,Z2472⟩,Z3651⟩,⟨⟨(R Z597 u108 108),Z4831,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5463 u102 102) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7613,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3963⟩,⟨⟨Z805,Z4962,Z805,Z805⟩,⟨(R u107 Z1805 107),(R Z5659 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2920,Z4234⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4522 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5257 u127 127),Z1114,Z1114⟩,⟨Z2260,Z5850,Z2260,Z2260⟩,Z3454⟩,⟨⟨(R u7 Z343 7),Z4723,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5393,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7192 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩,⟨⟨Z680,(R Z4855 u102 102),Z680,Z680⟩,⟨(R Z1574 u29 29),Z5496,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2766 u125 125),(R Z7734 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4020⟩,⟨⟨(R u65 Z853 65),Z4997,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5693,Z1879,Z1879⟩,(R u57 Z3020 57),Z4282⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4546 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6727 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3524⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4771,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1385,Z5409,Z1385,Z1385⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7322 u28 28),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u71 Z736 71),Z4896,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5595,Z1638,Z1638⟩,⟨Z2832,Z7779,Z2832,Z2832⟩,Z4063⟩,⟨⟨Z908,Z5033,Z908,Z908⟩,⟨(R u7 Z1986 7),(R Z5728 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u122 122),(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z287,(R Z4648 u127 127),Z287,Z287⟩,⟨Z1196,Z5321,Z1196,Z1196⟩,⟨Z2429,(R Z6825 u108 108),Z2429,Z2429⟩,Z3572⟩,⟨⟨(R u107 Z526 107),Z4796,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1431 84),(R Z5443 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2693 116),(R (R Z7527 u28 28) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3860⟩,⟨⟨Z779,Z4937,Z779,Z779⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5631 u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2874,(R Z4119 u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5052,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2022 71),(R Z5747 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4487,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨(R Z2079 u102 102),Z5833,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z4690 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R Z5362 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2490,Z6931,Z2490,Z2490⟩,Z3663⟩,⟨⟨(R u93 Z628 93),(R Z4838 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5484,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7627 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3985⟩,⟨⟨Z809,(R Z4980 u102 102),Z809,Z809⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,Z2928,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4526 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R Z5263 u102 102),Z1125,Z1125⟩,⟨(R (R Z2264 u42 42) u43 43),Z5858,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3471⟩,⟨⟨(R u71 Z363 71),Z4735,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u74 Z1328 74),Z5397,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u121 Z2541 121),(R Z7238 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨(R Z702 u110 110),Z4877,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1582 93),Z5501,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2771 u125 125),(R Z7740 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4030⟩,⟨⟨Z864,(R Z5001 u127 127),Z864,Z864⟩,⟨Z1914,Z5698,Z1914,Z1914⟩,(R u57 Z3033 57),Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4622,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5300,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6759,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3531⟩,⟨⟨(R u74 Z467 74),Z4779,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1390,Z5413,Z1390,Z1390⟩,⟨(R u116 (R u98 Z2602 98) 116),(R Z7444 u28 28),(R u116 (R u98 Z2602 98) 116),(R u116 (R u98 Z2602 98) 116)⟩,Z3823⟩,⟨⟨(R u71 Z745 71),(R Z4900 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R Z5601 u102 102),Z1642,Z1642⟩,⟨Z2837,(R Z7827 u108 108),Z2837,Z2837⟩,(R Z4078 u102 102)⟩,⟨⟨(R Z938 u20 20),Z5037,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5732 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4323⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4657,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1203 u20 20),Z5340,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2438 107),(R Z6839 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩,⟨⟨Z540,Z4801,Z540,Z540⟩,⟨(R u84 Z1438 84),Z5449,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7557 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3864⟩,⟨⟨Z787,Z4944,Z787,Z787⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2878,Z4203⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5196,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2036,(R (R Z5752 u102 102) u127 127),Z2036,Z2036⟩,Z3335,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1049 u29 29),Z5203,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2047,Z5821,Z2047,Z2047⟩,Z3353⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z5347,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2456 46),Z6849,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3619⟩,⟨⟨Z564,Z4808,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5456 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7588 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3881⟩,⟨⟨Z798,Z4949,Z798,Z798⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,Z2907,Z4224⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1099 u54 54),Z5250,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u107 Z2233 107),Z5841,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3427⟩,⟨⟨(R u7 Z336 7),(R Z4708 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5369 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2504 u110 110),(R Z6982 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3692⟩,⟨⟨(R u93 Z644 93),Z4845,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1546 126),Z5489,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2749,(R (R Z7693 u28 28) u108 108),Z2749,Z2749⟩,Z4001⟩,⟨⟨(R u1 Z823 1),Z4988,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1845 98),Z5685,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4265⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4531 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,(R Z5865 u127 127),Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u71 Z368 71),Z4743,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R Z5402 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩,⟨⟨(R u7 Z716 7),Z4883,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R u126 Z2813 126),(R (R Z7755 u28 28) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4042⟩,⟨⟨(R u84 Z891 84),(R Z5008 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u46 Z1926 46),(R Z5704 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z3059 121),Z4294⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4631,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5309 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2411,(R Z6789 u108 108),Z2411,Z2411⟩,Z3548⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4786,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u84 Z1422 84),Z5431,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2635 u52 52),(R Z7470 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3829⟩,⟨⟨Z758,(R Z4926 u102 102),Z758,Z758⟩,⟨Z1655,(R (R Z5607 u102 102) u127 127),Z1655,Z1655⟩,Z2852,Z4098⟩,⟨⟨(R u84 Z945 84),Z5042,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2010 71),(R (R Z5737 u102 102) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3301 126),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4458,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1056,(R Z5211 u102 102),Z1056,Z1056⟩,⟨Z2062,Z5825,Z2062,Z2062⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z4672 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5355,Z1222,Z1222⟩,⟨Z2463,(R Z6865 u108 108),Z2463,Z2463⟩,Z3645⟩,⟨⟨Z578,(R Z4812 u127 127),Z578,Z578⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5460 u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u116 Z2709 116),(R (R Z7593 u28 28) u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3886⟩,⟨⟨Z802,Z4958,Z802,Z802⟩,⟨(R Z1791 u43 43),(R Z5656 u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2912,Z4228⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5254,Z1108,Z1108⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z5847,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3446⟩,⟨⟨(R u7 Z340 7),Z4716,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5390,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2512 57),(R Z7000 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩,⟨⟨(R u46 Z667 46),(R Z4851 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1563,(R Z5493 u127 127),Z1563,Z1563⟩,⟨Z2758,Z7715,Z2758,Z2758⟩,(R Z4006 u102 102)⟩,⟨⟨(R u65 Z847 65),Z4994,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1857 98),Z5689,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4269 u102 102)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4540 u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z5870 u127 127),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z387,Z4749,Z387,Z387⟩,⟨Z1373,Z5406,Z1373,Z1373⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7274 u108 108),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u7 Z723 7),Z4892,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5592,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R (R Z7763 u28 28) u108 108),Z2826,Z2826⟩,Z4058⟩,⟨⟨(R u84 Z901 84),Z5029,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,(R Z5725 u102 102),Z1977,Z1977⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4304⟩⟩,⟨⟨⟨Z269,Z4644,Z269,Z269⟩,⟨Z1184,(R Z5316 u102 102),Z1184,Z1184⟩,⟨Z2425,Z6811,Z2425,Z2425⟩,Z3566⟩,⟨⟨(R Z515 u43 43),Z4792,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1428 84),Z5439,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2645 116),(R Z7508 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3854⟩,⟨⟨Z772,Z4933,Z772,Z772⟩,⟨Z1659,Z5628,Z1659,Z1659⟩,Z2864,Z4111⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5049,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2018 71),(R Z5741 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3305 126),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4470 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,Z5217,Z1072,Z1072⟩,⟨Z2076,Z5830,Z2076,Z2076⟩,Z3384⟩,⟨⟨(R u71 Z328 71),Z4683,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,Z5359,Z1232,Z1232⟩,⟨(R Z2479 u64 64),(R Z6907 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3656⟩,⟨⟨Z599,Z4832,Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5481,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u116 Z2713 116),(R Z7614 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3967⟩,⟨⟨Z806,Z4964,Z806,Z806⟩,⟨Z1814,(R Z5660 u102 102),Z1814,Z1814⟩,(R u116 Z2921 116),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4523 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5260 u102 102),Z1121,Z1121⟩,⟨Z2261,Z5853,Z2261,Z2261⟩,Z3458⟩,⟨⟨(R u7 Z344 7),(R Z4726 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5394,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u57 Z2525 57),Z7195,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3754⟩,⟨⟨(R u74 Z683 74),(R Z4857 u102 102),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1579 u29 29),Z5497,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2767 u125 125),(R Z7735 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4022⟩,⟨⟨(R u65 Z854 65),Z4998,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z5694,Z1893,Z1893⟩,(R u57 Z3022 57),Z4283⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4547 u102 102),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u7 Z1148 7),Z5295,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6753,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3527⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4772,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1386,Z5410,Z1386,Z1386⟩,⟨(R u98 Z2596 98),(R Z7356 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3805⟩,⟨⟨(R u71 Z739 71),(R Z4897 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,Z5596,Z1639,Z1639⟩,⟨Z2833,(R Z7787 u108 108),Z2833,Z2833⟩,Z4071⟩,⟨⟨(R Z915 u66 66),Z5034,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u7 Z1987 7),(R Z5729 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126),Z4319⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4651,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1197,Z5323,Z1197,Z1197⟩,⟨Z2431,Z6832,Z2431,Z2431⟩,Z3575⟩,⟨⟨(R u107 Z529 107),Z4797,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1434 84),Z5446,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2694 116),(R Z7530 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩,⟨⟨Z780,Z4939,Z780,Z780⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5632,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R Z2875 u127 127),Z4191⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5053 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2023 71),(R Z5748 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5236 u102 102),Z1082,Z1082⟩,⟨(R Z2080 u102 102),(R Z5834 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3390⟩,⟨⟨(R u71 Z332 71),(R Z4691 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z5365 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2500,(R Z6949 u28 28),Z2500,Z2500⟩,Z3671⟩,⟨⟨Z629,Z4841,Z629,Z629⟩,⟨(R u126 Z1539 126),Z5485,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7633 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3987⟩,⟨⟨Z810,Z4983,Z810,Z810⟩,⟨Z1827,Z5681,Z1827,Z1827⟩,(R u57 Z2939 57),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4527 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5264 u102 102),Z1126,Z1126⟩,⟨Z2295,(R Z5859 u127 127),Z2295,Z2295⟩,Z3472⟩,⟨⟨(R u71 Z364 71),Z4736,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1336 u122 122),Z5398,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2542 121),(R Z7244 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),Z4879,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R Z5502 u127 127),Z1584,Z1584⟩,⟨(R u126 Z2800 126),(R Z7749 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4034⟩,⟨⟨Z873,(R Z5004 u102 102),Z873,Z873⟩,⟨(R Z1919 u102 102),Z5699,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z3046 121),Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6760 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3534⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4780,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1391,(R Z5414 u127 127),Z1391,Z1391⟩,⟨(R u98 Z2605 98),(R Z7446 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3825⟩,⟨⟨(R u71 Z746 71),Z4901,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z5602 u102 102),Z1646,Z1646⟩,⟨Z2838,(R Z7829 u108 108),Z2838,Z2838⟩,(R Z4079 u102 102)⟩,⟨⟨(R Z940 u20 20),Z5038,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5733 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231,Z4324⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4659,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R Z5341 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2440 107),(R Z6841 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3613⟩,⟨⟨Z546,(R Z4802 u102 102),Z546,Z546⟩,⟨Z1439,Z5450,Z1439,Z1439⟩,⟨(R u116 Z2700 116),(R Z7563 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3866⟩,⟨⟨Z788,Z4945,Z788,Z788⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5641,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,Z2888,Z4206⟩,⟨⟨(R u84 Z1017 84),(R Z5197 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2041,Z5817,Z2041,Z2041⟩,Z3339,(R Z4427 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1051 93),Z5204,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2052,(R Z5822 u127 127),Z2052,Z2052⟩,Z3355⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z5348,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2458 46),Z6851,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3620⟩,⟨⟨(R u74 Z573 74),Z4809,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u93 Z1485 93),(R Z5457 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2706 116),(R Z7590 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3882⟩,⟨⟨Z799,(R Z4951 u127 127),Z799,Z799⟩,⟨(R Z1787 u43 43),Z5650,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2908,Z4225⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5251,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u107 Z2234 107),(R Z5842 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3428⟩,⟨⟨(R u7 Z337 7),Z4711,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5370 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6992 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3696⟩,⟨⟨Z647,Z4846,Z647,Z647⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨Z2752,(R Z7696 u28 28),Z2752,Z2752⟩,Z4002⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z5686 u127 127),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u121 Z2955 121),Z4266⟩⟩,⟨⟨⟨Z163,(R Z4534 u102 102),Z163,Z163⟩,⟨(R u7 Z1135 7),Z5287,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2321 u61 61),Z5866,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R u71 Z369 71),Z4744,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),Z5403,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2551 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨(R u7 Z719 7),Z4885,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5587 u102 102),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z7758 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5009 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z5705,Z1928,Z1928⟩,(R u121 (R u107 Z3060 107) 121),Z4298⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4637,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2415,Z6799,Z2415,Z2415⟩,Z3550⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4787,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u84 Z1425 84),Z5435,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2640 116),(R Z7479 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3830⟩,⟨⟨Z761,Z4929,Z761,Z761⟩,⟨Z1656,Z5625,Z1656,Z1656⟩,Z2854,Z4099⟩,⟨⟨(R u84 Z952 84),Z5043,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2012 71),(R Z5738 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3302 126),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1058 93),Z5214,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2064,Z5826,Z2064,Z2064⟩,Z3373⟩,⟨⟨(R u71 Z325 71),Z4674,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,Z5356,Z1223,Z1223⟩,⟨(R u46 Z2467 46),(R Z6870 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3647⟩,⟨⟨(R u74 Z583 74),Z4826,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5461 u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3911⟩,⟨⟨Z803,Z4959,Z803,Z803⟩,⟨(R u107 Z1793 107),(R Z5657 u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2913,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5255,Z1109,Z1109⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z5848,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3449⟩,⟨⟨(R u7 Z341 7),(R Z4719 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨(R u57 Z2515 57),(R Z7018 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4852 u102 102),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1571,Z5494,Z1571,Z1571⟩,⟨Z2761,(R Z7723 u108 108),Z2761,Z2761⟩,(R Z4007 u102 102)⟩,⟨⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5691,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z3018,(R Z4270 u102 102)⟩⟩,⟨⟨⟨Z185,(R Z4542 u102 102),Z185,Z185⟩,⟨(R u7 Z1143 7),(R Z5291 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5871 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R Z4750 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R Z5407 u127 127),Z1374,Z1374⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7275,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z725 7),(R Z4893 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z5593,Z1633,Z1633⟩,⟨Z2827,(R (R Z7765 u28 28) u108 108),Z2827,Z2827⟩,Z4059⟩,⟨⟨(R u84 Z903 84),Z5030,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1981 7),(R Z5726 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4306⟩⟩,⟨⟨⟨Z270,(R Z4646 u127 127),Z270,Z270⟩,⟨Z1186,Z5319,Z1186,Z1186⟩,⟨(R Z2426 u43 43),Z6813,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3568⟩,⟨⟨(R Z518 u43 43),Z4793,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1429 84),Z5441,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2647 116),(R Z7512 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R u1 Z1672 1),Z5629,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2872 u127 127),Z4114⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5050 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2019 71),(R (R Z5742 u102 102) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3306 126),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4485,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R Z2077 u102 102),(R Z5831 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5360,Z1235,Z1235⟩,⟨Z2488,Z6920,Z2488,Z2488⟩,Z3658⟩,⟨⟨(R Z620 u29 29),Z4835,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5482,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2719,Z7615,Z2719,Z2719⟩,(R Z3971 u127 127)⟩,⟨⟨Z807,(R Z4965 u127 127),Z807,Z807⟩,⟨Z1818,(R Z5661 u102 102),Z1818,Z1818⟩,(R u116 Z2923 116),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4524 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5261 u102 102),Z1123,Z1123⟩,⟨Z2262,(R Z5856 u127 127),Z2262,Z2262⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R Z4730 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5395,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),(R Z7217 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R u74 Z689 74),(R (R Z4858 u102 102) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u93 Z1580 93),(R Z5498 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2769 u125 125),(R Z7736 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4024⟩,⟨⟨(R u65 Z856 65),Z4999,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5695,Z1894,Z1894⟩,(R u57 Z3029 57),Z4284⟩⟩,⟨⟨⟨Z194,(R (R Z4551 u102 102) u127 127),Z194,Z194⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6754 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3528⟩,⟨⟨(R u65 Z424 65),Z4776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z5411 u127 127),Z1388,Z1388⟩,⟨(R u116 (R u98 Z2598 98) 116),(R (R Z7358 u28 28) u108 108),(R u116 (R u98 Z2598 98) 116),(R u116 (R u98 Z2598 98) 116)⟩,Z3806⟩,⟨⟨(R u71 Z740 71),Z4898,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5597 u127 127),Z1640,Z1640⟩,⟨Z2834,(R Z7793 u108 108),Z2834,Z2834⟩,Z4074⟩,⟨⟨Z917,(R Z5035 u127 127),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z5730 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126),Z4321⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4654,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1198,Z5324,Z1198,Z1198⟩,⟨(R u107 Z2432 107),Z6834,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3579⟩,⟨⟨(R u107 Z535 107),(R Z4798 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1435 84),Z5447,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7548 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3862⟩,⟨⟨Z782,Z4940,Z782,Z782⟩,⟨(R u65 Z1698 65),(R Z5637 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2876 u127 127),Z4192⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5054,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2030,(R (R Z5749 u102 102) u127 127),Z2030,Z2030⟩,Z3328,Z4421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨Z2081,Z5835,Z2081,Z2081⟩,Z3422⟩,⟨⟨(R u71 Z333 71),Z4694,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5366 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6958,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3689⟩,⟨⟨(R u93 Z631 93),Z4842,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),Z5486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7648 u28 28) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3991⟩,⟨⟨Z811,Z4984,Z811,Z811⟩,⟨Z1836,Z5682,Z1836,Z1836⟩,(R u57 Z2941 57),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4528 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R Z5266 u102 102),Z1127,Z1127⟩,⟨(R u46 Z2297 46),Z5860,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3475⟩,⟨⟨(R u71 Z365 71),Z4738,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨(R u121 Z2544 121),(R Z7248 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩,⟨⟨(R u7 Z710 7),Z4880,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1590 93),Z5503,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2803 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4036⟩,⟨⟨Z882,(R Z5005 u102 102),Z882,Z882⟩,⟨(R Z1920 u102 102),(R Z5701 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 (R u107 Z3047 107) 121),Z4288⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5302 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,(R Z6783 u28 28),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4782,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1392,Z5415,Z1392,Z1392⟩,⟨Z2613,(R Z7448 u28 28),Z2613,Z2613⟩,Z3826⟩,⟨⟨(R u71 Z748 71),(R Z4902 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R Z5604 u102 102),Z1652,Z1652⟩,⟨Z2839,(R Z7839 u108 108),Z2839,Z2839⟩,Z4093⟩,⟨⟨(R Z941 u20 20),Z5039,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5734 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3232 u61 61) u64 64),(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4660,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5344,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2451 u127 127),(R Z6843 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3615⟩,⟨⟨Z551,Z4805,Z551,Z551⟩,⟨(R u84 Z1440 84),Z5451,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3868⟩,⟨⟨Z791,Z4946,Z791,Z791⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5642 u127 127),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4211 u102 102)⟩,⟨⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z2042,Z5818,Z2042,Z2042⟩,Z3341,Z4439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26292 ok26292)
