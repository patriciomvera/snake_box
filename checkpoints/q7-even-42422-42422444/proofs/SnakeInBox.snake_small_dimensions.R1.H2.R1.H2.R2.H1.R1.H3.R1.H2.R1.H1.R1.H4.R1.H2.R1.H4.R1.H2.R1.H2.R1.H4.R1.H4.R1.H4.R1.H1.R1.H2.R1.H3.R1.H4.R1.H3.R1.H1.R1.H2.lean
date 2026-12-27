import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s24554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131953610252400) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 7674638242969750470664) (lf 11476967587) (lf 11476967587)) (lf 114912724082829) (lf 129207851638955)) (node (node (lf 81000833945388945089052676) (lf 1053962169773539418) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686315) (lf 7969876226739257507860) (lf 11879686315) (lf 11879686315)) (lf 14698569923) (lf 1859763)) (node (node (lf 14161191059) (lf 1026922981836488762) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 6493992588950267789338) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16711884953) (lf 3391773)) (node (node (lf 120409073885339) (lf 1117024664016519264) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 7969786164642314584102) (lf 117111747289283) (lf 117111747289283)) (lf 1013431976446263456) (lf 3424613))) (node (node (node (lf 1597575) (lf 136354072715354) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 7453151215494289850380) (lf 810742502000967812) (lf 810742502000967812)) (lf 6375989319) (lf 110621361578709332299202606)) (node (node (lf 385031) (lf 1117010365801742364) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 6125039690877872898070) (lf 7449468971) (lf 7449468971)) (lf 117112082825364) (lf 16577781975)) (node (node (lf 117108525703317) (lf 136354878373990) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532085) (lf 7969885237237047148570) (lf 1532085) (lf 1532085)) (lf 1826911) (lf 3522861)) (node (node (lf 88521223397525) (lf 855777395541000234) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504854511622) (lf 7969849220534656024624) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1876069) (lf 3441009))) (node (node (node (lf 10000343173) (lf 1008900884732313644) (lf 10000343173) (lf 10000343173)) (node (lf 401447) (lf 7010501415318493364236) (lf 401447) (lf 401447)) (lf 62128917192721) (lf 9372026984762366017742)) (node (node (lf 1433759) (lf 1117010366875484204) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 7674611229068567592982) (lf 401453) (lf 401453)) (lf 122609976533143) (lf 140204243140798)) (node (node (lf 10256777031044682629126) (lf 1117009269511323724) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019321196298414) (lf 8191147090228696973344) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 123710025162911) (lf 3293511)) (node (node (lf 10805829787) (lf 5903633718300100444168) (lf 10805829787) (lf 10805829787)) (node (lf 1777861) (lf 8191291221909447508030) (lf 1777861) (lf 1777861)) (lf 15504007335) (lf 3359103))) (node (node (node (lf 1630343) (lf 112162401091660) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 6493929535256949604372) (lf 129205167022243) (lf 129205167022243)) (lf 16175079633) (lf 132507124760752)) (node (node (lf 11879456909) (lf 136353670398036) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 7969885235038023893014) (lf 12550856883) (lf 12550856883)) (lf 136903762043093) (lf 3211535)) (node (node (lf 119307817394327) (lf 1117012568717344854) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235326147) (lf 6494001601647080685604) (lf 15235326147) (lf 15235326147)) (lf 1843297) (lf 3490133)) (node (node (lf 6509830161) (lf 6493974564656153624584) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 8781623067663315697738) (lf 129207314784459) (lf 129207314784459)) (lf 1974503) (lf 128653062135914)))) (node (node (node (node (lf 286731) (lf 139650191646846) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8191246156226359771144) (lf 12013854883) (lf 12013854883)) (lf 936861435992506508) (lf 129207784521898)) (node (node (lf 112711552835717) (lf 136354475475040) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686309) (lf 7969903248337021779988) (lf 11879686309) (lf 11879686309)) (lf 48933972254741) (lf 958549)) (node (node (lf 12013756563) (lf 1026937275487649876) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7969741122048971030554) (lf 1531963) (lf 1531963)) (lf 1558297154224275530) (lf 3227943)) (node (node (lf 8043492070650799079562) (lf 1117024664284954724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369609413) (lf 8781650069469870669862) (lf 15369609413) (lf 15369609413)) (lf 7181475939) (lf 3408231))) (node (node (node (lf 1335443) (lf 1035953265466703883) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8781316788803793485836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448519) (lf 132507192090831)) (node (node (lf 81605370723245044590002182) (lf 1117021360918183964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 7969714098252183502870) (lf 11879702699) (lf 11879702699)) (lf 52232775720983) (lf 3113076)) (node (node (lf 117110136283269) (lf 139654621216894) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482909) (lf 8191327230915257237530) (lf 1482909) (lf 1482909)) (lf 53332690034719) (lf 3277119)) (node (node (lf 720662262378037388) (lf 1071953476190060592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909063) (lf 7969903263730184568880) (lf 15503909063) (lf 15503909063)) (lf 1603345245796859940) (lf 3359091))) (node (node (node (lf 13221601413) (lf 102266662223930) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 7010528436916257636364) (lf 3288637449) (lf 3288637449)) (lf 14027448525) (lf 9372026984762097385646)) (node (node (lf 1187857) (lf 1117019162968637484) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 7231916392896497319958) (lf 7583703057) (lf 7583703057)) (lf 8191327264458147414166) (lf 3227907)) (node (node (lf 118209782161559) (lf 1117018065604477004) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 8191210140623480274976) (lf 516145) (lf 516145)) (lf 140202699612375) (lf 3244363)) (node (node (lf 10671579287) (lf 6493929528659879837704) (lf 10671579287) (lf 10671579287)) (node (lf 1777801) (lf 8781650082664010203198) (lf 1777801) (lf 1777801)) (lf 15503777959) (lf 3506559))) (node (node (node (lf 10268844169) (lf 123157517369440) (lf 10268844169) (lf 10268844169)) (node (lf 8633913990596238000266) (lf 6125012668180596998164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8855446076609906966672) (lf 958515)) (node (node (lf 14026940553) (lf 1035953270701211748) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 8781587010278994346006) (lf 99517816152213) (lf 99517816152213)) (lf 123709622509721) (lf 3326223)) (node (node (lf 720660063086346376) (lf 1117021364810498134) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 7969759141945038684196) (lf 14161633475) (lf 14161633475)) (lf 53332287299617) (lf 3391835)) (node (node (lf 123705863905425) (lf 7231862342004387381256) (lf 123705863905425) (lf 123705863905425)) (lf 8043708269824413548682) (lf 2040037) (lf 136349911965724)))) (node (node (node (node (lf 548899) (lf 136353133191244) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 5903624713299868942348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1695823) (lf 69826572574827)) (node (node (lf 7527046280383705464964) (lf 136355549216880) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 8191327227616722354196) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308436063486509076) (lf 7986798679)) (node (node (lf 46731190509587) (lf 136354073067610) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629402) (lf 7969759136447480545306) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610245066955) (lf 3408169)) (node (node (lf 1286173) (lf 1144050660230021222) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 8781442906086034505770) (lf 15369543813) (lf 15369543813)) (lf 15369789635) (lf 3441003))) (node (node (node (lf 872488965) (lf 136355549110384) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 6272586616372495335436) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966972619) (lf 140203907735727)) (node (node (lf 1433745) (lf 1026920782142144556) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 6272640665065582018582) (lf 11745452199) (lf 11745452199)) (lf 122610110882003) (lf 1720444884563640382)) (node (node (lf 7822230220957683957892) (lf 1117010367815008314) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341807) (lf 7969732118148251156512) (lf 4228341807) (lf 4228341807)) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 4228128799) (lf 6051162634893771505672) (lf 4228128799) (lf 4228128799)) (node (lf 1630405) (lf 8781623053369664536624) (lf 1630405) (lf 1630405)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 123157383151712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 7969786150348663422988) (lf 1400875) (lf 1400875)) (lf 16174948559) (lf 202317723713616)) (node (node (lf 2214731785) (lf 125356540854372) (lf 2214731785) (lf 2214731785)) (node (lf 131953275027628) (lf 8191147084731138834454) (lf 131953275027628) (lf 131953275027628)) (lf 9076798001593970114710) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 1117010369559838804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926021586976) (lf 8781532972581023940640) (lf 175926021586976) (lf 175926021586976)) (lf 140202699579599) (lf 3490125)) (node (node (lf 14966579351) (lf 7453160220494521352200) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 8191327254005001420868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805726941383) (lf 12080840839))) (node (node (node (lf 352267) (lf 131953610391664) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 7674566191972782178324) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 1144039661758300260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 6125039693076896153626) (lf 105015642841239) (lf 105015642841239)) (lf 15101272277) (lf 3277079)) (node (node (lf 972865490711134344) (lf 1117018066544001114) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55531042021443) (lf 8781442902787499622436) (lf 55531042021443) (lf 55531042021443)) (lf 1585320401054597152) (lf 3277151)) (node (node (lf 1008894837821505680) (lf 6494001586253917896712) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1679437) (lf 61030076604459) (lf 126455917625355)))) (node (node (node (node (lf 1335429) (lf 1080981567373705302) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 6493920523659648335884) (lf 125905692565667) (lf 125905692565667)) (lf 7449747535) (lf 69826438324327)) (node (node (lf 253969) (lf 136351656935452) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 7010456384819777716246) (lf 4228259887) (lf 4228259887)) (lf 119311307415701) (lf 16712130743)) (node (node (lf 117108257235091) (lf 136354744156260) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550758555) (lf 7969786158045244817434) (lf 12550758555) (lf 12550758555)) (lf 122060489244826) (lf 3326251)) (node (node (lf 18143888187405) (lf 666609718516678668) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 7969903260431649685546) (lf 125908377182341) (lf 125908377182341)) (lf 15504007331) (lf 3309935))) (node (node (node (lf 2483200005) (lf 98967590469676) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 6125039685380314759180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040845519) (lf 140203773485263)) (node (node (lf 1695883) (lf 1144014372453990444) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7305658333195195957270) (lf 16040452263) (lf 16040452263)) (lf 135804250415255) (lf 140204310388927)) (node (node (lf 1252017190627065862) (lf 1117019163908161594) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 140200551866551) (lf 7231916398394055458848) (lf 140200551866551) (lf 140200551866551)) (lf 140202833862875) (lf 3162439)) (node (node (lf 6375596059) (lf 5682263782215928414216) (lf 6375596059) (lf 6375596059)) (node (lf 1777863) (lf 7674737351848366751806) (lf 1777863) (lf 1777863)) (lf 61029808136231) (lf 3441021))) (node (node (node (lf 581639) (lf 131953476173936) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8781541968785162420236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027432081) (lf 16175194321)) (node (node (lf 5436088337) (lf 139650192015486) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 7969849206241004863510) (lf 1466419) (lf 1466419)) (lf 189122443157590) (lf 3326217)) (node (node (lf 88520954929301) (lf 1117019165652992084) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 7969930276531855818784) (lf 5033746499) (lf 5033746499)) (lf 9371954918371161194654) (lf 3342673)) (node (node (lf 2214846493) (lf 5903651732698609958920) (lf 2214846493) (lf 2214846493)) (node (lf 120410416455883) (lf 8781623065464292442182) (lf 120410416455883) (lf 120410416455883)) (lf 9076870067985174806694) (lf 112160387719244))) (node (node (node (lf 1400971) (lf 136351925338170) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 7969759133148945661972) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14295916691) (lf 2023651)) (node (node (lf 1812127763) (lf 136355146793066) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 7969714100451206758426) (lf 135802505322647) (lf 135802505322647)) (lf 136903762026649) (lf 3244315)) (node (node (lf 32437539397651) (lf 1144050659424714842) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953940565911115702276) (lf 6494019617145101828134) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 123709958062288) (lf 3490145)) (node (node (lf 2617548835) (lf 8781397851398063046664) (lf 2617548835) (lf 2617548835)) (lf 44535388872717) (lf 1630361895557480490) (lf 16644472971))))) (node (node (node (node (node (lf 155653) (lf 16644489223) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 7969786148149640167432) (lf 12013838499) (lf 12013838499)) (lf 112713566560397) (lf 130857656139978)) (node (node (lf 81000834017446539126980612) (lf 136354072821850) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 7969885233938512265236) (lf 11611234469) (lf 11611234469)) (lf 14698569875) (lf 1728691)) (node (node (lf 10403111059) (lf 1053944579600760890) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 7010501423015074758682) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9150593986187843240088) (lf 3490077)) (node (node (lf 120407194820755) (lf 1144050659827368032) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 8781442903887011250214) (lf 125907840311491) (lf 125907840311491)) (lf 123709555343520) (lf 3457381))) (node (node (node (lf 1204363) (lf 1035951066443415563) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 7674512144379207122956) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449731143) (lf 110621361574202983892762670)) (node (node (lf 385055) (lf 1117015863359963164) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 6493974572352735019030) (lf 4228243495) (lf 4228243495)) (lf 118761551593620) (lf 16577781943)) (node (node (lf 99516071190661) (lf 1144040761404145766) (lf 99516071190661) (lf 99516071190661)) (node (lf 1532077) (lf 8191246166121964421146) (lf 1532077) (lf 1532077)) (lf 53332690034775) (lf 3359035)) (node (node (lf 10537361557) (lf 855780694075883568) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 8191210149419573297200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1603345245797105732) (lf 3457393))) (node (node (node (lf 11074084997) (lf 136350985814060) (lf 11074084997) (lf 11074084997)) (node (lf 3288653833) (lf 7969732107153134878732) (lf 3288653833) (lf 3288653833)) (lf 12396644407632502292496) (lf 9372026984762366017710)) (node (node (lf 1695903) (lf 1117012565898772524) (lf 1695903) (lf 1695903)) (node (lf 7583703085) (lf 7969759134248457289750) (lf 7583703085) (lf 7583703085)) (lf 135804653068439) (lf 140203706269886)) (node (node (lf 100615582834835) (lf 1117010369022967884) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019321196298398) (lf 8781442900588476366880) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 140202833862863) (lf 3342663)) (node (node (lf 10805829783) (lf 6051207670890045292552) (lf 10805829783) (lf 10805829783)) (node (lf 1613961) (lf 8781587032269226901566) (lf 1613961) (lf 1613961)) (lf 16577847527) (lf 3383707))) (node (node (node (lf 1122313) (lf 116560447602772) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 7010438369321756573716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101206673) (lf 974965)) (node (node (lf 14026940557) (lf 136353804615766) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 7969903249436533407766) (lf 12282388643) (lf 12282388643)) (lf 119311441764505) (lf 3244303)) (node (node (lf 119307280507017) (lf 1117015867252277334) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 7674593222366639472676) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3277145)) (node (node (lf 123705863954585) (lf 6125057697579801018376) (lf 123705863954585) (lf 123705863954585)) (node (lf 129206509461699) (lf 8781623070961850581072) (lf 129206509461699) (lf 129206509461699)) (lf 2040039) (lf 16644243595)))) (node (node (node (node (lf 548875) (lf 1053944576715079738) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8191327221019652587528) (lf 15235080355) (lf 15235080355)) (lf 114362968260748) (lf 1071985919098699946)) (node (node (lf 112711552966797) (lf 136354743910500) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7969930269934786052116) (lf 97318390243469) (lf 97318390243469)) (lf 12544308436063486623812) (lf 2023543)) (node (node (lf 14161240211) (lf 1035944474742407252) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 6494019610548032061466) (lf 34638576050203) (lf 34638576050203)) (lf 1558297154224275482) (lf 3260711)) (node (node (lf 8043618172539944263818) (lf 1144050660095803492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758931077) (lf 7010555475006696325162) (lf 13758931077) (lf 13758931077)) (lf 7181492323) (lf 3424615))) (node (node (node (lf 1597587) (lf 136354743804004) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 7969669056758351577100) (lf 100617059360931) (lf 100617059360931)) (lf 14966989007) (lf 132507192090799)) (node (node (lf 1187979) (lf 1117024659453116444) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8191075027137100775446) (lf 11879702695) (lf 11879702695)) (lf 48934106488855) (lf 2089087)) (node (node (lf 6641530511650192507012) (lf 1117004870256787514) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1417373) (lf 8781623041275036631066) (lf 1417373) (lf 1417373)) (lf 69825498701911) (lf 3350935)) (node (node (lf 1302559) (lf 5460866824533992112136) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 8191264192615101841456) (lf 127008023044291) (lf 127008023044291)) (lf 15369789637) (lf 3252619))) (node (node (node (lf 11074183301) (lf 112162266873932) (lf 11074183301) (lf 11074183301)) (node (lf 303113) (lf 7453250294686092181516) (lf 303113) (lf 303113)) (lf 123709085573325) (lf 9372022478413690945710)) (node (node (lf 1140957193) (lf 1117021361991925804) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 7305703369191469744150) (lf 132503030849709) (lf 132503030849709)) (lf 9076798002144061571222) (lf 3260675)) (node (node (lf 100615985488019) (lf 1117019165116121164) (lf 100615985488019) (lf 100615985488019)) (node (lf 516129) (lf 7674728328156437577760) (lf 516129) (lf 516129)) (lf 122610245099679) (lf 3260747)) (node (node (lf 12819095707) (lf 7010438362724686807048) (lf 12819095707) (lf 12819095707)) (node (lf 972891882010476680) (lf 8781541999571487998020) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407143526599) (lf 3539327))) (node (node (node (lf 684626317392527492) (lf 125356540624996) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 7969687075554907602964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728595) (lf 974947)) (node (node (lf 11879587985) (lf 1053967669210726500) (lf 11879587985) (lf 11879587985)) (node (lf 12148056213) (lf 8191327228716233981974) (lf 12148056213) (lf 12148056213)) (lf 16711885015) (lf 3162391)) (node (node (lf 7969714099905612644488) (lf 1117024663345430614) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 7010555471708161441828) (lf 15235375299) (lf 15235375299)) (lf 1585320401457315920) (lf 3473755)) (node (node (lf 725166411895472272) (lf 7674584199774221926408) (lf 725166411895472272) (lf 725166411895472272)) (lf 8634004080183119200394) (lf 2040049) (lf 136350985707564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353670062164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6051198665889813790732) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 69826572574823)) (node (node (lf 7527046286980976582794) (lf 139654620971134) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 8781623037976501747732) (lf 1433647) (lf 1433647)) (lf 119311307530437) (lf 17114800375)) (node (node (lf 46731190509573) (lf 136354475720800) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414162721943142426) (lf 8191120065332397817882) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610245066907) (lf 3195179)) (node (node (lf 18143888236565) (lf 1117024664687607914) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 7969849217236121141290) (lf 125908377247941) (lf 125908377247941)) (lf 15369789603) (lf 3457387))) (node (node (node (lf 2483101701) (lf 139654620864638) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 6493947545257412608012) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16040714443) (lf 140203773485287)) (node (node (lf 1695889) (lf 1035927981396901932) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 6494001593950499291158) (lf 12819226795) (lf 12819226795)) (lf 119311441748119) (lf 1720444884563509310)) (node (node (lf 7822230220957885309060) (lf 1117015865373229114) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228341791) (lf 6494001599448057430048) (lf 4228341791) (lf 4228341791)) (lf 105785658228184424395685918) (lf 3195205)) (node (node (lf 6375612447) (lf 6272523563778688778248) (lf 6375612447) (lf 6375612447)) (node (lf 13356277897) (lf 8781650074967428808752) (lf 13356277897) (lf 13356277897)) (lf 125909249589412) (lf 3375485))) (node (node (node (lf 73735) (lf 125356406407268) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 8781442889593360089100) (lf 58827831877675) (lf 58827831877675)) (lf 132506252353743) (lf 202317723713584)) (node (node (lf 3288473609) (lf 126456052482150) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 7231979443291280621590) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1777753) (lf 3178761)) (node (node (lf 7895918115861830975622) (lf 1117012568583127124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 7674737335355692335136) (lf 1597507) (lf 1597507)) (lf 140202699579551) (lf 3178833)) (node (node (lf 14966841503) (lf 7969669054559328321544) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 8781623064364780814404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 135805726941351) (lf 12080840843))) (node (node (node (lf 614411) (lf 16644489368) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 7969714097152671875092) (lf 24741897609229) (lf 24741897609229)) (lf 14430150867) (lf 811059)) (node (node (lf 1204243) (lf 1053968768722354278) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 6493974574551758274586) (lf 100617327796375) (lf 100617327796375)) (lf 123709622493337) (lf 3293463)) (node (node (lf 972865490711117960) (lf 1117019166055645274) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55531042086981) (lf 7969849213937586257956) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179345) (lf 3318163)) (node (node (lf 1008894837821472912) (lf 7453232278088559411208) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 44535388921925) (lf 1630363545429098570) (lf 16644472839)))) (node (node (node (node (lf 1597573) (lf 136353804279894) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 7010429357724455305228) (lf 125906229436579) (lf 125906229436579)) (lf 5302214727) (lf 61030076833839)) (node (node (lf 385041) (lf 1116994972638724124) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 7674539171474529533974) (lf 7449485359) (lf 7449485359)) (lf 118761551708356) (lf 17114783975)) (node (node (lf 117110136283283) (lf 1144039661892517988) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 8191147086930162090010) (lf 105015911276699) (lf 105015911276699)) (lf 122060489179290) (lf 3375405)) (node (node (lf 1279039888305635348) (lf 720652914045222924) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670172895966150788) (lf 8191327239711350259754) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772442819) (lf 3342703))) (node (node (node (lf 4630683653) (lf 100067102097452) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 6493974566855176880140) (lf 3288653861) (lf 3288653861)) (lf 1712209) (lf 140203773485231)) (node (node (lf 1302663) (lf 1116994973712465964) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7453232285785140805654) (lf 16040583343) (lf 16040583343)) (lf 122609976631495) (lf 140203773386943)) (node (node (lf 10256777031044682629126) (lf 1117021362931449914) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551833775) (lf 7305703374689027883040) (lf 140200551833775) (lf 140200551833775)) (lf 123710025195679) (lf 3211591)) (node (node (lf 4228112407) (lf 5903624711100845686792) (lf 4228112407) (lf 4228112407)) (node (lf 1630345) (lf 8781541996272953114686) (lf 1630345) (lf 1630345)) (lf 65427854647335) (lf 3473789))) (node (node (node (lf 1122439) (lf 16644472984) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 8781587004781436207116) (lf 129204361732267) (lf 129204361732267)) (lf 132506252353741) (lf 16175194289)) (node (node (lf 5436219409) (lf 136351925567546) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 8191210135125922136086) (lf 12282405043) (lf 12282405043)) (lf 189122443157588) (lf 3178765)) (node (node (lf 84122774184073) (lf 1117021364676280404) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 8781587015776552484896) (lf 13356277955) (lf 13356277955)) (lf 9371954918371161129118) (lf 3391829)) (node (node (lf 6509830175) (lf 7010456377123196321800) (lf 6509830175) (lf 6509830175)) (node (lf 129206509478091) (lf 8781650087062056714310) (lf 129206509478091) (lf 129206509478091)) (lf 16175128805) (lf 119856969113690))) (node (node (node (lf 1663115) (lf 136353133297740) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 7969786154746709934100) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698602707) (lf 2023635)) (node (node (lf 10134659219) (lf 1144042960293183594) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 8191075029336124031002) (lf 135801968320663) (lf 135801968320663)) (lf 16711950553) (lf 3277083)) (node (node (lf 50031738724379) (lf 1117018066946654304) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 7969759143044550311974) (lf 13758931139) (lf 13758931139)) (lf 1013431976446263456) (lf 3514795)) (node (node (lf 2885984291) (lf 6494019600652427411464) (lf 2885984291) (lf 2885984291)) (lf 1495239061920104460) (lf 131407411962059) (lf 117659959091286))))) (node (node (node (node (node (lf 548869) (lf 16644489351) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 8781442887394336833544) (lf 15235063971) (lf 15235063971)) (lf 114912724033677) (lf 130857656139946)) (node (node (lf 112709673787525) (lf 1026943870544150624) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 8781541973183208931348) (lf 95119232770189) (lf 95119232770189)) (lf 8043744303020015894674) (lf 135255098540210)) (node (node (lf 12013723795) (lf 136351925583930) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 7969732114849716273178) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1794139) (lf 3522845)) (node (node (lf 120409073868947) (lf 1117019166726733924) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182403) (lf 8191246172719034187814) (lf 125908377182403) (lf 125908377182403)) (lf 1859683) (lf 3506533))) (node (node (node (lf 1335435) (lf 136354475335776) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 7969660049559096819724) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7449862223) (lf 132507192090855)) (node (node (lf 647199) (lf 1117018062383251484) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 7010483406417541988374) (lf 7449468967) (lf 7449468967)) (lf 1761367) (lf 16577650871)) (node (node (lf 117108257235077) (lf 136355146809450) (lf 117108257235077) (lf 117108257235077)) (node (lf 1532061) (lf 8781541976481743814682) (lf 1532061) (lf 1532061)) (lf 53332690034767) (lf 3391803)) (node (node (lf 88521223348365) (lf 936845487368699952) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036163) (lf 8781532981377116962864) (lf 14430036163) (lf 14430036163)) (lf 1603345245797105700) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1144008873553674284) (lf 10000375941) (lf 10000375941)) (node (lf 319497) (lf 7969741114352389636108) (lf 319497) (lf 319497)) (lf 12396716465226540220432) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 1117015864433705004) (lf 1695919) (lf 1695919)) (node (lf 7583703085) (lf 8781415873493153955862) (lf 7583703085) (lf 7583703085)) (lf 135804116066455) (lf 1148553160883421374)) (node (node (lf 118207768879251) (lf 1117012568046256204) (lf 118207768879251) (lf 118207768879251)) (node (lf 1144019321196232862) (lf 7674701306558673305632) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 140202833862815) (lf 3162443)) (node (node (lf 12819112095) (lf 6124994647185017716744) (lf 12819112095) (lf 12819112095)) (node (lf 1777873) (lf 8191327250706466537534) (lf 1777873) (lf 1777873)) (lf 16040911015) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 117659959230550) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 7674521155976508391444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16174948497) (lf 958563)) (node (node (lf 10805715081) (lf 136354073051226) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 7969930271034297679894) (lf 12282388627) (lf 12282388627)) (lf 15101272279) (lf 3260687)) (node (node (lf 88520954912905) (lf 1117018066275565654) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161600707) (lf 7969741127546529169444) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3342681)) (node (node (lf 123705863938201) (lf 6272631650169745866760) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314800843) (lf 8781650092559614853200) (lf 129207314800843) (lf 129207314800843)) (lf 16712081637) (lf 1035913683047514123)))) (node (node (node (node (lf 286739) (lf 136351925231674) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 5534689831825006821388) (lf 12013887651) (lf 12013887651)) (lf 112713499443340) (lf 1957999)) (node (node (lf 6346382602072256233604) (lf 136354878128230) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 8191291198819703324692) (lf 11879686285) (lf 11879686285)) (lf 12544308436063486623764) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 136353670414420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 7305676349792728727578) (lf 32439015923739) (lf 32439015923739)) (lf 1558297154224209946) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 1117021365884239974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369674949) (lf 7969786166841337839658) (lf 15369674949) (lf 15369674949)) (lf 15504023779) (lf 3359083))) (node (node (node (lf 1597603) (lf 136354877718539) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 6051225687487578062860) (lf 127005875298467) (lf 127005875298467)) (lf 16040730831) (lf 140203907735783)) (node (node (lf 1187975) (lf 1144050655263965212) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 6125057705276382412822) (lf 12819243183) (lf 12819243183)) (lf 52232641470535) (lf 69826438225983)) (node (node (lf 7822122132367603810436) (lf 1117009268303364154) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102266662387868) (lf 6125057710773940551712) (lf 102266662387868) (lf 102266662387868)) (lf 69825364451415) (lf 3408193)) (node (node (lf 2214846491) (lf 5682227753418909384712) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 7969930285327948841008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369789605) (lf 3449251))) (node (node (node (lf 13221666949) (lf 116560313385044) (lf 13221666949) (lf 13221666949)) (node (lf 401417) (lf 7969759128750899150860) (lf 401417) (lf 401417)) (lf 132505178595533) (lf 1974385)) (node (node (lf 2214731789) (lf 1117024660526858284) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 7674638250666331865110) (lf 132503030833297) (lf 132503030833297)) (lf 9076770979996205891734) (lf 3318163)) (node (node (lf 118209782145171) (lf 1117021364139409484) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259873) (lf 7969876233336327274528) (lf 4228259873) (lf 4228259873)) (lf 140202699612367) (lf 3342667)) (node (node (lf 14966579355) (lf 7231799291609604079624) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 8191291225207982391364) (lf 1663051) (lf 1663051)) (lf 131407143526567) (lf 85772108652572))) (node (node (node (lf 106507) (lf 126456052252774) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 6125039689778361270292) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 974931)) (node (node (lf 14027071633) (lf 1080989266974998628) (lf 14027071633) (lf 14027071633)) (node (lf 99517749035156) (lf 8781623039076013375510) (lf 99517749035156) (lf 99517749035156)) (lf 14564384921) (lf 3211543)) (node (node (lf 972865490711134356) (lf 1144050659156279382) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8338874188302428700867) (lf 7231916400593078714404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1585320401457315872) (lf 3490139)) (node (node (lf 8264866511433774596240) (lf 7969732104954111623176) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8634058124478226456714) (lf 136355549855972) (lf 123157383012448)))) (node (node (node (node (lf 1138821) (lf 1008923970718318603) (lf 1138821) (lf 1138821)) (node (lf 6778298403) (lf 6124985642184786214924) (lf 6778298403) (lf 6778298403)) (lf 5436465223) (lf 62129856897071)) (node (node (lf 7527046286980775231620) (lf 1116987276057215004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 5903651740395191353366) (lf 3288719403) (lf 3288719403)) (lf 119311307530389) (lf 16712130791)) (node (node (lf 86321931657363) (lf 1035953270835429476) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325099) (lf 8781415875692177211418) (lf 12819325099) (lf 12819325099)) (lf 122610245001371) (lf 3260715)) (node (node (lf 18143888236557) (lf 1144050660498456682) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 8781532978078582079530) (lf 117111747289221) (lf 117111747289221)) (lf 15772475619) (lf 3260783))) (node (node (node (lf 4630585349) (lf 98966516727836) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 7010456379322219577356) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14966972615) (lf 131407411994831)) (node (node (lf 1302667) (lf 1080963977670688812) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 7010510428015306260502) (lf 16040452267) (lf 16040452267)) (lf 122610110881943) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 1117018064396517434) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 7969741125347505913888) (lf 8523341883) (lf 8523341883)) (lf 105785658223678075989245982) (lf 3227973)) (node (node (lf 2080595991) (lf 6493884492663606050824) (lf 2080595991) (lf 2080595991)) (node (lf 1712327) (lf 7969876249829001691198) (lf 1712327) (lf 1712327)) (lf 1892455) (lf 3391869))) (node (node (node (lf 188423) (lf 126455918035046) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 7969849200743446724620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101206733) (lf 1657386792661942320)) (node (node (lf 5435957257) (lf 131953610621040) (lf 5435957257) (lf 5435957257)) (node (lf 131953275027600) (lf 7305766419586253045782) (lf 131953275027600) (lf 131953275027600)) (lf 53332287348821) (lf 3227913)) (node (node (lf 7896026205551489900678) (lf 1117015867118059604) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4765294659) (lf 8781541979780278698016) (lf 4765294659) (lf 4765294659)) (lf 9371954918371161194702) (lf 3211601)) (node (node (lf 8191210140627843104918) (lf 8191029983444245594120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385788735498) (lf 8781560015069509140550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407143297191) (lf 12215058567))) (node (node (node (lf 1155211) (lf 139650191786110) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8191075026037589147668) (lf 26941055082509) (lf 26941055082509)) (lf 14698586323) (lf 679987)) (node (node (lf 1543675923) (lf 136354878357606) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7010483408616565243930) (lf 105015642742935) (lf 105015642742935)) (lf 16711885013) (lf 3326231)) (node (node (lf 1269787) (lf 1117021365078933594) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 7969903257133114802212) (lf 55531042021381) (lf 55531042021381)) (lf 123710025179297) (lf 3342687)) (node (node (lf 1008894837687255184) (lf 7674593206973476683784) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 44535388921869) (lf 1630363545429098538) (lf 16644472967)))) (node (node (node (node (lf 1204359) (lf 1144031962157006934) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 7231790286609372577804) (lf 125905692565637) (lf 125905692565637)) (lf 6375989323) (lf 69826438324303)) (node (node (lf 647185) (lf 1117004868243521564) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 7969687076654419230742) (lf 3154468903) (lf 3154468903)) (lf 118761551708308) (lf 17114783959)) (node (node (lf 86321931657349) (lf 1053968768856572006) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911211163) (lf 7969849208440028119066) (lf 105015911211163) (lf 105015911211163)) (lf 120410617757850) (lf 3391789)) (node (node (lf 1279039888305635340) (lf 792710508083281932) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027664488512300269574) (lf 8781623050071129653290) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772442787) (lf 3375473))) (node (node (node (lf 4630814725) (lf 954857689203769388) (lf 4630814725) (lf 4630814725)) (node (lf 319525) (lf 7969714092754625363980) (lf 319525) (lf 319525)) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 1433735) (lf 1117004869317263404) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8191102048734865047574) (lf 1450033) (lf 1450033)) (lf 122609976631447) (lf 140204243271902)) (node (node (lf 1252047976952643590) (lf 1117024661466382394) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 140200551833759) (lf 7674638256163890004000) (lf 140200551833759) (lf 140200551833759)) (lf 123710025162959) (lf 3227975)) (node (node (lf 6375596055) (lf 7969660047360073564168) (lf 6375596055) (lf 6375596055)) (node (lf 1712325) (lf 7969903271426765963326) (lf 1712325) (lf 1712325)) (lf 13208400242012121219110) (lf 3506557))) (node (node (node (lf 1237127) (lf 139650057568382) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 8191327223218675843084) (lf 129205167038635) (lf 129205167038635)) (lf 123709085556881) (lf 132507191877809)) (node (node (lf 9731940489) (lf 136353133527116) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 8781505945485701529622) (lf 12148170915) (lf 12148170915)) (lf 123709622509781) (lf 3244301)) (node (node (lf 119307280507029) (lf 1117024663211212884) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 8781623044573571514400) (lf 13624713411) (lf 13624713411)) (lf 9371954918370892693662) (lf 3424597)) (node (node (lf 53328528777233) (lf 6051252706886319079432) (lf 53328528777233) (lf 53328528777233)) (node (lf 120410282221763) (lf 8781587038866296668234) (lf 120410282221763) (lf 120410282221763)) (lf 1892581) (lf 125354527252580))) (node (node (node (lf 1155085) (lf 136353670168660) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 7969849205141493235732) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14430134467) (lf 2023603)) (node (node (lf 10403094675) (lf 136355549446256) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 8781370839695903424538) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101272217) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 1117019166458298464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 7453277330577507614758) (lf 14295802051) (lf 14295802051)) (lf 123709958062240) (lf 3375461)) (node (node (lf 2886000675) (lf 7969759126551875895304) (lf 2886000675) (lf 2886000675)) (lf 1495237412451287052) (lf 131407411962027) (lf 123157517230176))))) (node (node (node (node (node (lf 155659) (lf 16644489355) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 7969849198544423469064) (lf 11476983971) (lf 11476983971)) (lf 114362968260804) (lf 130857655943338)) (node (node (lf 112711552868493) (lf 1035951069798908000) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 7674755343157132083220) (lf 11611234445) (lf 11611234445)) (lf 1744981) (lf 958565)) (node (node (lf 14161207443) (lf 136353133543500) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7010510430214329516058) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 52232909840411) (lf 3211559)) (node (node (lf 6862900449933387776138) (lf 1117021365750022244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295867589) (lf 8191327237512327004198) (lf 14295867589) (lf 14295867589)) (lf 6913040483) (lf 3539301))) (node (node (node (lf 1597579) (lf 136354475368544) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 8191020978444014092300) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 140203907735787)) (node (node (lf 647215) (lf 1117019161894895644) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 7674566193072293806102) (lf 7449600047) (lf 7449600047)) (lf 52232775721031) (lf 16712122584)) (node (node (lf 117110136316053) (lf 136355549462640) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482925) (lf 7969903251635556663322) (lf 1482925) (lf 1482925)) (lf 69825498701915) (lf 3522875)) (node (node (lf 10805813389) (lf 999895882152001584) (lf 10805813389) (lf 10805813389)) (node (lf 15503843527) (lf 8781541988576371720240) (lf 15503843527) (lf 15503843527)) (lf 13134604253569890156580) (lf 3506545))) (node (node (node (lf 11074117765) (lf 12215287960) (lf 11074117765) (lf 11074117765)) (node (lf 401445) (lf 6494019602851450667020) (lf 401445) (lf 401445)) (lf 12396716473473078771728) (lf 9372026984762365821102)) (node (node (lf 7600842271574581133446) (lf 1117018063456993324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 925745) (lf 7010555464011580047382) (lf 925745) (lf 925745)) (lf 9076798002144061571270) (lf 3195139)) (node (node (lf 100615985504407) (lf 1117015866581188684) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 7969849211738563002400) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 122610245099727) (lf 3195211)) (node (node (lf 14966595743) (lf 6272568599774962565128) (lf 14966595743) (lf 14966595743)) (node (lf 1712265) (lf 8781623061066245931070) (lf 1712265) (lf 1712265)) (lf 16577781927) (lf 3441023))) (node (node (node (lf 10268778629) (lf 119858982486106) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695816810634) (lf 7969669061156398088212) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 132506252353681) (lf 958547)) (node (node (lf 11879456905) (lf 136354475704416) (lf 11879456905) (lf 11879456905)) (node (lf 12148170917) (lf 8191291199919214952470) (lf 12148170917) (lf 12148170917)) (lf 136904298930391) (lf 3293455)) (node (node (lf 119307817394325) (lf 1117019165787209814) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235342531) (lf 7010528450110397169700) (lf 15235342531) (lf 15235342531)) (lf 53332689952801) (lf 3359067)) (node (node (lf 123705863938193) (lf 6493992579054663139336) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314768067) (lf 8781650096957661364312) (lf 129207314768067) (lf 129207314768067)) (lf 1974501) (lf 136349911056391)))) (node (node (node (node (lf 548883) (lf 1035940071326973963) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 5682263784414951669772) (lf 15235113123) (lf 15235113123)) (lf 114362968211596) (lf 62129856929895)) (node (node (lf 7526974222789667537028) (lf 136355146563690) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 8781587009179482718228) (lf 11611185293) (lf 11611185293)) (lf 12544308434414017740820) (lf 8523800663)) (node (node (lf 1220629) (lf 136353804632150) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 7453250302382673575962) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558295504352788506) (lf 3375401)) (node (node (lf 8043618172539877081226) (lf 1117024664419172454) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295801989) (lf 8191147095726255112234) (lf 14295801989) (lf 14295801989)) (lf 15772459235) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 136355146457194) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 6125012663782550487052) (lf 127005875364007) (lf 127005875364007)) (lf 13893198023) (lf 140203907735759)) (node (node (lf 1302673) (lf 136351522848812) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 7969732112650693017622) (lf 16040468655) (lf 16040468655)) (lf 52232641372183) (lf 1720444884563640414)) (node (node (lf 7822230220957885309074) (lf 9371900854828492554298) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564735) (lf 6493992592248802672672) (lf 1564735) (lf 1564735)) (lf 105784551419033653416149022) (lf 3522881)) (node (node (lf 2214846487) (lf 5903588682303826657288) (lf 2214846487) (lf 2214846487)) (node (lf 14027382981) (lf 8191327243009885143088) (lf 14027382981) (lf 14027382981)) (lf 125909316706469) (lf 3187075))) (node (node (node (lf 13221798021) (lf 119858848268378) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880531165192) (lf 7010555458514021908492) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 15101206735) (lf 62129856716849)) (node (node (lf 5435957261) (lf 1144050656337707052) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 7969786155846221561878) (lf 97318457409680) (lf 97318457409680)) (lf 9076798002144061472918) (lf 3350935)) (node (node (lf 118209782210711) (lf 1117024662674341964) (lf 118209782210711) (lf 118209782210711)) (node (lf 401441) (lf 8191237162221244547104) (lf 401441) (lf 401441)) (lf 140202699612319) (lf 3457357)) (node (node (lf 12819095703) (lf 7305586267904576503816) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 8781587035567761784900) (lf 58829979623499) (lf 58829979623499)) (lf 127008828350631) (lf 94568201674796))) (node (node (node (lf 221195) (lf 128655075508330) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 6493974571253223391252) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 974899)) (node (node (lf 14027202705) (lf 136354744139876) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 8781650060673777647638) (lf 105015642841255) (lf 105015642841255)) (lf 136903762043033) (lf 3227927)) (node (node (lf 972861642219094152) (lf 1117015867520712794) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 7969786163542802956324) (lf 1613893) (lf 1613893)) (lf 1585320401457250336) (lf 3539291)) (node (node (lf 1008894837821505688) (lf 6272640657369000624136) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8634058124478159274122) (lf 1925227) (lf 125356406300772)))) (node (node (node (node (lf 1204357) (lf 1035945571099918422) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 6272559594774731063308) (lf 6778363941) (lf 6778363941)) (lf 6376005711) (lf 69826572574767)) (node (node (lf 139275) (lf 136351522717724) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 6125012669280108625942) (lf 3288719399) (lf 3288719399)) (lf 117112149942421) (lf 16712130775)) (node (node (lf 99516071190675) (lf 1080989267109216356) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824107) (lf 7305703371390492999706) (lf 12550824107) (lf 12550824107)) (lf 122060489244874) (lf 3309867)) (node (node (lf 15944730714125) (lf 1144050660901109872) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 8781541985277836836906) (lf 125907840311429) (lf 125907840311429)) (lf 15504007363) (lf 3285391))) (node (node (node (lf 4630618117) (lf 136349912072220) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 7969687071156861091852) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16040714439) (lf 131407411994799)) (node (node (lf 1433739) (lf 136351657066540) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 7231871356900223533078) (lf 12819226791) (lf 12819226791)) (lf 119311441649815) (lf 140204310388959)) (node (node (lf 47830836371475) (lf 9371972912422530613306) (lf 47830836371475) (lf 47830836371475)) (node (lf 11732696719070832476190) (lf 7969759139746015428640) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123710025195735) (lf 3260741)) (node (node (lf 4228112411) (lf 7969624018563054534664) (lf 4228112411) (lf 4228112411)) (node (lf 14027382921) (lf 8781532989073698357310) (lf 14027382921) (lf 14027382921)) (lf 56631493189671) (lf 3416479))) (node (node (node (lf 319495) (lf 128654941290602) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 7674737324360576057356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16174948557) (lf 202317723467824)) (node (node (lf 3288604689) (lf 16644489396) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011216) (lf 7674701301061115166742) (lf 131953275011216) (lf 131953275011216)) (lf 189121973370964) (lf 3260681)) (node (node (lf 7896026205551422750854) (lf 1117018066141347924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 7969903254934091546656) (lf 5033730115) (lf 5033730115)) (lf 8265145767599913156766) (lf 3244369)) (node (node (lf 1318945) (lf 8781325793804024987656) (lf 1318945) (lf 1318945)) (node (lf 113813212455107) (lf 8781587036667273412678) (lf 113813212455107) (lf 113813212455107)) (lf 135805189808295) (lf 102264783069242))) (node (node (node (lf 1269899) (lf 1053944577587494970) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 7969732111551181389844) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14295916739) (lf 13651122103079349665842)) (node (node (lf 1812111379) (lf 1080992565509881962) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 7305631313796454940698) (lf 135802505322663) (lf 135802505322663)) (lf 14564368537) (lf 3195163)) (node (node (lf 32437673631771) (lf 1117024663613866074) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953940565910645915652) (lf 8191327236412815376420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 123710025113761) (lf 3408225)) (node (node (lf 1335331) (lf 7969741112153366380552) (lf 1335331) (lf 1335331)) (lf 42336231399437) (lf 1630363545428901930) (lf 16644472843)))) (node (node (node (node (lf 1335431) (lf 1144031961552699403) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 7305577262904345001996) (lf 125906229436549) (lf 125906229436549)) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 385035) (lf 1117009266290098204) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 8191048005539336503318) (lf 4228243499) (lf 4228243499)) (lf 972894631594852500) (lf 17114783927)) (node (node (lf 99516339658901) (lf 1080990366620844134) (lf 99516339658901) (lf 99516339658901)) (node (lf 855786745484361882) (lf 8191210137324945391642) (lf 855786745484361882) (lf 855786745484361882)) (lf 999919527894007962) (lf 3457325)) (node (node (lf 1279039888305586188) (lf 855760902866583564) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736546106338197510) (lf 7674701315354766327856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8634112179769926238370) (lf 3408241))) (node (node (node (lf 9463472261) (lf 963864888458526764) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 8781370831999322030092) (lf 2617548809) (lf 2617548809)) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 1695879) (lf 1117009267363840044) (lf 1695879) (lf 1695879)) (node (lf 7583703087) (lf 8781397859094644441110) (lf 7583703087) (lf 7583703087)) (lf 135804653068487) (lf 140204243271870)) (node (node (lf 1252047977422446598) (lf 1144050657277231162) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 860289795624386718) (lf 7969786161343779700768) (lf 860289795624386718) (lf 860289795624386718)) (lf 140202833862871) (lf 3260743)) (node (node (lf 6375858207) (lf 5682272789415183171592) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 7969930293024530235454) (lf 14027366537) (lf 14027366537)) (lf 16040911075) (lf 3539325))) (node (node (node (lf 1368199) (lf 102266796441658) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 8781623033578455236620) (lf 129204361715875) (lf 129204361715875)) (lf 132505178579089) (lf 16174948529)) (node (node (lf 10805715085) (lf 1026937275353432148) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 7674728322658879438870) (lf 12148170899) (lf 12148170899)) (lf 14564384981) (lf 3162383)) (node (node (lf 88520954929289) (lf 1144050659022061652) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 8781650066171335786528) (lf 14161584323) (lf 14161584323)) (lf 9371950412022486253726) (lf 3473749)) (node (node (lf 6509830173) (lf 6125039683181291503624) (lf 6509830173) (lf 6509830173)) (node (lf 129206375243971) (lf 8191327257303536304202) (lf 129206375243971) (lf 129206375243971)) (lf 16712081639) (lf 126454038577163))) (node (node (node (lf 42334217805837) (lf 136353804386390) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 8781505944386189901844) (lf 97318390292645) (lf 97318390292645)) (lf 14430134419) (lf 1859795)) (node (node (lf 12013707411) (lf 139654621200510) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 6272631660065350516762) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 136904298930329) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 1117021365481586784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369543875) (lf 7674638259462424887334) (lf 15369543875) (lf 15369543875)) (lf 123709957996704) (lf 3391845)) (node (node (lf 11208532131) (lf 7453277314084833198088) (lf 11208532131) (lf 11208532131)) (lf 114912724082885) (lf 131407411765419) (lf 126456052113510))))))
set_option maxRecDepth 524288 in
private def p24554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a24248448f8d12123a246c68909190966038825887ab01cc1ea448b8d12122a2d1c6870b45169634385a48f171eb43c547818f5a1e023bdc7b70f691c763db871c8e031edc38046c98f561b223a2c7af19691cc63d787448e5f1cc439747278e621c9a390c7310e411c1639887048ef31dec3bc476d8ef61db23b0c77b0ec11d463bd87508e071dec38147938f4a1e4a3a7c7a50e9d1e0e3d287828f1b1f0c3c6472b8e561e6a3bac72b0ee91d9639587648eb31cac3ac47738ee61e623b8c7970ee11d8e3cb87628d8f1ec436347338f621cca354c7bf0d511eee3de86a88f6b1ed435447b38f661aa23dcc7bb0d511b2e3dc86a880271b2c00946c98d92004a363c6c70025325602f8c9480d7016c03544e18d2e1382614c079185130ae03c8c2a850701e414143e980f60fa204ac0750129024603a80908463017c11843eb80f60faa11cc05f047108d602f82348467017c119423780be08da135c07904d5098e03c826284cb01e4132426780f2099a5fcc07917f109a603c826882a301740a8415580ba05520abc05d02ad023e03a808e811b01d4046409380ea024a0a9c05d02a52fbe03b8bee831301dc0c4418780ee061a0c6c077031933d615d8c8c98bf070c02e815918bd33ce2cd802e8e3f1e9438f43ad80c20eb2678c47b0a3933be31386c293ff090412289fe8e9b1cac3a64c238086308a676c077039a3372675c05f0572171411b4ce982860432673c1ff044533961d484cc99c7039c15582d48e271c4c12c4bfb80f22fea372ccc903e508a602b822881531b940544ce189fa160a66fc0ef0852031a66ec0ef0db710ac06340838db6020a66dc4610b0533661578ca499af193c2224cd58aea133233bc071028112b6256867699a71ce43694cd180a601cc3678c74999f0d6465b474781de1b8a39ec7b10e8d1b8e03c82a9018d0fb603d83ec8dbf0b3406345358d5a14d2032c0a90dbe1b8c3d787ab0da61cf4032800507390fbe03d83ee980f301c2234ccd80be0aac0634ccb836e01bc6634cc98ac2111a663c0f90281331622c80c6998700c40414c758826014c63a4cc180a60e7a65fc0a90dbe1ebc3a98444997b014c00280648dd31ba40544cbb80a604ea65cc5e105a932de2f883d4980b159c6024cb58dbe02a2659c3b9099532c632f82d4995f014c0324cad80a600d40324cab8ace111a654c64d05a91ca63cb872898c7004c0548c630d8d1c5e3b98716994f01740e884b502a51cd63d587348e871cac3a14ca58cb60b5236dc6db01511b8637080a8980b02a42238c050dbd328e07082ce9943012c0ff8220993f02bc1674c9d8daa1b7212ac30b04a9326e23885230a15314e02f8c52993301c412a4c9783960c1a642c7c50e4b1edc392428b80ea03841458c84992b0aac1184c6d815e02ec6364c538556314a649c7c50ed31edc3b446e78dce02a23adc7b70eb53246347852b0d65323e15d8344834b037c0d2406b81ca057c0354c8d885a031a645c4390ab5320606e8c8098d7095c389c0a918c61c4a5fec57309991ea60fe85b904511c263d587088dab1eac36a414180aa02a463581408e471f0c39146778cee1aa45fe87a899131acc3e0c6a917fa1f02643cbf10ef93216023808c99071ec438946db8dbe1ebc36d4c8180ea00fc04646cf8e8602a436786e898ff1b8c0544c7d86aa31ee054839f0dc631e63d5873c8e1b1c343b9874098ef10c42af4c7586b20e7a639c359095e0e8a638c0f918ad31be0e2834498db01040354c5798ae02a2377c7ab0ddd31ae37787ab0dc5315e3728c1d0271069603a81a518ad1bae3d786ea8df71e5c37d4c6983960d12633c2b30689319602d806a8def1ec437b4c4f815e313a39cc7af0e71318e3d886e098c30ab41a2418b80ee062a62fc0fb02a11bc637887970e15316603c8c58982f01ec60b46cd8d9a1c3262ec2b70605316e3e2878f8f6e1e3a62cc2b304cd063e03b8103031d315e022808c98ab017c15b8c5383fe08c2628c05f056e07fc11947a38ca61b4636887a2989f02c41a24c4d803600b41104c4b8876101a624c077031d0d0e21a855e86830d0c0608340988f18b435f4c45870e126a270c4e10d4d310e104820b0d0931060a48302987f05ec0cd4c3d83a60d14062855c98731aa42b78c390f6930ee34c86a698731edc3bb4c3788e6138c61ac121093930ce22f86608ebb1eb43ae4c318d261afa3b3c7c30ecd30be07582ce985b00a4015859e98570acc1314c2985620992613c3e1080d1e7635786510f821f0c3ce428384020a0c1314c25898212ec0864c2380b6039c03544cf86c6133a610c07b085e0d8c1f741ed8166030c0f64c1f8e7e30763cb86f0983702e405f802e8b531a1c2d48c198d521e043d687b88407080c1028684982f10c41f74c1581ca070c0af81ea982710e40634c1182021212607c6790cfe132a0fac1c70aad07be0fa80af03dd303634986a698170b54604c0c103e1301e39c8c058f5e1d4a267c07b085e0fa2264c4cf0cf613222acc3af099115562ac80c30aa9300e0e385770856156a600c21f043600ba5ffc5090d521d9c5fec7c30f652fee15a826697f3081c131477f8f6e1dfa5fbc27717eb1aa438f87a50f752fce1e7850e889f113c23180c697e31f0c3e04bef821606225f6c47708f200ba5f5c52308e214225f4c2c504ed) (q (ReplayFast.packedGroup 6 0x1a12707c5890b450b5e29382d70ce219b42f98c5b0d5d0b5e29382d71c1536462c78cdf1b22180a706c3e10819382e29385089c13183c2c585f29c0f0dfc1c8802e9c0b13cc6c44e0380920252681c07b00f2340a3d0c7810f41380627c86a69bff17c45c14c478d36311a6fec5010d4d37ee1ac8c629bf310fc3df4df79b4e15b2275c4eb1b1537d627d86a689cf139c6c54beb879e2faa358c60d0d6137ce26e8d6c9be309cc1378a4e96d729041388b6a9bdf01ec03a845b081537b62c485a4946701ec03b85390a3528b603a807900ee05ec03f8a2d146609bc5184b0180f601dc6f64aff8b12094c1e785f8945b01d403c8077145a2bfc1388b009bdb11d428e4deb8b7e1a126f4c023016a05440ab84ef100d379e3dc86d10ca137963d187b89bc71ee43c185a29bc31e4c2fa4d479a8e17d23e0c7c10d61377e03d807708f6152428f4ddd80f601e46864a5594fa065c52a4ddb8e4e0c426ecc53f0af93276293850a8f2f00c46578c9d0f2d375e36887b89bab35842454a3d832e28f2277c69709de1a9a6e9c2b1040e08ca6e8c2ab1b89373e0a4847309360ec42664dcd8c321dec3e28dbc9b97094c3d98723061d0836106820f0d0937263bb856c9b8f01c414a86e69b8b07fc119409181220cac0474dc38aea15726e0c41f06b216e41d14dbf8b720e825e8c7df07dd2d3e2b18532969b2d342b18569169d2d365e88567169936f634686b09b7703ac6dcc1c5018d36de07581c7018d36d6154827f1b6708041314db1805636745f6812c9b5701746d54daf8b12169a6d6c3f507e62872669ccd30739324e649850a9b570184264472b81da037c51147198e561c626d4c5d50471369e3bc87ba9b4b01e415980c69b4718146104da181ea03e45074d9f809e00ba6cec5971b371a8c3424647816602c435d86469b33072408181569a83072c18e82b3067d0b5e3b687c90ed61e4c30885f30cd61aba168c2d701620b4269fc4fd0af91e76309879c905b161c2d2482988da135424647c788da1f1a411c52b101f32443f8c56d0fcb1de43e447c789aa3244246875d0f8d1f7e23d8518826703f40c3412f8266005c097419d90521d4438187f10fca01bc039806d033a075c3ef882d1046160c21d845507f6203a416c7031a811f7e41487030fe21f943ef8d3f10451f7e41684ff0fbd35063f88d409b2f0e1c25148298f761a1c41485e91059365623a8c449b2711d424d47f186521fc26c8c2b50505363e33d86a68f231e043c84d8d8f721b4432b471d8e3a1e7a048c0e30121362e34b86a69b1311d424e4d8787c234b26c2c52b19220d2c2b64d83870e12826c0c75b0efe168c338848a9aff13c424e4d7d88ea12822fbc7b30f1a17da6bdc6a509a135e616d8d649aef1a941804d75871a35ce239849e9ae30e342514d6f8f721e4c2fc4d6d88e612726b5c2db05d915ee0f2857a9ad313c424d4d67872616ca6b2c6a502920c026b1c48d1ac31d843dd4d5f8c2217da6aec58f0c05356e1f085169ab31c0c3dd4d578d4a052427684ca9aab1a940a484e30995354e16386569aa3164c2c8802e9a9f10ec2b54d4d88ea145a36fc2cb0dbd352e31880c69a9319ec0e586c09a8f1e4c3dc4d4589e215e21d7c3af0935350e12e86049a831f9469fc06f00da34f60ef819c9a7710cc3224d398d3a1b1269bc07501be031a683c01704412c7e024808e866f0c2c19b4adb87da0fbc1ae840e953f2a7c0da8ada953f2a7c54c81bd163d2a7e0dd81b7037e2a7a5f7c0ed1a0d2b6e0dc81b715b5079e21a81c109762fbc28981e70aad1eb602a84af0f5a307c09d4d358b2a180a01ac035073e334e6698cae807f00fc0474d338392040c0c34bef8a262fba698c4fd0b0134be0dd81389a5b11ec29b85169a5705440ab84b502e5068607e81c10342061a694c1870316042c28b4cf38b3a33ca2e8c5cb0ba21a12693c59f0d09349634f86bc9a471394690c53f0af10d9e1b383650d09347e194812c8e2701c414f830b0e25347601f806a9a3718bc35e4cb181de32c268cc4350759345e02e81cf018d345634e853f0d81020601883f9195e32740404d1383a20542688c6390d79343e00b8c649a1b189c3034d0b879205b2684c2a118fd341e2bb81f09a0b074c19f4c1383a6304a681c5950c11340626f8473188933fe2b4844299fb0d541ce4cfb8c52031a67cc0fb02ad33d60e7805d19e933de008839e998710e466142f185f20bc43424c138576304a66fc58f0c11330e35d8cc299a30fe40404ccf8406088a665c4af0275330e15d8648996f32dc19f4cc1894a16d41d64cbb86820cfc34e8cb785761af265ac69d0d7932ae39786a898e7011c06f828f034f069c0464c0b9832169a1b0c36106be1a123e1c69d0a7e1af20b2c0e502ca010463247bf8f761de42b5430582a61a9417f42fd85fa19f4182470d8e1a0e7a041c06d01051ef620d8cd084ab01c412a47b7882e32aa3dac073196d1ec60398cce8a6b109429a47af8546332a3d4c0590f511eb620e8c728f5703ac60547a580c2337a3cdc1af19751e6620a8cc08f2f01b466145a78d0e169a12bc07104ad05f6037817c82ff01bc0bf439f80b20e7a1e9c07307a50e7602c839c874701641d143a180b20e8209dc055027504f602a813c827f015409f413980aa04e21e8c07307a1020603680808923) (ReplayFast.packedGroup 6 0xf642034f1d8862157278dc45f08153c662c5860f0be93c5e2398ec29e2b02cc2ab4bc19e2a2f042b48b489e2b15942b18b44977f2d1c5df856717893af675e840c9e271a0c33d833906010b5e1e782d69cf711cc73d4c7180aa31c2788c4f709450fee21f807f07f52e1626a8b849e1f10fc6c64f0d8d36395a785c34b19113c26022808c833735640cd4f078d463c162cc868481c30114070808c9e0714b429389629e0319fc33d822d0bb13bfe35086849dfb01142074efb88ea013c02584a09db3186476c8c5b1b793be617086990d093bde23689609dbb186434686ae9bab11bc6ea475f86e63b743af848a9deb037c0464ef38f0220b2778c4611a613bbe29586ae9ddb19ec3604eeb8d460c0a774c0c103d537563448dd49b8f03d46e34ee78d4a05242654ee588b615fa771c45b0af13b860ef8850969b02145a64edf8d261af276ec7831c1d3b6e02380949c4b0da47124ed387d603140598ed29db3162c30c85f29daf16246f14ed58f022952769c2cf1da509ee5fa827a9da7109c2198660970b14ac5c288289da311842bc44919ac21242767c97b09aa2592766c52b1bed3b2e2c48ec998321692763c2bb0cc10ffe1ff8427093611dc23a83ee9d8b24ec454817b12e93b0e34e868493730f144dc4ec18a4637da75fc68f0a5a322275ec3ef084e103a75dc68711dd3ae60d0857c9d6f052473c4eb386d60fba6b7c3391add3a0e36f86609adf1a7c3624785847a16f2333c7610f0917e621982b51d65143e6b786650cce17e43b5850e9adf1ecc6b787671d053ad634d85d89d6709ac01683ee9d6311fc01741898392040c0c44eaf88aa15e20cfcd59033d3ab62c38de29d5735842474ea98d1a184c3574ea781de0b52752c1df11513a8e60886849d4311fc3424e9f878215e274ec0fb060532fe06d8cbe9d37115c2074cab99560d4274cc335061d3a5e19a8934901f14ac26a833503be203a74ac455081d3a4e1cb8e91843a16ca747c68911c13a363098dbc9d1707040f54e89871216ca743c1df1b4d3a1610382b104d538ce1da85d90bd92f3634986c08337077c0cd4b4d88b20e2c2074a758f263822538c4d314e2158c2b48b4d091229d2538ca71179a15945a54a8d89aa238a538c489151a15945384d2b83a234aa389c1b70e251b3e21086ce9be303547194b6b9be22daa6abc47b1aad2d3e20b8b4e9c53138c6e747ad837a1eb219bc29f066d1ef606a87bc85af184416b4dbf837238a2668c4231b7d033e0678cd09b770ab46dd4dc3838e370a040c0cf0101095614f82548f6f03643db47b5883e1ed23d8c41b0f6114d60df85348f530a843d44e61809e39821e8c41307a1156e0e6855a9c47070c71143af8d3a0eba6d4c2b91b510246071809097df071c5f74513839a144a727c5c11c9d391e1598e4697f30ac45fc41ed82c207b2741c6710a1d06060c0851a9d0310e415a80c69cff10fc2b54e7d85c20bfa73dc4df093539e627684c89cef085c4164e75855608da3bfc77f0e21019603280010016334a0d3c0df034d08d60ff82349ce71a0c1814e7181c6024a737c433056a17fc3224e2183fa3882736c5490fbd39ae025813094ab0dcc6d74a3d94aa2c7251bca37147a2be2734c6910d1e2642733c0e705a939964ac837312950d0e25d83428a27042c28940dd8ad2111a01fc0dd007d398e02080fb02b604b2730c27f0b62397e10082229cbb11d428c4e5b839a04ca72cc0cf0832020a72bc68506c239562cc802e87a30d5c1f983d09853081c6144d25868a349419f455b886214542ad4e538b360f7c3014e5181d607ac19582ce8c8701ec02e82fb05e6310c342836b005d190632080c50c85393e33c867f1886393615582329c97012404646cf80de016425381b90d9e33f26d3cda70ae139262b985050aad391e18a82829b8f06bc06b81409933326438b8dc69c8b12143424a378332064c51b4ccb837a332a721c6a5060d390633f84a09c7f14bc3ba86f49c7b0c940c44dcf8d4a373a71dc73f18f2307463f80070275372633f86790999331e2c685b298771cf438345a38b0e168a5c4c1af15e126ee1f086029373022c20749af836a331a4d6c9ad137626ac0ca89b8935b26b44d7819713b126b60cc819313592e1e28087d0970b1d6c6e44a0b88da122a504c6991c7100d61aa8034903b0b1c4004819847608fc5014817817e02ec030805d0aba38f42ad47cb80c2017423984cc8d2b1f2c030805d00b638ec26486951416275450484ab18761fea34ac7cb0d2a1a9a3cec68d0f391a563e58e3b0d261a5402e8061099202fc05e805f0bd619241228b87170a2af45c484ab102e207430988189c7b11ec2664e3b817e02ec3538d8b0d2615723eac2290de204ea3e5c5011c761f5405e80bb00be017417e869906060b841a2472f8e5e1f2a71dc5010d261f443ea8e3980be017416d83029c6f0c9c1114e35848a2812719c6d70e7e32f41ce4e318cfe1a0c1084e2f84d60c8c132402180360084013802d17da127a716c35d07d138ae34f86be8a27144c6244e298a0e05fa713c1b501f204ea712c36b0d09388e0ac81529c430a741144e1f8732012c2d94e1d886617ec1b583ea875f14fc26e857908e60ebc263476b8f261daa70dc0871c332b6c2054e1780be08cc01280c68c5b18b470ac69b0d79384e2398e118d4a))) (q (ReplayFast.packedGroup 6 0x41560da81ad1381414e23990518d4a0524266504f89e6128a43bc30b0be221da6aac4731aa941366f984dd009a126a5b5c59516d5412e32d8e6ea093116c20350478c4a34d2517c199032628ba7c4c67b1f114116320864508721b02821c57901da15f2536c6890ef529a65348a14832b2894535819514e529a6534819514d941060198cae841b0834131503f83960c74694503d886238b281dc5c5046540e61068c2a953306c454c5037820e055a81ac1cd030d05560e88154978301c40378a3094af10642118a56977f2f045df5033840e0ac41184fb982063ee2818c42f06c60eb2817c425083215aa816c4250c4540ae1f0851ca05314e428c5027857208da812c1cf02a9408e35083a90bb140860a481708adb148c2b64445882611126a2c4611a893f2e16d8fcb1f5d407e09384f7093d407633f85190a3a0dac791501b88620fa280cc6830cfa132a80bcbed0935405631486049bc31a1c6f050138382061a66bc0db19ad004e1ab803d0025404611083211855403e0ff8230a01b108467e500b882a12ac67e46db81d2016c0e986daa01301e415880c68803106c1ac839c81ef03dc0d6817c841f099c131820f0c05023e07184270802023c00d83e896832d0459d84af1545401e2c78604a00b189c3024d619ac220a2790c32f1e41350e36b8cae8ff716546a147ed83be15ba34bc6970d2a1fd234bc7ed0fea1a4c34c86970ff5326e0bd8c9aa00713dc6c450018e4a0c423fdc7fb0a5620227ffc13102dd3ff627b8ffc9417017c02e88258d0219e418147fd895e1e6a3adc75b14151fb641287ed14121ff27fec38d1b253fee2ea8f909c7738dc1124337836e0cda045c08b081917e62ff85f89c4703ec71144ff8d3213fa6d8c02d1b61315e02a8c569be3015471d4cd389120dda3cdcdf1183a1e6c007800319a526be03789ae89231a242484ff98d0e1dea5e6c6930d7a0aec5e64ff7875219127fac69b0c7e1afa7f9c4e91bb13fc643789251fdf1a4c27f4c8d81da32327f6c4f30939352e23086608c5f18bc6a54feb855e36da7f4c5390afd3f9e0ef856c9fcb18145fc85d89fc701d403d840c9fc301dc03d851c9fbf05341814fdd9efa3e5a7edc14306053b9e0a48ee70d0635da7ecc67b0cfa04327c3cf8717420d3c5a34fd78d0219e41804fd585fe051c1a245d38ba61a1242fc33510bd3f4e0e983449fa331bc0b44f8f85ca3122781cf031f1e25ba796c6a51e593f3e09081e509e615f40d4851309393f361108fcb83fe31027e4c2db1b393f1e3158fbd0cc13ed612982769eeb14dc3ef4ea1870a11dc2504b6b8c4a18125b4c66f0d652d9e3508ea094a309447ba4a4996d62e2c524827516cd293603d8fb49487290c5c68a5104e62dba521ca4304de09d45264a43948609c45b44fc5866a0c427e1cf7d1c213f0605580b7059d3efe15482669c2311ec70840cf818a033a7dec2a9055e18127ddc2a904c53ee60e48152993f030464f4fb7989e0ab416740cf81660b3a01bc037019d341e0148d069f6b0d740174fb386d20fa27d8c30305fe073c0a94f379f563e5c79b4f6d815e3db27bac60d0c0939a67348f749f5f05246208d771f5b0adc1194f1d9e3a14727cccf99119d3eae16d8e109ecb0f742034305860a0bf277bcf651dee254a6e3c073083e371a7d4c6a31efa1a127d3c78d0be93e961348f951ab93e8e19a892c9f430c0c7cfc1070d093e767be82fe9f37236c12988f89f332654129893e9f2f1a947504f958c1218ac1314f9385ba0b7c0174f7d85c63e4a25cc05f017a3df2259c4b909661a127c9c2e5005d3e4615c82328d6b1abc35a868d066a24e27c7c52b12c13e36352847f05ca1a124b9c6b51b7a25cc293897c9f17052417e4f898d060bfa7c3c34906962cfa7c2cf8506920d3c5a44f8597460d2c5a0406580b201927c1c33512093e0607f81010d091c4e0fe87129eff0cd47464f7d80ba02ec1a282fc9ef70b1c47e4adb89020faa1ebc40b15b60f5c60b4f7988de3caa689c7590889131e2668d13098d3dde0b283ca9eeb1a344b34f738b1217ca7b8c4fd19b53cae79587b29e933d2413e4f6f8d1e243a649c68f0a5a11c464986ae9edb02cc2af44ff89fe1a9a7b5c6991be93da627d8c0c9ecf0794670c45519c13d96237847112a13d8e3078eca97e7117422580c68ed71dac5f9450d8be61dac2864f618d421a1472ac5971ca93d7e783802e8ceb0e04250450b8cea142a7aec4df1ad931063528c409eb718447654f5988fa367276ac5210a153b2e343877b0f663b2c3cf878d0ca609bc7a64c99852a326252ac6871da9199e3338a549eaf02a43b8852e9eab1a3c238852d19261aca3f8c7f10d653d4e21f8da69ea30b1c329472f8e5e0d427a7c4f909393d362c485f49e971a346444f498e421e1a6f0c7b90b1237827a3c50118193d162188556998b10cc71283ee889311246624f438ed617ca7a0c02d09093b5676a86ca9e7f0d9c1d64f3d8d0e3b2a79dc0b30ab93ce630685211dbd3cde23e8c009e6b1a6c35f4f3388fa3b0a625c3cd18953cc61628de49e5f0b0c3294f2d88fa1a12795c7670a151e9e3bc87a69e530e242034f278ef61f143574f258ef61f1435a4f2388620faa790c5210d813c7e237850a9c8705247214d9b8b1a366a64ec46f1939317e1618d8c8ab3317c2ac43d98856) (q (ReplayFast.packedGroup 6 0x343c073813d142242ec0d7805b088a28841cf873f183a04fc09c84af1b42338c1678a27039a10c436f46db86b20e7a09ec0e50776287c09e8a290db6336450c50d1869a28423eac30b02fd00360dd8055001231fc0a08709001a08a2004c00700121f52867c293055628540fe90cd84521bc47134cbf8c9e32fa865c1af0362283417a8a1a9f3f04147cf4cc981ce092c4d546d981ce26ac0778a230162091450a86d9219608ca36cc0e71356091450a80b10db2287c86682328db303ac50880e7135606bc038805301de288c06480b3015e1e6c2579041094a289c36986d90daa1d143ac8dad0542286c5148cc30d761934664855ca19b032407389ab01d6284401681af01660eb425290410da61bac09f50cb8826105420b8a21143e289c25f9030a1930adc014810921921a147cb86a10471432601482b70b9a08ca863c3c91355301620b8c04a18b14742af50c38bde09aa85dc07b14420f1c51190b38776111450f50b180b6039c0634f9d8696286a6d6c071053e31fa6cfc3b5144536661228a1499ff0ed450f4747852e0a7450c8747142d329e21686bb0ae615723a4c15f0e92288c3aa8a1b076e287c2118d0f057628a23a4c14900ba10542098419143e2884514807b06c640c43a486a30baa019c7ce4ca5848628623aac34b14211d2603d84170832289c51480691825186e1b08d9e888b03641ac8059082601cc02d8445143242fc85987490eae31fc0d581b1036606bc0d68a1b144e283450781030c360374323ca2502c6329a30dc077082619343278a291826191c2f783d50a0a42c40c4444581b20d64209805b01ce0f0c6d690bb144e430c22281b1035e06b450d8a0d141e058c03b8a25182633fc514875718f210041cf84a50b72366417a8a14888b0f0c50e80e701b20d6402c841300e6186c1cf8c790eae31fc22282931951186e1e18dad01ce1c6406c835900b2104c0398cff0eaa1d4c39e874507a60a4c30d8ca51451430e85d8a27078636b450e80e701b2104c1e48c65144a005c67f875718f2100480584a5141a43060e88152a1770f0c6d680d90826159c221875718f242ec20050b398f2100425290b3036206bc0d68a1b141a283c6cc82f50dc942ce85f805900e6104c06c87450ea60f2406c8413144a42cc67f50bf85260a5414b829b142e28545148207207542f63558532a1670f0c6d650a594220d3c50c4d0f884242cc5134cd78692286a36dc6db0dcb090450a46db827a28a415c85c51b8a091c509413d9a1e18343728a0d217a28641208a15084603941e18a1d19fa1cfc63c8c1d0eae016c09e813f1b4206ac0dd81bd00ee286c51382b70db6031c5118431214a335a85ecd0f08460f0c50e8cfd0e7e1d0463c8c1d0d9a1d5c85e8a15054a16e4114800d027942f61e18a1d01ca389c09f8a0f035602640de8077199a289c218842b19c62884511864d08891b9685a8a2901ca057c0e186e5143201ac00a90bd018a394285ec05b199a1b8c50a870d142d1b9651484231a1e03940af83c3143a0d541ce8c790eae070c32780db0dc9343e25290bd141a070c68750bd89561c62687c0e502be343c0a950bb894e1c661e48a2484af0a8412b87190c3d42e62189068a16f051c18043b386b20d5c50f83b3143942d61e38a22a167106c20a8a21144601ec36d50b182060c9462450af849a26aa611c34f1421295e3a980d91846058c51280dd0c9a399a386c3c3143a0eec1e38a1f14ae16e41aa870d0f5137ae609857899ab335426845c38b8637aa856c0c70c5e346c2158660954f012c0964901866a240225fc4bb097e310a43acaa70ac62aaa42fc85f10e942ae7c18928a153131434250a79efa35da543d0a5150e0fdc51150a587f20fcc5104ffb886e3fec2ea802d0759428e7328984a14306bc84fc4ab027d037620a80dc947301c451c509d8a86346a84dc6ed190609523cbc0cb0f2d42660228130a12f0fcc22285f10eaa1cf41e95095809a04c2222c3f30889424e0a08df1001e0e727ffc1e30b013e9e0f1857c9e8704240c34c9382f6324a77fc4731dfd292e00a8ffe946f07947b84a31816a02ac0f84571887e15c2405c25300f601d403c807700fe292c51883cf02f6202a0caca37032939ee2788cda9bf70e4c7f14c63871a39ea537c4f11ae129261e78f430a1128e614f8c56936b3ed41298fa70e3526c65378a3b032e2bca0bcc41b1bf505de0bb817918c509d61c48fe284e3065c51c426f84ea09c44d8826f136909c6138827313cd27e603a8079149127be03d80790c1127964f785f113f126ce63c839e84eb26cc4f2827513f539061c98e411acd3c1634d8f04a12300ac24090358a3a40d428b508f80f201ec66f4e9187323a42846c5930432359a65ac5491969422e1b98e0ea11323841b988dca10f14540fa508581ea04f2779cef30d95420e2028b1ea1030354656507f83c615042be507d8aa2346a83dc46720ed41e6231907783d2160a286c3cf0a1941d62ca8604a0e71654838c6330c0941be0e98556a0db085c6f6506b867a054a834c3690a220fba833cf81005d419617f8303039e3e8470981529daf1a1c76b506388ea127472dc51d1cb6145a830c5e31111417e0228094a0bb0e4c24d4fdd9fba00ba7f5c4391fd506061f08180a0b71a742a986c0a0b310e42188d34a0af014c02a8059139d) (ReplayFast.packedGroup 6 0xa4c07980290d5618e4132826b04fe0c2418e8a13141e07e42838dbf0df21bfc3648775006614c44d58567040d1d1e1528a29029610b43a346b98d7217f43424759886617ec5e84755849a286239fca1d09a6035421d8a1f07960164253813d19fa284463c81b318fd1b8e2f88a168db30b8c7808f068d9f0a9425785b92199188620c8423083e288c50f8a2100f61e92007c34b01d62842002c1bb00aa035400286430da61b5439c86eb027e04e42528007001e18845148ffb143e10543cc8dad0b6a374c50b464381aa32ba002c1bb00aa03540008005000600cc09c8a130dea1bbc6e887430b6a1e6450f85d51452188620c82a718fd185e21185b9073d063e2b381b3143e10540c785b50b7228541e48dd1144a284c63a87590c261eda0c7c5670366075c2908a1f06aa105406a843b02960e7c39f8c790ee21d5c3db83c9144a16042538c750a5e185c35685050c421b3c50d8071102a283c50b84c9063a063a073ca1d143e0d5420a805900f603540a584310eaa28a43d78a110c86016c07390b1199a1b8c1568a15142e286c2dc81b1136636b2321c07b08621d545148a1f143a052c4d58a870b6a16e450a8dd1055633347278a1300a2374c73a8233142e00a436c86c70c862832543c41501aa00d23d7c14b027a03ac3d789aa8eab10c450f8a1d02960abc85889ab0eaa284407587af999a36623aac65b029610c415790b11356105406a87550b6a00d23aac41500b203547378cc3142e286c03881b1053e31fc36a8cac89b3034465741bf884613640df81bd0366286c5068a11055a1d542da87ae8eab0ab421187550f5f03ac06a814b1ca20b540b0864d144a129c2b18c0707411d562dc8a1505ea39d226cc423054201c43d787550b7213623aac0710542108c02c80d50dd21d0c3a286d30ea91ebe02c80d50dd21d0c3a286d30b6a1d5665e87988c43035402c813d0786284450e81b318f913668698a14838337c41ce41ab8d9a38820a5c621144606ac0a58a110eaa286c0e781cb03a628346d08a270ace070451284a909b204ea3aac14b0ea914ce65681c88297052c221ca1505a704f4104c2451355035606a80d905a5081e09e8a1083930ec450e41c183820ee450f41c18c42288c0a58a1500ae06ac06180c1082a070450681cf039207440e18a1b141e289c50882a300de159c06c8c7f01521d1463c87290ea63014221864d040e129c512853314521ebc2da86490d560f0450e8a871cde08223d7c39f06aa0f0450e45338c42288c3d789ab0296285402b81c1141a070c50880d9082a0724507806f0356073c50d82a318fe1b5463c85b9195e00141cf4207829628540e08a0d039e286c15181ab0392283c03786211446070c50880d903a2289c02b8c050c9a1054054877118fe31e42b380c30182081c29947af8c42288c20a81c1141a0724507806f0356052c50a80570386284406c81cf14360a8c054877118fe31e40e88a2701860304602864d079228942538b4f040f0e8466886ab0b6a192451441c18c42288c20a814b142a06ac0e08a1101b21ebc2578a2703a6073450d8a0f1b420a8c10347af8c42288c0e08a11082a03643cd89ab194e1c620e0c621144610540a58a15027a07040e381c51356283c5138a1b01aa12bc3d74ca78c42288c20a814b142a12ac6538a11027a07040e289ab141e286c06a87ae994f12ac3108a230ad2428426cc6f50eca1362310c621078e26aa310c14b1b31034e06b80d305a7284409e89aa83ef1724119414b835602bc06081f7141a073c0e881c31436289c508814b05a608dc118801918ca058c5128ca70aca28a421286ad0786172450e8c75143d0b4e0a581f721ae28320fbc14b027a28441e483c307760f1c5128a1d143e288c8508c1f2015052e06089ab02963714865414b9356014c0d580af018216d42e285c90b8e28a450f84231b8628340e781c903a2070c50d8a0f144e284415386ad00de034401a86e10dce287464187730c4219340a58231206607dc50b825504da0b0c1698a18829702ec05a822d04960bcc0a5861b1425370e2e28a290b92287c2118f9d143e12bc2da81ab1b853e7651381d3038e3e745084dc3827e0d1e37a8743068d329e0608ca7028e171411b4ca7815e03046328019207531d6253900d0a661ef63b8873e868f12bc1d04209866e285a09bc1371421081e0378c56826f0d3450c401f840e285c03881ff1426283486c82b7095e289c0e981f70b6a018c653801f0412288409b8a2301de092450c4209816608b41038209056e074c2cc86c71e0a0d1a363c60520d1007e5098a0d095628942578a2703ee009400f80c7085610c45118a21218e04de1ac8059006631d43de873b026e1b1a653c5c5040e285c0ff8a13094a00b4012801f21b6287c25784ab144e289421c8c130d76074c36c8dc3194e03c286cc207142e07fc50984a5005a009400f82a1145243646098a27095e287c2ea90db886e0eb286cc2a114520a5450c85c50db1435e09e90d594220bd47ce50d39ba2432e1258a129b470bd466b43d388260d5c1e94d0f86c601ec030860d0c9e28642e48e4f1ba639d48188fc31b451d6601e835501b2105402c87570eb231e48058cfd073e283425284a70b6a289c6e981d1142e01c40fd82a10d921ba407990cb02ad308e09e8c2299c70f0c50e8355056e)))) (q (q (ReplayFast.packedGroup 6 0x10d42178437144e288451481b90a0e1ba43a687b507660822082c431144103460508105135603442218a10820b035485a4011814228540818a0f002206b404fc2d31421004620880b30022286c0508a1500ae040c507806f013602a437386e90df61dcc3a6809f145204142178a1f0b72090450c81dd0bde32a430f41dd80520c5413541c988220e7a082c103141e01bc04d84110142285402b80a90df61ba43a6809f145231fc63c80f300522884082826b061236fc0e44105944228a4208806f0136015c374874d18fe31e42f781050a0e07265138435143e16e436d410588220f541ac83570392287a04fc41101e600a421b84390866287c5138a210a0e36fc1ac809e8023028450a80570206283c037809b01e600a40db801102fa07b437d8105082210dc21c84330dd2287c5138a210e9a141c6df8359061607741ea41058022041c08285c3004600740a580c703da1bec008817d0206283c0db80a1142a041c08280f3005600a411484c5052e28841e88e2f182e285c28287d4852f00ac00884c5052e287c0be8103141e01bc04d81b70142285402b8105020e008c00e814b018e08a4374874d03da1ca40148359068e38bc3258a170d560cda1a3c057029617bc1ea850509861a142fe834689871adc261855e898b00440be8103141e01bc04d81b70142285402b802b020a041c011801d0296031c11486e90e9a07b437d80f30052289c2988a210a0e36fc1858a171c5e17f42f7868507aa0d6450f84c521b514c650783d10a320fba1e8c0570bde17fc1a3c713142d08a61148a270842107450f8a2121b61d64854422982960a5c50f8415144608a420d8a20845308a422f84671e46387431386850986157214bc4c121b507b6008817d0206283c0db80a1142a015c0378107020a026c05481ed144e0a5c20a8413143e288426085d120610a5e0088103141e06dc037809b0142285402b817d0152008c00e814b0822031c0f68a2714461cac66e81368453191432485fb0d6e1a120f6c4170842367c50f417d803a008c0a580c901aa031c2168a228023040c50781b70142285404d80f3003a008c014814b1452004406480d5018e288c214842b084e287c5138a210b721ab42838229094e28940be87950e9640b43d881dd8bde38bc50b417d81aa288c2158a27084e2884283809d0df61dc40be8531032215840ee81ed142108a66e087bd0a6900465148103141e06dc0508a1500ae01bc04d8297053e1b9c0548c7f0d9a1dc463c8347094a0f4450f85b90746004411443d1894a040c50781b7003a008c0a584c1096e289c51286ad0a6a2d3c28285071446288422484ce868f040c507806f013606dc0508a1500ae0a7c374874d0dce1dcc3668347144e17342dc8a1f20620ed451083b11446141c1e88a1c8b9b1ab40508a15013600a481685ef1c5e388450b43478142285402b8103141e01bc04d81b7053e31fc63c86e70d9a00ac68c8a1f0b720a8e67b8228853f041408184250846107c5138a1f1442309481842979452028450a805702060074011814b0b6a0a7c350869b0d460a5c1518411084a10645138a23089e1572151c5ef0b6a28a450781b700de026c37380a90ee61bec31186ad144e41640db80f30296157c282833502fd0a5e0818a0f01422854082809b005238bc14b8a16853f28a40818a0f036e0cbc0508a1500ae01bc0838105013603cc015801700521a142ca858d1c5e285c18f81fd06160a7c12a825904da17c451082a301521bec0bf82230a0a284c60b8217144e1b143568936854700ac00e80230296104420c83eb0892288a14fc06f013603cc38a8c830df61b840bf8423083e141450f8c2114410a5e0db832f00ae01bc128830b1c420c7c481870b0e121ca463f861d066d02860a580a102860bd450d8349069628647288a108147173c2eb8684814300a4118409f87aa0c24861409b8526026c5148029013e02842e282388143026c5148297143e028404f80a701e6052c17280a30b6a17343198635040e3e5c0838483141a157c51383471995028e04f8293005208ca04dc09f052600a411882a1142e0a6c50c82a714360a5c50f809f014e028c04d829301e600a417a8a0d046616d414f89ab078e338c511429f806a04e450e8c1d1cc21b5c8208a12852f028404f829f14420a8c51482a7052e286a151c02b005236a42ea85fb05ca174a14bc293013e00a414b80230526052c14d8a190f4a288c14f8a2101420a8450b8601013e029c051809b01e6005c17282f505ee1a1450684830272133c37a8d0f07e2344a14fc0a1013e0f3415182e5053e286c17a86b914520a6c50c8e4f0c051ae601585d521b611fc864810c853f0b94050809f00560a9c14f8a29142e17542fe85d39f2e436a151c09f052600a414bc5c90471028604f829714520a8450b8e85054e028214bc09f052600a481d42078b9a174a0fcc32318520c7a04fca1505460a7450d8a17062a285414b8a190296008c149809f216226ac1518a1b003a36ec508874714460a7450b82a51452029c04d802b005209ac2fe833f18ce0b947cb86bb0d7218cc513810721b628343fe8a1e813f28541518a1b0526052c04f8345053a285c15180a1862a286a04fc2a5145210cc5108437143e0d6421c8a27003a1d1c511829d142e0a5c50c82a31436029c05180a1013e) (q (ReplayFast.packedGroup 6 0x44506809b01e60074011814b013e28646768a2301a628440d7879b135642c42188a2100e60502069c00d0012289c00e809f143202740be8a150136000450f85b9004604f46db80eb135610c406782d519a208fc510864d0e82284c3b9827f0dc6187a04fc17d0dc9003604e817d142a000450f8011141a026c069809f145216e40068a1b055a0342069c09d02fa28540008a1f00222834079809901a6286415782a9027628a450b86f30b7206aa04fc09d0022283404d80f305760ad450d8a17037619da04ec17d142a00245138001143e0044506814b094a12ac512809d01aa034c0818a23143203142b982af0552155c5148a170b72388461d81dc813b0044506817d142a02740d7809e813b004450684a5013603cc04e81c91452028462b41c9813a05f450a8001143e00445068055013616e40e48c7f18f21c2415141c98002287c0be8a150b7218340048a2700ae283c015801d0046052c0388073033a285c51084310a2a0fbc0638f6d0c023ad204ec17d142a00245138057141e000450f802b0296031404e807100e6285c51082b50a2a0fbc514855f0c0216e475a819c813b004404e8a0c82fb07241558a19056e286c0be90d083bb015c5078001143e141428a87b1144105f60e482b1142e01c404d82ab1432034c0088a0d00aa0adc50d81bb0dd21d3415c8a29018a00245138057141e000450f81dd094a12ac512857502fa07d451085050f6107760e482ab1432034c0088a0d056e286c0dd82b1142e01c404d80f30281072602b8a0f021600ac00b801d004600a411882330b823ea20bfc5c10d0905f6218908682070074011814b01920354063842b144500260048a1502060adc0088a0d037a000450f84af00ae283c0858109013603cc0148ccb0dea1d0c0be814100e201cc0058a1714420e8c18e85b51d0a08e430082f70d0905f6014817c8207002450a80290206034c50c82ab02fb079c2da82328207286c0008a1f01e600445068ccb0dea1d0c3778009142a06f42578057141e042402a809b005205046d6800b142e0e8c15885b5014208e451483011aee1a7c356881e8013090450c8001143e040c51485b902fa004450681bd095e026c07981e7001205020bec001143e004450680f30552285c1148cca8207090450c8011141a06f40008a1f095e026c07982af02fa0504050c057141e00ac014807100e6285c51084330bfe09ac0c283ee80af015c0818a2903ba2854011814b055e05f40e481031452004450681b500de000450f80550136104421984390dd22884513874306b212bc1ce40579432015c06981dd142a02840008a1f003a008c0a58411082a031c51180e9048626aa02bc0d3020628a40ee8a15002205d47ec8a0d036a000450f80f30056052c06282bb056a286c50b830b00ae02840bf8421083610542828a271442288c1f7863b0abe322c23f8bfc8207096450c80d30205096612c80c50002287c0ee8a150b72004450681b501e6052c15482ad142e286c0fe90cf06161b3c25284ab0f52040c5138a250e0e035437b8a231c9205fa12cc001143e077450a85b903ce040a0eec02903ba09640698e4d143109660508001143e0074011814b0846108420a8a29144e288c15c8c8d19ba42920eec1750002287c008801d004600a40a581dd056e096411882e5021a120c23f80a10822108c21080c71452289c35d8f6c84b316d40f3c001143e004450680f3003a008c0a580c901aa031c511842b084e289c3d68a2083bb00440ba8fd9005207740698a19192a0b9418041dd8b8a28a4081c001143e108c050c011141a01bc0da809d81e6026c62b40018022283404d80f30002104421a842f0852289c5108a23037a01cc06a814109520ee451240018142307436b83bb1356027450a8001143202960698532800300a40a58001055618840ee409d877626ac0508c1d0dae090c2998a19013a0002050c011141a040c50d8259014a06bc0008a11143204f44d580a1056e079a12cc011141a03cc09c4103802228340798d2e800300445068055013603cc015800105560ab41548a151436285c0dd807102060a5c63f42298de23882000c011141a026c079801d0046052c06390b1019203ac4d58a11035e04e462b8c1d0002350a0f3c023003a052c0638011141a00a40de81af036a289c5088a0f03ce0424051823283bb28a42ea823282071bbc384813b1982388202bc6fd0e2e07f416082548023004402b8a29055e286415c86e480af00441148a1905520aac50b8a1504b21c1c02b85b51c41015e12c8707002208a450c82ab142a0aa450b80570f52287a02bc011045228641558a1500ae07740818a0f00de026c12c829f0dc20a5e06a8d9e84b3040c5078011045228641568a1b0552285c18582ab142a07f40ee80c5013603cc0158c830dee09640bf85ef0be214141f78a20845300441208a15056e335a0f6c3bb143d077600880c50206283c00e8023035a06dc5088a1b027a36ec15b89ab143202861218a148023008c0a58011014228541208a19039342c410440d184822862008c0a1142a015c0818a0f00de026c0798999082203440088a1703ba287c0f68a29087210cc5138a2103720d640548c7f0df631e46df81c908020c342db85bb095907b650b870d041107760508a1501a2004450b841100ae040c507806f0136) (ReplayFast.packedGroup 6 0x109e34f82ff20d60c0a210c6090c060ad4324440180e231aa1eac5790ab215f20f9c0eb03e50f4626680fb098d0ece1808303056e03521d1c3cf0ed617ca1d0c2db1e6d0e7e0a48c4d02fa3df47e6439d8a9211ec6ad436389aa208a1abc5850cd61ac4302434780ca19fc815409d89aa027219bc33519210c566798608861b118c2c140578b1e019400e8e0d0402011c142805686131a6c2a182f78c7a1af2177c7250ed2142c18842d39482091c52742b1803200a409642a9856e3412153c0b11dd1024e06f8092854718447a6429f996e1b0214dc1cf056e0cfa0bcc42707d101ce0398178852f094c78c427f8b660dbc755427b8b4217b2135c2db1f923d7a132cd59187d09762418481180109667c9868484af13b467242398c4e1a7435f42299e06260a104c02d04c609a415a8e5283ef0f8468641ed83da07dc4f0823f166507de124823b13bd07b659789dd04862cb20f3c029002e088a0eecf490b49072621f8650837f189c35f41b38c5633ea0d5c2db02460bb20cfc77f1bd9063e16d8d6509d20c8483f834482fb012c021816e82af0b6c62041518642313a0a5c8cd118a10fc45e413d911221f426a887e826f07347a2410585c23e3a081c67b0d060c02073c0c10465034e4cd819e81a3427483d80c6800f017c00340a789c635b2052c07f04f5027623683730915026e12e860880cb0f843044057811a02c40718c2704c900d6203840d01c60232019c6891ef1007e340867905fd0046307858b1369003e3098de480130aec6dc400581ae034a001c6410c9210cc3044001814a26ac6cc8003014a26ac0008a1b05320a9c50c809b1451000600180a7014a26ac00280012195000e07380a51356000c004800f0e55002600180a50022039c078800919fd004600180e7014a26ac0778a23001f36640048a1f014a26ac20b8419144e28a42ea809c8013029420a84230842288c5148009144d000607380b103fe08cc35180ad015602944d5800105de186c1268a1d00222862001c0e7015a02ac05289ab0002000c0818a15000a0bbc17b824d0496286450981ff000e004450e4005801e283407380c9016202944d58231046e31545098249143203bc07585c91446284450f801f0f35000e0078a0d01ce032405289ab00a6286c0dd8cd71432001450a823f0006284a002ccd71432001450d80a51356314c509803301ce003c50680ef144606ec06480532066285c6d686d50c85001650d8035142a00140738a230e5603bc09b4005814a26ac0028754800f07fc30d4005814a26ac00780051419000e003874518ae1b4c0018cae800f039c0078a0d019202944d58071000e285c09c8e61183a287436b8cac806b003c11382fc801f041400780e701a203ac86a400f801e055c50a400f829600040a880e701a203ac00780a5027a00d439c80e701a203ac50880ef1446003c25280c9014a26ac000841519a210041d08a29144216d48258a17053a01940d9805682af039c0688c531992284a09ec173096e287a01ac00f01ce02944d580d10206285486986a10da6032405680ab000200d46568a13143a314c0ff82f30c35034650c86e51432052c00080d11b460542068c00f0292286407380b1014a26ac124900f1425003e000814b02ae003c50c80d11b462852068c0d1001f00040a58157014a26ac0078a1b05ea3662007c00f01cd04ee0b0815281cf039c05290ae81cf02944d58a1901ce040c50a85c921a5039e073814b020628541558cb91c2d04263848e20820b2854081c0a50411039e50f80cf04da039c20880c5014a26ac66c8cb105aa28a4511864d05020a2450b8a1303f606fc12b8a270be20412073c0a5135636642da80a521a626aa06acc430465034e14d8c7e814b07b40698a19217e029450683c7144604f450880d50e32028620a81af09560284005909281a704f450890bb01a6039c51440d3878e288c09e8a1102960eec0698a1f088a2882073c3c3143a0f1c511813d14220eec50f818f088a289c0738a20814b42d40528c2314320f0c0848103144e13040734109827a28448598a208207308c50c813d142242ec0a580d314520eec6118a190786287409e818f1421034e21982af2161029609e8a110002052c0ab81530e92058c51283bb078e287c51180a5184628641e190d7143a28541aa80d3144e16042538815073a08f439c873f14260a4c52b40d3878e288c09e83bb143e28442228a21184628641e180e6814b04f450880010ace15a43238a26814306bc04fc4ab038102768698435143202741d684a5098212fc50680a50da61bac11982b7027e06ec50d409d81aa00b41a9835b06c6287451084131ba63e4450b8a290c9e425a04dc24b142617146e840579a56289a01ac03309b2284412480eb143100762c785b280230aac0088a1f046616d40a585c51452188401a80d51962288a008c2ab03ed00361568c2e801326ac0068011029600241578cdc802301ec510841b19fd003602f8d98801342bc50c40018056000450f8057141e042408580090822108c210841b082a28a45138a21144614541f783e90bf61a1435b84550ab5002604f8a2902fa28540048a27003a008c0068a11027a3fac65289aa801b003404f8a29014200245138103013a0044506809b01e606bc0a0409f8012289c0068103013a015c5078001143e))) (q (ReplayFast.packedGroup 6 0x2a41958327064609b409780130a8214f40c580f700ba130401c8a6b150601bc02c80010b060654539808f050e0a3c1468621035a2a2453c8a7714f62a0420d8359052a07ec01e80d702ee3262000c05906460cac0c58a6b00ba09b4153857703d6305469b83451516032407589bd147a000420a8a7b006206dc14c823b01060fd4544403986460cac0c58327025e1aac424884f02f62c8401c82a71a6e14141a28a3c80730c8c193832b1092213c0bd87d3031604bc2c18195011e0a1c147828d01c6031c1498af9164e2c645888b0501ae00e40fd8059109a0764088807281ef0c8c054832b002615040c58327025e0c3c35581db09ca129407b8c4f068a319c15681eb05260aec2c18195011e181c0a08849032e05ec0c98881166e2d742f88b56828329cc5358a6714f62a4c544806f035a03e406b841f028103de19180a90656004c2a0818b0a7a0c9c097830f0d56076c27280f70b0607ac06f8a3d0a0b0cd442443f587e20fe47168a8084770fd428240f7864602a4195818b064e04bc2528c03032a01d40478287051e0a3407187d1018e0a4c07b82b90c0e08ec5358a7d15262a2443b8a788477065c0c98b4716ae2cdc43b8b5c832f2be454e8b271632371c59540f781ee065c5828b1904762c220cbc19316622cfc11d8b3481ef29cc53e834d14f5004e193832b025e0c3c0ed84e50152129419180f70af215f415082a70186070c0e2858100de065c56c8a3d00aa03e4713808f050e0a3c3108c1d177a2e4c5b98bb503f6004a0cbc32309ca0c3c07b8579065615f415382a10186070c0e283270152076c2c08c0f2032132409786ab10be1a94183854b0bae2f9c548819714ba023c1438bdf0c062e6c2f888568baf02a4252832b0d5a2a4c576819701ea421452f86ed011e0a1c37b8be1173a0c2c6df4581a03213243558b29163a1ab442f8b2b0d4a0c1c2a5c5d508c219222a3c473093514162098082861f0c9c187853f10b90c3e272832b064e15f415081c520b621720edc4e50656076a150d04303d615f20edcd8b106d046669080ed1bb103de19590431d1615f2054c0a909ca0c8c054832b0dcd02a605486a509d60782054c4eb06460cac378832711fe11ec37285190a4233c4275832306561bc419380a901ee134c36b81db0232078619388d683b7134c6c4847b0bae03ec26688db066a318c1d48ebb1e9623d208cc6eb0982362423d849b009a0d747f08f7d1f86046472a83b281ef02a423d85190a4233c4275832306560c9c46d833503b6078424d835d01ee1dec64486970eee1a341508fe71226182c4be42a19132182c45341e188f61464290833503b6138c07b41db8cc61acc4738581112d03de473877b0eee3f9c41b40a988f614641918327065611ec7f084eb0de2148428280a909a61b5c4738e8f0ef61f143bb854b0a8e03dc384890510f210ec0a4825712721ad4309860d1d0624f207bce8f066a3c94644868d01ee229c44c88370292095a07bc60d1d1e077c61c8cab08760af4327866111f902a674787b30e46236c38683351e4a3224336866f061e0a84473806f0ef61ddc6fb8fe7205e076c0f087e7113e02a46b186fb01ed1b96195832309d61bc419388ff06461b94290817509d60c9c46d83350e1a198c33486b3190a3f12386c3350f663224391866f1f891c2e5b48fc48e1324cc3f6889a8dcb0cac1918d3308f61b92378c5491cda1a74360836b0de11c1e0ef8df68dff010c0b446fd92fa25fc76e89828dc716cc00e901c8b971a041d9436b8d4a11ec2a48cb51cda1b04371833b067a145c2198d3306d617ec0c38d7b0052172c2cf85e70c891be61c480568de711ec2a48e6d0d3a34cc26540a381460c0a378c1cb053d1bae6c4847b0d4a1ae426680fb0bad1a5e23d8fe109c6029c36784c30d2e1f2a373cf750a6e15e469983b5876a1322372ccb309a11b8e23d85491cda1a743608ec303963d0a370c4b51a661f7a36dc90112351b5e34b88168d9f3dd429b8eb88d9b189c65a46c99e0625e2261c119024a00ba076c0ed0985095e35082568143036405040dd81b203721f9c68f1ddd0f761ee909087a70fcc1e9455b89ee156a14dc2f5053504ee0e1813a8d73138c82946b1855a31ba253c4a7201903de0c980f68cef017c804464789be35d2321c6ab1cd118d634e907c80db01b45e0462388e64132310c0e32105187e0138db08c3b0b947d0460b85c63c1a300c0df163d04de28a81368be70aac6db45d7825604bc0268d928ba708cc1498c568ba319ec73945cd88aa3ca211bc2b7046d16ee09380a68b6f04842dac4f71ae1003e00788f8896f0cbc3068d38801f215c2f585e911ee23ac28086870bc623cc163800f096d16063f28fe68af70b1c343800e8ae7153468d455b824a0e3c24f4559845a08422a7c6891ac514d681b8cf9093914ce2798dce8a630df424d41f989e630d20c4c18903f1142e0bd8f2a89b313f42bd843b1b19131e1a487a2898b13f475743d589e60f52261c42d00110f566aa8df308e60f5424d44bf89d2132225bcc0d11f512b623a8efb199d12a6175812e82d7160c1df816a8917122c4c786191325122e3088613131911164c889970c1e2652221c54f0a36145c0e5867b0d8910d6063854d0c72146c28b8d290cf619fc6b786c51a82182a217c07f17ea09f2215c6331a69) (q (ReplayFast.packedGroup 6 0x2a5211dce3d063d07ee5fc8c5905fd077603c8e8083b717b41dc8c0c83b3072c18d8f42838b016c0209066837311ec2654197883232fa0c9c48b08890506160821703b904be2058e4b080d0466238817b0745044e32d900681cb1a7c29c86c081ab0f8469a40a9a0ba19fc6b340a785ca33a2041c4f71b2d00ce27b8d94800313ac00080a9064e0cac191889711ce239446d81df02f6020c06a80a7064e23d4054800106560c8c46d889711ce077c472817b010600cc47e8113001e162c3fc87f50eee1f142b78edd087623fc34e863501ca0cbc35f905b0c1a18bc2868e1b11b903961938323065602a40008083006623f405388f511b6225c47381df11ca05ec089800f0f8a3b7447f86350d3a1ddc2b7843b0e5a162c3fc87f504da0d4415e86610c1a18c428688dd01ca386404390ad067a235a072c11920b607c469b80e5031628d43cb89da82272394473811305de1cb43bb87c506a215bc15e843b0cc21834313897311fd044e1978335047223fa019c8db112e23940bd88e703be044c3bb856f087e237468080328227236c44b88e502f6239c0ef80d58e021da40a08f1f021e3d744704083864e0c8c46d832b112e02a4472800111ce077c13685210a4a14a429388ff0d3a1b0435e832f0c1a0354396879f06a204bc47e82c9057e19440bd81df0fe610fc46e8d011d1e23843dd826502261c0c0418d3c825f0c9c000852101522394473852711fe1a74360832f0656225c0ef80a711ea035439683510f121af4306832311b605ec313800f0b16216c46b8d5504823a3c2de86a90cde376a06ac3270646236c195889702f61c9418886690ef5029e00080a9064e0c8c35080d50bc6239c47288db03be05ec05385210a4e23fc360862d065e04bc65583510cd24004396412f864e3dea053c3270bc60c8c46d80d50152216c472817b014e00ce01988e0814f1fe43fa80a711ad046657a8b49039a062a07fc46f02f600cc6b1856504c90356193832b01a9029e239860b014d035644b84ef1069023e276814902da023c014847f01fe095c7d740a788e6029c27186b909860d6c24d4001864e000427388d680c31a7429f86c11bb200f60e2829e80631dbc3b687270f921c2a000c03108c200042698031007a0c9c19185791a42150403985df10b605247c585c901a900f6273803d02920182088c07305f900f600084d3064600f426485410a7e035635284cd020603241a24073868a0ab4763403d822201cc01e800109a600c4768853f0a820c8c06a8661191e00f47c540d58002134c2c183230a7e1ac47c5407388c200c2030c32710b500f600084d300623b44193803d05960ae43308577076e362c810885a807b000426980311da214fc2a08323068a1a9408180d480630444714832302220004269805300e614fc030832b064e00f4047802305ca00c201ec32302220004269805300e614fc030853d03d200f2039c3230152044402981490002134c2bc90431b56132480c8c0f085201cc08c812f006105064728c3f112d04be05b83451ac9046635286c10f860cec6d286091fed044619384e710b503de015801b026103a6340867f029a0432064c6a501d1023e0a4816d2042010409840319aca310415b834502321f0a009c6371a690006191800109d2014c0098d210062023c030c1490d4a017c03080bd099a0d143418e42811f000402984e9002615e42c18d210a7a07a401883230a6600f601e81490d4a05bc04780c901d31334065c103056e1742064c3a50292019c01c408f82921a941a281030776335201cc0b71efa00e201ec32309720cac193803d0d620d1463382b718820b9484c8e6b052100f60a4832b064e3f5c7c58f8d0cee04c484c8e6b002a17cc1484031800213a4193803c80270c8c054832b0002014c0c58327002600c404784e91b16032c5f780c91976345458e8f8311fd032e2748ff315f231841a58b1c819305245f78dab0992303c77384291f1a36ec1db8a4a811f00c419180a906560004029818b09d215842528b19011e052454e8349069e2c7457c8bef1652132480c81bd188201cc09f82b7164e1bd41a2841d0eea42f2047c00109d2014c018832301520cac0c58b1906920d3c58e8af917de32ea029c4e920fd00f66c588d68063000427480310282023c00084e9007a410c2b080a9094a09b4264807301ee0a04146828903260a4c06483b700a503260748bbc80a705d454f812f022207ec0648e2715d628ac4e980cb00a5032637686f519061dd412a80c91789064e23082d48283023c00084e9007a15f48218561015212941918141099201cc07b86b1055a1f0c32e8ea681ef2ebc5d480f7159d023e00084e9007a410c191808f076a05060a48de919ea1f0c1a0412f97362b0c07bc1b901ed04465bb8aaf01ef141c20e8e3f1c4d03a65cc8b7515c607ec84d8e26811f0004274803d0afa158405484a506922f140dc808f15b2132471380730dea2ef43ba80c98a0e1074297408f82be09345034073898a133a029c06f0a0e10747ab89af00a6274a01ec5770a7a1504009800109d20cac1938d8b006205b40b8805b008203a40988023005603fc06381e100731a9462e90a680630c9c6c5814911ad004e00083270026052427088d6802713a42a383d50aee0efc0b8400180020c9c270885a80030c3c35581db09ca) (ReplayFast.packedGroup 6 0x1454082403f82ca00fc06d80d9167e2cec59c83d5201500fe0b281350192031406080b7008600fc08f832b044100fe20c80cd026a0154021805b007e03dc03682550e8a315c327875301e6111c2b080dd0aba155c34f8d9305e639aa06ecafb1652037459140f781fa0414099802f1b260c8407b40cd80de31c2050c51108623eca035c06307e20eec1e3841b079200ec0b280210786010c0ff806b0b8e17742e085c5044a047c174803f01422f945f18bd716b62f3c52d8685095606bc1aa80cd07ee07045ee84110a223eca050c0f9044e02845e983f914bd089e5e583f914b103e65a883f9147d01ae1dd83c70076106c1e48165004204d41e1804303fe393411a8dd304663eb47c880b70182031406580c901f2067a031c3c7007605940ff804300d6018c17d83111f5a3e440cfcbc306962d6a031c03b0836008409a804303fe084c113806300b633ac819823118aa08d405b80c1018a178c2e385dd0b82122c112907505d20c8425283f517921b140cf86da85f701ac24f83bb078e00ec20d83c902ca008409a83c3008607fc1888dd304663eb47c880b70182031406580c901f30bec07c8bc7069a2d7207cc0db01ea03e407e81050a2a2d7c0508bda820b041411d8c4881f3036c09a81b7076a03e420a841281f3015462b8c7f01f21bbc59290a115f90ed6038806f162903d609a8fd700b60db41df81c5005e1a7c07980fd036e0ed462b855d01e90bee17d8bb0893f374415585e11ccd111606c8b3a80d700ec0ff8043027218341e381ff1c9a198403540f580e201bc589406b808607fc0108135046a3eb4035803b1fae0f241dd82330192031406080b70c1a0f1c1e180f50d3e1b1417981c507ea3d9446e406b8d3201aa07acdd30c1a03d42f6400580aa108c2558cfd000a2d2a1f6cb3d06962e7a12acb1704aa2bca1bcc743094d0d4e05a832106890c460ff81398bba0bac112403b879207fc1ad82351f5a3e44715803a81eb401c0c9403b807607fc1ad8f911ba6010c71d90070bd2179c0c9403b87da07fc1ad8f911ba6010c1198e3b200e168414980c51f5a393401083c3078e0eec2228bd7174e2a145dd8b971796036c07a8489007606ec1888139077e1bb4399850706f20d4c1f883ea888b12ac24f8445176e2e945ca8bcf0376036c03884152125127e842813f037629fa222c3550dda1bd439987430a0e402c54743d38be20f4a214c6a5099a3724341831a87db07fc1ad8f911ba6010c71d90071c9a00841e383bb0bd2179c0c98f911f5a374c5f18bb1178e2a4c5ce8bd9082a036c0dd80f500e2174a1eacc1f213d0ede16082c711990dde343868912ad042e252810a86b313c4251431f97da128202cc35500b10c6e7968fdc85f70edc5a1410b821631220cfc349124a067c127405980b2108c63d41978d460bca010c0210bce0f52010c1ff06b608cc062831b0ac2030411a82fb0d3e1a942ae86990cf219f433d8021052602dc7c88fad1ba6393420d83c907760f1c1e181971b26127a0cbc5ed200e15842ae835900560db411d8c4907da2a7c1f8905d085211142628377063e01c40cb81650981065e2b18aed032e2b821acc56100b60d6424fc44506ee0d242144377959a158c56743598986127a086c18b02190bee010831b03fe0d6c1198f911f5a08d41e483bb05f6158406280c101921afc2ae431f95822b1418f8ac285f707fc021841b06b608d47d6802105e6088418d856104660304726806907920f1c17d832b03e10bee26284cf177e0d3455542f385b60c02035c5e906020b6c1124021863607fc1ad8233018a030405b8f911f5a374c11a8e4d08360f241e383c30086016c035815b05f60bcc0a181491c76354401785e9094a00841fa823b0d8a2efc7c38a711f46257a18dc1ff06b608cc06280c1016e3e447d68dd3046a393420d83c9078e0f0c0218213044e018c02d84e11c7617a480385ad0bce0c6c03582fb05e6050c0a484a5005e00841fa8d310d8a3e1c14482c7049e1c3c5f882290df90c6e1ad804303fe138471d8f910b423eb472683c907760f1c1e1835906362b2c5678a61159200ec1aa848906ee1cdc3b184da8637036c28287350eae0c6c1a48adc8a0b0d242824507891200ec1bb450594c62b5456c8ad300760d5466944e183fe0d6c7d68e4d083605940ad84e106960d3c56344e195460d24552435b80860d6a262c521098a159443a44c5898a2b92267cacd154615a456744c58ace2aa2260cae915ca2a6c56f8ac114ca1ab4244830b125d1296342841f8906107a245c25708fa3ac2222caeb15ce2b4418f8aee88532b5c5638ad9063e2b7220fc481005d10761b48fc8821700ac08582588837010c63280b11b8a0d6e0ff85dd06b5065e02c819688270d3c5aa43f58d7e157a1eac04307450efe20a841908262f521dbc0a1174d0ed68628d30874707fc1adcce7064e08921accacd06922b5a18fc64f05110c6e20c864f088d0c460dd8a38861f056c07d8c6d02a5071e2c181c70af10bbe2c7801308410b2e24b8c108593162c3078a48857f336c2308f7681db1b042be80ed0af10af673590950b650a6606183e8852b07a40784289930225ac26a895c835b0a240d681b515410a265c48a9684cb41544ec81af137d09560508b18836f06dc0da81af03762bd20dbc255035a06dc55242559532))))) (q (q (q (ReplayFast.packedGroup 6 0x15e234bc15b0ba11a562c885930ac1197633c86810cfe0ecc07d81530182073c32e46778a8e0ed225cc4b90afd19be2538fec8cdb078c0b4445388ce114c68b46699ba63e443024663829a0eca32ec5930466007a328cc6f05f9193e1da85910741113622f844d018d18f605980c303e118be6168f8089571a7c19e84aa81230c94048454b89ee36242a58d928c4337dc7908caa8c3f00b400d82228c3b397421885f28c37083c30345fb89ee05b22f9c4751cb5177e1ad868483ab053c0ea45d7815e3cea2eac33d067611422e9c4750d0911462288465018d173e3ad87c48b8f051c17e45bf8676031a2dec1e709090f5e00d83d68ac304a42b045a5872a127424d8381094d0e5623b835b094e0e5425145818b3219fc2cb84a7093915f62ea84c88aef19fc2e784d08adf078c0b8456d99ce14ca2b2c309080a138207ec0fd031900260f480088ac714fc0764561823600ba270c4fd0a0a0de427045518b0615f429d83788a970df4253454785ca3f6a2a0c63d018d14ce30e8fb088fb11f4245452f89ba151a0dcc537037114a61f386028a4b049c702451784a60a8a1abc25106ad034e0ef807f01a514363438de28a0f12546c740f98c4e03e40df41bd82f611c40de45058a8a3e9a0dec76b15fd03e60de80f889f7411435f44e1a0ee031a26dc4730915133e1b785a8899b0d6c24e40ed81da1af2265c69b093e1a12262c1271ad5130e0588c08898317142df9064897302cc06181ea895f154406344ab8a8a1b0217bc69d0aa20bda202c33b1fe907e65fd8c590d8902467e781f9024213cc0f284a30b0615f402484050a26024218fc587028301fc0a0405b80b60c7a0eec05b03b910a602d8428894b016c252441f80b6107a076c05b01d90c6e02d831a894f016c261403980b600e21cfc05b073d0c5602d831484bb016c12e449f80b63952245c05b1ec1096602d825884d7016c13540d180b603420d9c05b0365113e02d861a8013016c004444980b637aa223c05b2159111602d8fa88887016c6a8443580b6405a212c05b0c5d108e02d8a4c8743016c1d0441b80b63e4a20bc05b17e5104e02d8f7c8823016c22443f980b63c321fbc05b1cad0fb602d8e0687af016c30f43d580b61b7a1e3c05b1a6d0efe02d8c12876b016c60040c780b6031a1bcc05b089d00be02d802e86b7016c5f6434d8b363cca18ec1df0eee15b218bc5391ab507de29c902915b6146a082c05b0c4e37741f081f7020a0c5c221825b0dbe30cc21a43178c4e0f840fb89bb041e19e4188c2b3037d041602d80c50166030c08242fb8c4e33bc35e867b0cf21a7c28c8d4120090a4e0ba851a84c3189c29c810b032e33bc33d869f200a350481442559a52146a0e4c3731b021ddc3cf8e7f1e720722124c32f037d08d633e868105ba06fc61590048463116c771858307ae037c0d3812f0036305a113c5951fc908962908bfe8017002c6f642218e3e1e0c5f485a504a2161430241c19cee085c160800b80161e1a0dec2b3041e067c81c40f99a1a03e480241bb8cf206fa0dbc0291e81067e33d8fb3014234420c2c1850cf6067a0c2c3e10b1e182418c902a810b016c81581851ab60f8418e83150c0e304c22f80850815025604a8e03008e00720d7c1af063a40aa0d7c3e100ca181c2ca8cc28303356c0c0867f0345067e02d8325211e163c0cf805683470f84032903f0a35067e032839704c20c5c25241978a7219fc33c85170bf6042a09fc6850273016c679413580b614e451980ed0215047e0f48fe8821714e435e410587ca10d207cc59b203503de3198e1481eb1e9c0e440f38a7215f206ec5490995036e33985f481af0e0424d40bf81f6054a05ecf9f02a502ee1228aa0813f11b42a74099849a035a04bc6450d79024604881a880bf0f14330405b80be016c3fa809f1009017e02d88050fea0c8425c405d89da05c202dc05f00ba016c504809880b702ec02d8c0d0d26140404b85210fa202b6190829e80b720242f185eb017a200405f8649015a0b5402f805b0ffe184c40e8e351705035e12089f4819309044f3409f8d3e38e204cc5d114163be425c8b871819025e27d869480db09244fb406b88ea360a031c6871d5901563018609056a083201fc6991c0100ee19e905a80431e447b9400b8e423ed2002c00505260d6c6e24005807607fc021800502723eb2002c021026a07fc02180051ba640cc2ee8197044900161e3803b02ca106c01f85210776008409a8e7907920f0c02181ff00b6002c2f185c70bba17042e2822505d2065c1908c53046202dc060810b000a0154257890e80170eec010803f037a0f1c01d83c902ca0f0c0ff804300b6393411a82331f2202dc0608099000a105c02a84af001604fc06d80d90dea2cfc1bc8b3880ab015406d844480ab105c0de8055019a2c9412a8af7161a193c0388c04800b067c1f68005069e2d4a002c425037a12bc005813f012e035c37a86ef16b21d0c002403f87760f1c01d841b0792059401083c303fe018c1f8806b06b6393411a8dd304663eb401f806d07da035c1a48b448133068c07b406d80da0264064809f069e2eb2064c34b1771027e21184ab0017424c00581c081332d645a58b5308460d5404f406d835e06ec5a2403f826a032406580c5018202dc3068165008600fc04c81af037606dc07a8b4901fa) (q (ReplayFast.packedGroup 6 0x20b448c44af84aa352428d41d5818e12bc19e81d492db11bc5ff44b986ee222c779888c87df0fbc60b84b888bb13c46cb838709e2117474a496b8c1e3cc2188c85f0622212249bcddd0b3a2052497cbcd0c89154627e87ed0aa11e5619b89688e8f1d1c3ca49038d0e302a480ce97131521263138849037d02764b38959129602744be48fb92ca255c414897a8a1f25244c38935114a25c43e8817b079e143a358c4fd0d611f463e88986823325642c5811891ef0db401748f392ce256426a897c8c3b1824301863b1b6517ce30e8e250be5034e0f780d291d71a7c18090c10d81204641787e9101a1fac408880b104122a63068f308b4f169c6d785871319034e421887b106e034c44448818cf635fa43bc60f1bcd1ef633d902880c7018c3de414b8296369c462487591963b5c463485f97f6316435f48579bce3cc40a5415582aa1b02427c18b0396073436046e58dca146214ccc2b05660cfc016829887c70f8c31c86029093341435e484588363c5a420c3611c890156341867d00aa0d740ec83e9207a030c14f46b78d6e406c301483f88c2348a41ec59f1d451c3e22d8c270e1d20d60d9860486db107c1b648238cfe20747eb8d332182146240fc07b0156115c09742098272082401743bf9eda157c1df85c68d5b1ab42bf481d98d23f4c28c4529848601e409c8529005d1ebe31387af0346198433c8fbb20091ebe0d181790f5d10d608d8129005e0d8421a4819899e128a2a8c0c703c6154225ec4bd0541205e255853f0541205609c802f1c4a180c304863b04c50e061c08e2500691fd658087f48ac713a42b1480981ca12ac29c8417067634ec12a43938726101a402c1d901e604d417688018cf6068481447ff97f241ca379c3c50782309a18bc4df0de503e6313869d0d9a03e20d1c62701f303e435e41978a72065c18b81a31dd9066e454819b12fd1ff623084f103d51fd609c85d28113163c108874080a3022402847b7805a1eda3f6c4fd20f11f9e1de858283d7071c0f58582886b04a421a47d58b0a1e5a20dc39908351f4e2ca80131b6618223e8c93504a6231a3e5c36718363cfa3deced713191c564ad871512590826104875a8c9302c405986488f6f166c3ca45ff8bfe09a23dac1e902e10db61f3836c8f6325544ae843f12811ebe33c87948f5b1fac129880c8f53007421180548f4f211441e88410f8e20fa3d2c13d1f0d1e8e1ad837c8f37161c3cb4799932225f429589668f2f1a1c76447959f2a180a3c8c5c50c091e266f6882d13191e1e447883710fe220c43c888b10f606f4421477f875a0f2a3bac9931e7a26223b9c1930ca51dc6409882709aa206a3b7c2630c0d046644f8953125a250408c89508ed70f9c81a476383262f9a3adc3df0c111d5678e85188d9315dc23e42299e0608a4364852312d91c6668187548e2f1c6438b47598eb2092c1228b6284e326b412282708eb327ac11e89f48eaf09144f647558b2a11f65b3847d005d1d4e2ca8efe8e9b163432e474b8c4a089a3a4c5930b651d1e80a83e88e8b40cc67590068e8702dc6e24741803a108c66f473f9cbe090a303c0030c09090e302860700f604e2036c06d103227b41218b6e80db2e040368b648e73013435a423f8e5208fc4db827313f91ca65b28a4504e62dea38cc241048a1ca238bc717049a1c6239bc73704820914501473793ee09345c0401b8056006c09647358d123d4a399c0c507e91cae126824b048a2d82010c0211bd91ca64ff8a050be227ea38ccb791bfe2df238bc9e513e51c5612988be83731a94274814903711c4e34f81348e1f3b8c22d9049038e31da1a1c4a3093611846a282bf038e0d0a068c4ab0d3e37bc31880d0821712ac34f870f0a72042c12a843307d607dc01581868e1f0ce407244178d3e042a08fc4ab0612101420b811f018d11166ce849f08891c363088619123d0d261a486528e170c9c34a470994ea1ee222ec1a5011a11742c141a785da048c74a81a719c11c0e0bd8fc4869f3d4c1a78d8c82ef37ec093817681bb11ec34e80dc815b13a429f80ad08c23ffa056c69d0a7e02b2372cd410d851a5627e85dd0712173422a8e952062128664083ca872b37ec846839520b90e4e81883ca82ef0e4c34a81770dca1282317c58d1dfd106e1c2841a8aa718bc09644af8aa612ba380cee110691a566b38dfb0d2a39022bbc6790aed158e34e85628d8f10c436341d98cfa07622a5cb010a9519d622d840e85970d7c165417788ee19d2037c06f02ed1bf634386ca8df7080480846f785b63eba30ec5f307d6030c099861c83b31a0c0ec9028873701341cd45df8d36177a1bec37d1ad1122e2398df30c46046c24545df893e177a2cbc5971e650d4e05b835280c31394030438f8a723fa401ec03d0d810df61c7837d0ac20d6c6bf46f58c220fca377c47707691bb6238852d0a1512461b784908dd705cc07d81708a63137c6b944c9871e012c25144a789ee127427b8531094d09c65348a2f04e22bc21e8c6a10752137c23983d11eb9074e0e981cf09911b9e09390028dcb11e41da41d98a72076436046df8c621a7c25584f301a11b6e19e90b68daf401c66f863907d11ad67c0812c851f0e241478e948d67041c18046b189c2150c07642b98d3e13ec35f82b9060d12fe0a484be8c630cec3188e2a8cdf0d6c33746ad82ce) (ReplayFast.packedGroup 6 0x25fc1f188c4801b003434e803d0a921b0414f81cb0fbd00f6030800d10e602b411c869d122616ec486892509da179c48c88990d12213c482891103be11bc0bd80ff1dae142c2448521007a2be2156c2c10c4108e6030800d0d3a212411c862706e20ab422b866086e31a7418fc3270345085634487b88283256c4a688cb0d1201be21f8c5e80c3249c1e883f1073a00340a0838f00c2241418f8377124a1dec354872d0f3e1c1416388991226200c48c890d03be0f8c1a88ed71e7a3634329833106660dd41b88215087a110472c806f1a790f461ce800d02820e3c1e883770d9624943c089071232422c48643d1801a05041ce838f07a21a1c48c43d188e61b2c49289190f02383c1b7901f07a10e762ee8140871f165431990230c6640cc83a4141864e249c0a0892700c200341c7839d116e0b0c4898873113216ec48681df120a2444344846f0a1632ac7988521096d0e3e03082c7071e243448989070d123c3a1c7c00d063f16ec43942e988e6163c84788451d8600741748f5c80c30184006c32700190c4677b897512c225bc4a98311128906ee1dc85d8801b00342f0800d037622dc49283e30bba24620ddc31f0376003434d85950c661ffc2ec83bb07720b441c78736863f003434d8873063e0d7627e8134863f1a6c18f885f05a2213c20d8899116e0b0c7f8890506ba244220dc8cd127a22ac4c9897704a605ec1608b0a837700342f081ba87c716241bec2170f2d06ee0dd86e710e506f6580858d0836174a0ddc37d0376003443981270bba24643438927010606f448382c71e1d0df6006869b03760c241be887309e6049c2828535093a128c14f867f02d607a41f18f3505520ec42ec43e38c1a18fc0638831105e1fac765882a86fb1774006435d84a605ec58541bb801a1a6c31985950ffe17641d883b90376128a19fc43108550c7e07b85450c663cd419f82b320e904664ac895d0c1e046218ec931127624d4499892d125611b4188c4d50ebd0b764ad894d12fe03cc4c988a30e6908d67678956801b0c9c006405588221022008c3731d59003600883e3001a004411a85ec8023003400882e70d023a22008c00d05ce004400682df0d021a0c02a82dd095e16cc18e903506ba3b4a16ec6810b66106c0eccb011021015616f82dd0d0219f4341801d07221ea2008c01105ce0032008c00d00aa0764188801080ab1a0402a801c86230b74341831110220df2188d08f0836007204ec3770f761ee43b0878311f620b404e40f392d225fc26a895a801b0c44079831f001912be4938141924222dc0a08924863f043c487890d12261a246b04311801a06ee093887281e700340dd80f309fa21ca079c0f3100204d20ddc00d10e6045c091831f095e118427e8f710d5a05942a181bb1bde08c427081391f8d06ee0dd8919116e0b0410b831100162492257c5ed063f0c7c34a8872863f00344398127063e00420d0ca3301e620140d0825d2051004645b890d0d12226449280110bce249a008c2c100221ee218fc873001a0c7c17588a0863f0034175858f003a0b2c34283c106fe0ef435b8578862324e444d831f12550c364bd81df11490a6610b85a71cee428a14bc165061a31920ddcddd0c4e0c4409c860520620a646778461207a0f2a0a0c2c30c1e194c3cf878f052e2412008c6d10022194c129860f1271004638f879304f23c6436b400d90e60bb40068011028206ea1f1c919116e248448281c1124906ee1bb82130a3505062f6808304261b9c0dd871b116d00462f3800d05da084c439814102ee0c7437d8010863b0e3c44c890f121a29b4489831d12210e3e489890f09aa24320a0c00d10e616d444c890f121a244c48389270d1210fc26a8e86801b0bb443983e303ce17b40a0845b001a0e3c3de8fe8801b003427e823082830bb41f185ed0c3e079c0a0853904c23b4c2579034828321cc1f185ed001a22dc48c8899028224921f1c5e705da21cc1f182130023249c45b82c7124a2484008890487c7087c8478d910dca1a545378d91211e163c10985f909fa1fb41f18505018e18ec8038251116e249c1628bf70d122432372c53904ba0f94372863b0aa1263e462898f12fd0c463138d0d0c0619e4188498f92fa07044bd498d83be3b024c1c62708ae19840678c9f0aae33bc1568d248377189c0d18679200a180c14c8cef0862406c2ab802d0182098a0a0c589042e0b040058141125500366ee86271306116c33080cf19c2138400681bb1f79260e31381a30cf211847e386610fda0b3a38dc2c1120a24947da871b0ece241c488891317d6243a4b1c38d203d228e752897e8e7f079c39f47bda0261ef237dc3e11b211b9637290068ae315c446241198232256a36bc07f129506f64628963126625bc4bf88a3037a251a2b8c97d12660b0c00840f581ea15c2361c661051636d4207804f048517e636b901b0df617e4361405b8436087c1c6805a93033a8430f44db8252136a4bcc2ed0d0a084c3ea411f9466105c08f863302150bc62ca863305e23ad41b2848480d711d40358b011e0a158241ec5211e4d1b6e34f86da904f006c158883c904302fc18148138fd2204c406882101fe209a40dc81b10261dc404f4973908216ca28dc7b90f06146a450c4fd100920a644f88a11052228a4aac961105225ba4a8c95112a6326c4aa451b9242))) (q (ReplayFast.packedGroup 6 0x2f4318802b0d3e0b6c08d8129020e0c9c1c0842711d62fe419e829b02fe08c4316806b088d08c6193800d05b61a7c09483810c620ecc11984b7092a11d424b80251d7a1134640839282ff0c9c00682db0d3e0e046f7802f041613c42e990050461041e01581290236003405e869f05b6041c2f9831f0c5a311c1eb833d02fe08b42b08c1b01561ff42ab431f8056003416d869f017a041c2f9863102fe08cc6218497064e1d243c343098cb60e720bfc00d05b61a7c015811b1f6105960b28e7a820f04a408d87f5063d02f601582eb064e003434f802b017a041c1e3810f02fe04f428182d1013e222c10b83b716dd05fe1848107001a05fc2e2841682ff00ac00682db0d3e02f40838309003605fa0f5c00d03d600aa1fcca43013d05fe608817e86130c9c18443c78b1a1ce42d94309801a041c01580bd05b60b44184850309760c3c7754309895602fc77540e584c630ac07241eb8d3e0b6c255882081cb039418341d98b1e1ce400e4107801a00ac05e82b10d3e0b6c08382331f5a030405f8300820f00ac006869f05b6041c08080fb0765041e006869f05b63ec205ec3270179039606080be817b00ac094800d0d3e0b6c05e80e5020e311433f856d001a1a7c16d802b03d60f5c083806b03b207e405e8c45092e19fc2ac8fe30ac1076600680bd03d6041c622867f20e22fe416d869f0a65041e00682db005607ac1eb81070d3e076433f847500c20c241168532861320442b041f997f6099c62c81f901821cca0ecc1eb001a00ac094811b0d3e0b6c34284cb0b2a07620f5c5ed01cb003405e802b02360b6c15081eb07ae366c23a849701ca0c241da87d90f9e1f843e687db10161f5a184c02b0236003416d80bd054207ac6cd8497198d0a8682e80a91bf61bba0f5c02b0252046c006869f05b607ac3fa85f283d700ac08d800d0d3e0b6c0f5868508ee0a841da87430a650a86015800d05b61a7c0f58685059616ca0f5c00d0cba00aa083c02b0252117405e800d0e2600ac16d869f020e0f5c0f5867f05a20a8442f82eb0ab215843ec87cf0f9a1f6c51687d68543003438982db00560f5c25582a10a860fa421541eb8252046c24d83f901560ef40f541078bda003434f84ab017a0b6c015811b02a61c4c12e867f059611dc07282b9020e16ca12ec38d0935041e628853281cb423c1da801c817b0034015812902361a7c16d8499092a1a1405e85951e0a177c03a807b03b20f1420440bd8bda003416d869f0056125432e868480570c84193802a812f3cf4447402b8056178400684890cfe00ac318869f05b60f1a015c489017a120c23c800d0d3e0394083802b1b2e04f40f782db106e124c257800d0d3e122433f809705b6011c2b640bd8912039408380971b2e0c2204bc5dd005717b408384890cfe3a24015827504b900ae244867f020e3a2410f8479080a0034072869f084a02f401584a1011a02c405980af012d12861c48ebc817b009c33f8e89043e086c006869f05b6121442087cb1c4a12c405e82b906761044250840889631a7c060833d09f51096244867f020e3a2410d800d0d3e0b6c3348532804f008c0138484880b03946cb8107864e1014244810701ca003434f82db084a11e40f7813d095e3b6c0f38837092706546998513030e0cf436285c5060d11e6212840501ca12240068713061110960068489080a039433f869f1ad60b6c2998ce7009e128a202c5dd020f0034244867f0d3e0b6c0838631078f0f1c2574107820e17b21e3cdc50a65041e244867f001a1a7c16d84af043614cc28d8c51020e23aa184c4af0c3e16f208cc11912b5067e0cf8cde81cb0c9c21284890cfe03941848503078e124c006869f05b60f142608504878f1224184850308ea1094072907308f21e1a184c32701ca0c240068405095e122433f842508f2187c0f384b109e212140328a3309561a7c16d8533000e0f1a258c4af08f2079c30f80e50912109400684f1090a41cc08544798bba039624480e50a0611e4257800d05b614d434f84b08a6b1f8c02d40e5864e14d4257800d0d3e0b6c0f3854501ca31447d84545895e14d40f3861f091213c42424535891212bc006869f0cfe12ac05e821b0a3719fc16d8533019608ca282c4070d8e1af20e0c8bd129625340e0892a897704f403644b7820a260a244c3270912003425b84af05b6079c21384bb053623aa25dc2db0d3e1a142e08302888f02bc2ab82cf0172111a25bc489095e0c9c006869f05b6079c258c5ed0c6237147d843ef8c3e167c3d785ec878f11542038e9507de0f1c7f440af815e3c52103c2071f2112be6b5800c8913003416d869f0d0a16b46b5445181721912212c3270849017e02f85ec884b0c84006869f05b62fe4212820d0cfe14ca212c00d0d3e217a07bc0f70a2210aa106c69f2072083431d8e2a87e312c425d83ca801b0c8400643e39e7a03ca1e8c30d12ca231c1608b40873b19640788424871f189c2288660813f230404f88be86eb25244b883cf130d06a661781a886e31a243d889a4867f045c091802e83eb18f40fa429f8406349a11cc933125a135449841cb8c7618e4063406f86ee01bc01e83e3028103fe3c7877b0d1219944ad87150be901be4bd8989129201bc46340ad92a625744ac89410592256a030c69b0c6603dc35f833f20dd0036194800c807b) (q (ReplayFast.packedGroup 6 0x3401580bd007635ac093800d0d3e0b6c2e08685004e159205ec00d05b600ac01d8d6b024e045c19385dd0d3e0bfc775815905e202f4006802b1ad6049c34f82db06ee1b6c07980b9004e155c07740f3805600346b5812705b63bac0ae815b064e0b4408b81ab0d3e127c135884118220d9c2ec83cb0c1a10ec6f382890e6d02f62b28ce1102102b664081a5204100ee006802b007616ec7e581570d3e0b6c0a483b30dee35ac08785ed08f611ac1058dd31d1216cc0cf836f07623adc29080ad0d123aaa01dc03b0bd902266b581270d3e022414d86bf1f2206dc621408985b60bcc1d981b71f5900ee01d800d05b600ac36d869f0112314410d8dc5043e0bcc7c880b7018a050c36283b508860fd4240868481130034015832700760b6c36d869f1ad606ac0878127022e02243428e8912e616cc240905f01e20f041e183bd034202f2078c0b704560cfa05ec2d11ba608cc01280bd09f60a6c0b8863d0c8a0fe414480f311e60edc3078b710496281205ec2d1048618340e580f103ae02f414483b70ca60dc46eb40bd9486231445e80f5119902261058443016e08ca01dc5ed001a1a7c16d802b060600ec0ad815d0246151c05e81a10112086c3e5821b001a1a7c16d85ad0b6212941e580ab017209d42344089801a00ac01d869f05b60c0c0ae80bd03420c9c168815902b6048c09386db0a8e061c17f833b011203e4371827508220e4a07cc00d0d3e0b6c17f833b04ce0b442d586850422107c06ec7710e6d0226847801d01121be41de905f01e2031c0e583e5041d02f6015803b0246003434f854705b6046410d87cb024e037419382ff067636cc109830302b6057436d81870b5a1a141e580bd004e0de420880f88233003401583270d3e0b6c01d8123024e151c4b9858f0886164403a85ab1d7a204201dc03b0bd9039622184a48077003407282db0d3e00ac2a383271ad6086c10f80bd101200ec17f833b1b661b6c0c383030b5a16c4252807501723f8c51887710c8a04640b181950fd1046603d82d10e2e0b72072c00d05b61a7c0158547064e35ac10d821f017a00ec17f833b1b66084c36d81870b5a03943428485004e389407c84111e5103e6168811905ba106c16386890ae2215c3078d8d087e252a072c00d0d3e0b6c2d68685004e1ac206ec5af108102f6847881480d7013c788403b807617b201ece3b004a1a7c358403b8b6a00ae190803b0bc20c9c015800d06d602f40bf80450056003416d803b0b2e01ac5fc9073009a3af406e80f906ee03943dc87831086222c448803d20da05020bfc00d007601ac05e80f90d3e041e2e086b481f30034035803b00560b6c2e08e1281bb1a7c16d858d0c5e1ad439c821f0b6502f6193802b001a0dac05e80dd06ee003407c802b007601ac3dc86d1095e339c02381e7031a07bc00a800505a208bc17b81d501e210ec6a9889081f301ac01d802b0b8a1f0a05ec03b005612bc19380bc80d70c9c01d85e100d600ec01580bd01ba079c553800d01ba00ac01d806b017a0ddc34f82db0f721b4407c860d204619fc4bc888a81f3210c797889081df170c35e40e580560034272881681bb177401d40bd801a1a7c16d862f08e6333c09480bc80d70c9c01d85e100d612bc158802b00760374134800d05a20b6c0838eea81bb1654319902280d70c9c006802b00760b6c70985990ea6165c25785611bbe3404408403b801a00ec03581ff18a23e44715406b801a01ac01d869f095e0ac4069cfad1f221afa035c03b0056003434f82db1c2611cc10582071f5a1afa01dc06b01a60ac400d80e5001a0374015869f01de154c2cf8015008201340228fab1f1203e40f7803b0d3e0c242ea83f10d7903e6015883f01b9034e19380ef001a039406e802b062e18d416d8e131d660ebc318806b021e03e41678ca31e36034a07cc02b1a02003434f82db05fe00ac1d781ef08e6384c31a803b20be137c24d80f906c200942cf40f98c62031c2ea83c301e103be2f380dc81cb003401580dd0c6a18c401d806b0d3e0b6c1a68ddd018e0394158838f059a328c7dd80ef01f2343416d840f169a0c0c0a6842281cb0b6c709859d0ac10376193806b05d617b406e802b001a039403582b104d20b4434f82db0606041e0a68e63025a0114421872b04dd0396631802a81bb01ac2f6802b001a1a7c17481d880d70c9c03584af042603740728097111503a63cd888c81cb003401581e7007618c407c8ddd0c4e113436140dd8bce01ae2f6806b095e003401580dd01ca09d407440dd81ba377c0a6864e81d312bc006802b01ca423c083406b895e03a4109806b097103a6257800d01d200aa072c2db01c9041e00682db1022039632780e5074103a634f82db05fe0c0c19d84b5029a12cc35e864f0b1e1142035c32700d5039634f80e9029a062c19e830680d700ac00682db1c2612bc102806b044602f6027853080d7191c015c32100560bac00680bd0c6200ac03582b101ca178411940e58056003405e869f05b60394623833d1041039619381eb005601ac00680bd0d3e039422b85e7096e154c0268efc81cb003416d869f005601ac15880e503d602f4083817f037e401419e867f017e0eca0bfc02b00360e6c281800d0c621a7c16d8553104e01042b984bb1e7e0b3c07783ca820f00ac006869f05b61d34299406b801a) (ReplayFast.packedGroup 6 0x3fe23986a502921ae42ad83b3074a104a07ccd93068501a62318069052903de1708f131b3503ce23984e304b903be34f82e1067238ac15c84fb02860ad411d40e18cfe172a068c3c30b6502f61e085b2815f0b8c2ac40ad88fa00bc34183ab09a1027e0e88e5c813b0f043f3409b877a3a7a044c3c3078205cc375909480df0f844dd809b084210e4061825480db078c0f481b280c70f844dd84210c9210b409740619a66325c099405f845a15647758f89028e319a01ec45b0d5900ee0ab8d79204203c4637402b9f76044a013c94100fe22fa010c2c1171500460f18fa703a205aa006c3290642009c2f0802b001a008401386350292055c31882db0db61a7c37b8fcb1ba6385c1d9820b1ad611ec19390050022117c70c84ed01590046006802b004e00842dd81570dee0b6c0a4869f07660c9c6e9820b200a11ec2f3850f03820ddc3dc87830532232400888be8043009c2f083270042003434f803b05b6017c013803d03ce18c46e2830300c212b410980bd06ee01b202fc063001a00ac013803d007600840f3869f05b618c436d8ddd00be0e3c1758043185e05ca031c00d004e00f401d802103ce1a7c16d86311b8a0c0c03084ad00c6134c1bb821300db1ee43c1878912f60c3415688c680c7003401582db0d3e009c31880211b8a0c0c0ae803b007a079c030813b02c61b6c0c38db3096e0bec6868edb0142003434f82db04e225e445240618d3e14e41308135021604ec7724021801a1a7c16d8027007a15cc79f863100561b6c01080611c2e018c03484650795018e006869f004e00f416d802b0db635ac099806d0076049c1bb836f011200ac00682db004e18c434f803d00c235ac093803b04660dbc621846b0356045c02f810f00c50186006802b0d3e0b6c013803d1ad6008436d813300da049c2b98f3f05fe0c0c0ad806f0796175432f806080df00ac0068d6b0d3e0b6c181815b004e00f40d5811700be07ec01086db026601b401d812706ee043c1b783610736207c19f8e310a3a100c037808991e63ab411a406f813e1ca411f875680bf189c49b82fb0c0614443424021801a1a7c0158027007a35ac16d86db026601b4093810f0ae63cfc01d863109a605740b383030766374c70b846b0cfe1194802806f0782103c20380e1079a42e402f860d013e0f4410b80210a9e256a031c0630a9e255a037c09f013a153c10b895680db15cc29c8261026a07dc0b38ee4807b00ec013800d00561a7c16d806d03ce187c01e806f090a1a14101829f13060fba037c06f0056009c01d806d007a003434f82db0c6236cc36d8127093a19fc802844709461af468d804f198a088c01280c700d2128c1b7821302e631cc78d80ee80df00ac013803b00da00f4006869f05b618c430f81e70db6111c35e8627053e13dc242403d8c3e079c006863105b61a7c27e80d103460a7c24286df002a00f2036c00d004e18c416d802b0db61a7c6b58089060605740ac815b1ee2111c35e8d1b1e7e01b432c83ca80db003434f82db004e00ac36d8631007635ac044830302ba05640ad8f71088e1af4313812706c20e6c22b865b00da07b43ac8569131e08e2030c77100d900ee2f38027864e00ac01d8027001a055c0a4822d01e6018411184ed02f9018600682db007600ac013815701e616ec1bb814900c208b42cb8d6b021e0cfc378881280c31f0c29f84e90af9009e193800d0d3e00ac01d80af004e018408f821305b603cc037812319ce397c775907302ba056c1688737017b0f8c11a406f815e00ec006802b00de02f400285c502de0a6c71540bd80de003401582db0db602bc07981e7030e1a7c01d802700c20bfc197833b017a41cc07b867f01f2019c1dd806904463ad4012854081f30ddc07ac17303ae0edc655406f801a00ac07a80f30d3e00ec057802700c20ddc08f821309a60f241e280f917f20e8c2e085c5008e41c4715840f053605a40eb877500de052a07cc0f30772003416d802b0db602bc0f381870d3e00ec013806104260bfc19d80bd20e603dc33f8eb50c1a03fc3ba879f076e194a07bc685199e14647f0901d0a9a2d3406340f5801a00ac05780f30d3e00ec013806104260dbc02783b101ea088c78080f70c1a03fc43a87750f3e3cba030c127095a06f46be4027864e02bc0138005001a00ec01585c500c2048c2ee8ce680c31a7c71586bd053605bc0b4857503e9009e057803b0056003434f8027024e048c07a8061182103d616d8d9b199d018601d80af0bba187a013c0af0076003416d806101ea009400a80271b3638ea07ac03b001a0b6c0158eeb0d3e0bfc2a3806105e202bc079861f090a3c14265844f008e25e475e850e81e7177401d4061815e00ec0308025002a177471d4061801a00ac05789810d3e084c01d86770aca13dc041806109460dbc077c5a90a1d037620f826a815f0034015832705b600ec0d58d6b024e02bc16880dd045a047c087869f0b82206c25240dd801a00ac08f83271ad6045c09381ab0d3e0b6c17f8eeb02b6057405e80dd05b6127c1358211083d02f662c80f7041902be015800d1ad6049c0778327017a2fe416d803b0356045c2ee8377021e1a7c2e085c50d0a41c442086bd0d8e11ac29080af0f7602343b0840d01e608d418e88290a160c42079c3770f761d843d987670a9e0c744a8882881df)))) (q (q (ReplayFast.packedGroup 6 0x140c09e8081171a2c641858ba0820708a47c2403785a205041db800b001a0b6c34383211ad6043c052810302a230f4784811d024e045c0d5805f093e09ac06e87b30d9630ac01782cb06d208a43b3875d0c1210345d5803712aa066c1e7814a823b35ac00681511e120cbc087832105b60f5c0848bf9045a1584281813d14861e9a084c6a303d1040e351800b1ad60c840a082db001a1a1c17f830117f208b407d8d330206049c0d580dd010215541148b8f020b2e8c1858b1a82070b6c35183011c460bfc11683d70ac2140c3d240a5828209ea040c933047224c411a893e806f227c4a8892c801f1a1c3cb86cb0ce2161c3ae895911e61232005c1410ff20504163800b001e1a7c2d08037213a18c427040378aca17b2019d05f02e5003e00582c70282003c19588ff146e23f42bd8191006e22ba007c141001600cc1638081115e029408284fd11fe178447a868d0b0e3b8c29086870a1a3c9c1b7861900021c3c00740a58d0e03e41b785e103d9020610b85e10f3623d2019c141112e23fc00582c70d0e23f47bd857b11ea040c4718033010223940b588e114da11b436587bb0f3e1d743a886530c1a184400785950ff634d44dd88db079a2374844833519560ff40cc817081031bb412a4033828223fc47e8687115e085c3dc8f311eb61834110800e8017002c19581410066002c05288e70d0e225c04081df11f23cf4365824719560cbc6238e2b11ea000430688e30d22059a052c00b0646050447388ff014a00040054105a112178412e4031866a149c082817b0061029646d83350d0e238c347852b19110206318869f037e0cf404086350301020634f81bf067a18c404085730301020634f81bf067a189c35e86310aae0e3c21882811a19002e0a088e700660b1c45782c1042e020434f811d064a22bc16082170d3e0474318868711b6002c00786270212029435e861b11c21b3429083cd12da239208ec8971e7a3fe40ef800f0e5a09241a84081915e085c47f8081064a0472090c6870f2e2fdc793858514a1047610b82c10d0e236c19a800b001e3fe43cb8bf70f8a0d5a052c6310c4e186c34f86bd037e0cf40528447023a04541f38511082604fa084cc3702420296318869f0c4e06fc35e861b067a0e3c09b8ca30351020645788e70d0e225c79e87bb0f2e003c3b685850ce2161c47a904716d618941e682511c16029415c403381020cac0a0808104aa0504473889703be3dec47e87f30fee020416386871ff232ac3dd8d8d0f3e0cbc19a833306621db421e843f0882194c47f86e911ba183434f87650d8a148438380330002080a019c4870066135c64d88e4806f085c3438ff90f7216a438f803681030504457821711fa0b0c3438f3d1ff2003c3cf86530c1a08843dc40378f3e1c441618be90cae09f401b80810dba042412742c78282216a15cc8dd137623920a0c6991bea0502156c32701cd07563e3834b1709072616d81d505e5050634c8dfd0281067e26a82348283067c1938140833f0ab40a086990d0e17ac4288859109a0ae442e8c0d09a60724269884b058e067c3808620857315ec2f18854856b1a646fe41418d3237f415685e30d3205042d084eb01cf0b6c19480e705da0ace0f381539f6231446e283010182054a0a0c5e30d0e30640a042ad8d3213d435342a386421b82073c2b1017f02fc7d68e9d1f6102fe18082ff01ce02fa14dcb6d049a27a214cc29501931cac06489e2852b091c11e824b13e10a364618895119e22ec37688c0850f1c544af895d0546256a13bc2e51fbd09d63208762816702cc1ed844b025d07de3cf87c5041d027e7dc809f03ed099e333817084c3313c68b85d11039097634381ec84b7173c1f942578eee1f146c242558646236a106c6910c26083211fc68d0c261ee426387c0841f184c107423b990e168a11ac68f0a563c2c7664231864a24e2107c3491d1908362958f26840f09dc38a8373129a3ed4495420391ce2a3447041a58d3e06920eec1470add066e762819a8297250c4a3889d12562514291814a80cb356c4dd80652056175c0e681dc83ef11d43aa41f5932a1e5449d41ed9d5a23d20f5cd1f1ad507a677580fb1f6100ee75b83bb007502b6352849f045a02b202fc445093e017a0ecc457184d04ce05984590efd01561bd813307be0a1412d805483a7126c34b84a2820713a40a482570752040c2e880cb1d6e074c116853d0852031c03387b483ab314418141a18342031a0e5c6a31dd60bfc2ec8147191d056e233815b08a5030e06080c30c9507060a3866c837b0cf42e341b5868a040a0d7c7810df9069619c8e7c83470f6c2168406834317b41d383ca833f0f044dc4195801a235a0c1c3e120c504160bd8c9c8093062c6f7845b07c2309c2058049010e0a341438661068e0c540c181b2810b37743138105137619fc33c8085037d063e1c380f88317116c1f0840b184e04bc06f809c81f313c407c41879f8227e20c0c3d5071d05fe34f86b1016205f6255869f03961af471585430b7d04d66bc8135056e055a0b8c373091d05ae23a860b0a95059e2c387810f161e14416415b81820acc41a414b88e2142a0a0c8551cee20e209ac119031d02be2cc80ae8267166c3ad40d788ee035a08ccfef0019028e35180a2810b02140d78180819b06d40664113818a0bba085c6331e69) (q (ReplayFast.packedGroup 6 0x13e0058019035635ac08b8139001e05040068dd30cd2090c1158003006f01b47b8401b9ad6045c0d584c506420b6c006813f00360bfc18181511c46051c0ae858318ce33d4121401b8272374c3348609036e08ac1f285508033002c194800b064e006c00c86a3001e002c16d81410b4200dc1908f5900c2084c04b80af008e013c074847b0a6e3dd469980a309a102be35182db0746333c0738eea812f002c0a0884306421a1c2ca8fab01ce17445fc8b6b0c0a22a444840618282002c16d800f0032006c01b88431eb235ac04b80af008a01340308ebd111e085c064887c80c30b6c19086a30d9e14dc7088f75054615dc03040af8032002c16d800f003600dc6b582b108fa04b4057814d1049025e005800f0032006c01b8d6b0562050416d88431eb20c84351800d0b2a1c647d581c50e720114073821710fa35dc74a8fb710f60dcc14d403785b6122a00dc00b0652002c1938141001600dc00c86a3001e0b6c2d08843012e223c10b887d0036079c7d8800719ce011c74a80c881d321f44478ebd0193295443d401b8282002c006887d1086085c44786a305b60c846b5810f0212006c11780af002e011402680e910461a142358e95019103a643e888f1dee3af4064c26710f502be0058d6b0d46041a04bc00f006e0064351800b05b6168419081fb012e0bac0f38fb1000e0d6204bc2db1ad602bc1eb8560806f002c193800b05b6006435185950a660c845fc87908033002c194800b001e00dc35282db0b42006404b83270192187c14f80e70ba231446bb40e78cfe0b6c0a784b3097903262d08141001617b419086a50191025e00583270282002c007803709ba188c6f986a505b6003419082eb052e384c21a820b05fe3edc14c401980160b6c00780370d4a025c2d08141001a0c9c05283210192079c073801901be0c0c17f814f189e3edc0d98d4a81cf0e8c09c830305fe056c07440c98282210c10b800b05b600346b582b101be03e417f80411f6e032204bcdf3023611cc311813e806f002c194803700160c9c0a08843042e025a06fcf9104660aac6a5403780160c9c0a08037001e002c16d800d0b420c84175827b01be039c15886790cd203e400b804101d2197c14c40f98282210c10b800b001a07ac07d82fd189e3edc63280c881bf0504005800d001e00dc190827b05b6046c094813901be118407440df8282002c00682eb04f6210c34382171ba618140b2865b0ffa39ec0c780df10f609bc126842f106d00de00582db02820bb41098037012d03a607480f9018201ca04fc891076e1dca01bc14100160c9c16d82ed0b42079c190800f001a00dc07386790bda027c00c81ff0e7e18ac23080f981d231bc7e9857e81d30c1417e81c303a215fa04fc61f03ce088c3348047009e19d42308fc7050618143a3862904c20c1417e81c30a7615fa01bc00b05b60bb42d08327028200342f68037040a07fc4409064806f088c02780f8801f002c1938141001600342d080e9001e187c01b8d7902ae3f2c0ff8005067e0c840b54037806e17840a0800b01d20ca4007809f042600341908f3d015a3fe43cb87c50cd6161c08e89910f320b0409040ad912a231446788c1117e203c45d409f84260ca400682db0b420c8409380ad00d701ac04f40ad9ff21e5c3e2858712fa26444b383371271003e0a0800b01d20ca401b800d064235ac26281ab022e003c0a48d7902ae0adc0a88fd31e1202b46ab8167042e1e5c2d4858706de3a6c7324167912a231446788bf117600c4461400f8282002c07484c51ad6045c087800d064206ac01b82db0296085c7fc800f1e7a1f14351805f088a047419f83650e95052e46288cf1182075445f40e980160ca40a586a50282002c00682db0d0e059c10980e902e20c8425487b30f2e25e4391867308f6224c41b88790e06220a0b8c2130ea6025a074c213028203a20b3c141006e052c352800b05b61a1c1908d6b021e05c40b382b11086085c3cb8f3d0b0a38440cd874b16d6172461582fe82e30504421821701d1052e0a0800b001a052c7fc87c51126222443f833710f1052e190800a806f002c0a085a1006e05c4194814a82e335e40ab82b702920b6c00683211fa631bc2f6822d1eb21b2419f86ff0355052e0058327006e002c0a582eb0282002c13d803702960b6c190816702e2002c16882db1dd6398c14c4171801a1a1c36587810f661e3416d8f59021e1a945fc85c50b82181470886b50e72066c143804521163af443d41678236136a0a5c1410b421a94005800d05b61a1c19082ed042617b47ae89791e7a16a4354867f08f61c841db86a50752052c77582ff0bb2053c647414b86de168430f821307462fe42e280470c0a232c75e8206813f1a8c1d1816705fd00de005832900160c9c005803705d605042d083b705a200dc052809f0d46084c005800d05b60c840a58c4f02ce010c0b58eeb039e0d140f882bb02e61f540dd416b845e0bd47e84167989e1a8c0f38ce7093e3bac0e581cf068a07c415d81bb077605ca0a5c00b05b60c840a08037014a1a8c109800d05fe1a1c2e485c5044e1ecc79e8bf1023b07d44bf409f8d4616840f3814100160b6c00681ef1f62339c117804700960c845fc809f18d2222441b81df1361027e00582db06421a8c0f78141001a1a1c1808d332182047404f8102823b) (ReplayFast.packedGroup 6 0x8742d6843f11c6015c47288f710ee23e200cc5e91d1e23d447e8009003202f4749802f00ab015447c860f0ef61e7c7bd865281a70294067c69f01a5029604185e9015e23fc47a8e8f11ce029447140258bd223d41bf8391071200bc46e869f087e23fc01288e2815f003c04180090126129a028c4c302c208cc328402f882602ba00cc0190b2203842d6814302c60574028802e80330e0c00c8397015d003e007885a807f19fc2c8803e8197342c0b440c3845209d2057c02f0286151c7d68300807f1a942098663005d00e60a6803f007208ca054c593043216ca049c67f1d220d6a047c0a91291020e041800b11dd020e00586991bfa214a020c0cb036900fe3528276806b1acc342403389e619bc1ad83850935002601a8033007e1a7c1ae8035006613fc4728009007e024447080410ac6238c2368e8f0d3e13f40bf80ed00d20892020c03500123d9c019403f8012030c01a803f09ce216c27481b902920e7c0f28c37204223940b68e8f11c20104237810f022a110c13f403f8012030c01a803309fe28dc47183b701223a3c2ee84ff11fe28dc34788fd007e148426c403f8ef61f146448ea9015d00ce0678034801300d401f803309ce0ebc29f8d150f86216c25f84370012023a019c0c30bce00ca034c8f911ba0f3c4724033806a00fc06180830066047c19682e10672069407b810b031100ce01a80c3007e020c27f83b7112e22bc16884ab0d3e1a5446e807f09fa1c4c019806902fa03bc0fc8f9b148d020e34f8df510b500fe06185dd0186179c0618035019e020c0a486a501c203cc27484ff11fe0b441db88fd007e024c810816d00823e040984083806a030c06784ff01ae179c44b88af05a20edc47e80df08761a5446e8e7100fe020a06fc8af076e0b4447f8643112e1a5446e807f09fa34c401985211476267478540d7818600d406784ff0bce23fc16883b711fa1a54049c8af112e024c46e807f133a1dec0fb88f4819f3dac42d40c9919a22ac217894e818700d4005885309fe23ba057c335046102a6306861101aa261a01ac00f001623bc2f3800f006a216c00588ef01e63a3c01f88dd11ce0edc78788fc807f0e242ee86a5029213b4070839f0b6500d6007800b11de179c00788fd076e239c01a8e8f007e3c3c46e40578a4637e201fc8e11d1e22bc47e800b11de239c2ee83890152015c47188f5007e239419280af0167163c00e83e10c3900fe26a8523007d015e1c485dd1d1e22bc47e88e7112e238c47a8203131a239402b80af92d623e2054c8e11d1e239c47f819f11c500d600788af11fa0b441db800b11de239c42d85b709ee00d444b88dd006601fc21f8083933a3632019cc81012600ca01ac4f70b6e0e3405480830bba035c68384c9194200d405781d307fe0e4a057c4f70106126c2d2812503a63e242e88201048604cc67a8392814b08343bd828904ad025e4ca8f99012e2642051c58f0c0d02861f09034812f162c6a34047808e3bd202fcbfb0bfa17fc7d2404f8fa2261c2c586191a8d00fe2378dd50f7e2ffc1b78c4a80371a343f8400f80363d1c007403d8b1e26ea007c00b001e17a42f588ec801f17a4005803d001e002c47885e30ef607dc474403d807e006a012c52b0ad61f94754401b8bd2002c429401987060e5c20940158e9a16ca007c68911bd002e2d081410016003c01280151c6e0c84406800d10660d4c1938335030e1faa007c00b001e006409a800b064e006c00c800f0016050401e85e1009e0edc109832905b60c84175805f012e1a1c3dc871f0b523cf410388ca812f13cc40c405f8b42079c35184fd0fda338422a8c730af204bc20790b907160fda027c5e105d6168430f81e70d460b6c2ca868506421f4c02780a100be12141f284fd0aa215e411786371c65017e29284f302f215e2027c3e10106121201ec14100160064194800f00360b6c00683211ad613140d5811700be111424f802f01ba0d941af836903962fe4304803d001a0c8434383b705a20a343dc82170e3e2db40d382068037002c193801a807b13f415f401b8036002c194800f028216842f6803d1a960a2c04b403d8b42006c30f814100160034007801903ce0c8402785ed00c200f406283ad04260aec17e865909fa3dc40af84cf0795025e2d081410016003400780190036079c190804f0bda018401e80c501820ca430f82130d0e352c6308f8905fa025c81a83eb0cea0dbc60c85a6812f16842f681e70abe3dc409d8ed0807b00f46a580c30c960d1421c842d05fa15fc09d857880c307fc06f404f80160c8400d8019001e0504006804f014a0184060862b1a96318400f8fbc80c30034190804f0506018433c80370c09018616d8fd50391013e10981ff0faa19a200dc019001e0504005800d0b420c846b58327003617b402780c100c23dc4230806d82b20442030c22b01bd013e01e8d4b0c9610e421686ac807b30bc7b8401b8032002c6b58117064e0c84194800f028200342d0801b0cf6013c030803d0ed640d41f2833f04be154201ec06d005a097c2f6803d006e186c6a580cf07d100f6059803d077e3db41678d4a80db30ac13182fd01820314711855f1a7d01860a0800b001e006402781ab1ad6045c09c832706420b6c00682430c1208448188423086600bc1b683bf00c20aec17e8e231a7d01863b7806d1de1))) (q (ReplayFast.packedGroup 6 0x127c09383290d460b6c005822d067e037419087ed01fa210420e8bf91e123a543048018800f00240018007004f178c006400780120b6c19382ed002a0ca400186a30022009c017800705fe0cbc01984fd06ee010c07a4033802a0024194801100060b6c00386a305fe0c847758147068a031415d82ed1c8e313c005832705a2187c0f38e3b093e023439f86d91c660ec41dd840f07d61c5c4c34007801200541948011005e0b6c19382ed03ce000c351822f000a001c0e087ed09fa0de40d0402f80160c9c46383210125009e00482db064e0bb40f38321002a000c351802709e6413c2c080070762072a013c009002a0ca419382db05da0c840358002802b002c44580118bc6000e00483290012000c17580268007009c0048037001a004419382db064200bc00a8123022e179c27e844305a20edc2d980d101360dfc04e81dd0a42056402086850d160a646e980f10146000c0c989a91e4e025a00ac015064e0ac43a685b30bce034404e82d1054e08cc14c402f804e00240088327005e417c01b800d0642043c00a814b0066048c08b84430b66179c068837f077a0b441db837105321dec3dc80811ba603c43e2871f04de028c08e824b1f6900ce087874d027a21f424885b2802b13141c68014805f00240088027005e048c08b84431d1100be3a68e88804f002401b800d00220c9c16d832105da086c10f802f006a00cc023870b0bce3b6c10983b7004e1a24064877b0f3e194c6c6860d032610ec2c78d910ede15e40e380c50abe145428880a70a51011e01784fd0069009e4af889f12823e8c45f8027058210bc4cf8fb7133900d6017800905b60044176821f043600dc01a84cd0bce0b6c176800d064e084c2d880551d2a11540238582806b00240088037009e179c01a867905b60bb410f821b04260c9c190800d0b620f14028840f00ab210c1db889110f621f4344877b085e1e7c3e288ad041e229a028c00d042601f404680b10ede210c1db809f0e3a09f2027c02f00120b6c00882ed043e086c3d1402f80120b6c00882ed04260c9c1908037001a013c02a8051005e19ec03481471a660be42f3875505a201842aa8239015a0edc11489a7020a2fda034c2db05da0c840b6816f0986001432840618012004419382db05a200bc33c867b00a200dc006804f05da086c19081471a660be43aa805b0ede130c7c3405b801a155406140518012004401b800d009e0b6c176821b0642014406585e70012004419382db05a200bc33d8037001a013c19082ed043601440a382f91a661d542aa8102805f00dc0048011001a013c16d82ed043e086c1938321039200bc0a18e250bce03946c882d10aaa19041db822903262eca02ac2db05da087c10d832106b63a8424e805502860ed2027c00905b60044176821f064200dc0068327009e00d409e85030bce0b4402d806105fa313c632873680c30b440f78c511f0d016e168813d0a0607bc17c8f86806b0b6c17685ad05b60bb401a8152809f0b6c02d82ec806b14cc6288034806f17a4008c009064e020c0058011001200344c58985010e0184087807300d2045c09183770642013c01b8f7108c2078c03640379ba600dc12140738016262c4b2895703aa25ea030c00b0012020c4638011010e003416d832105da02940f3821306ee22944c2898b12ca24d4160842f009e252422d818b0d8625c43068c928023021c0048083001a01a419084c5024e0c9c05284f300c23fb48278f890022118403940a58016231c049c8a513162594480897b058232440ef872e810f17b4041c009056a01a6005888b00cf0b6c34c82ad00ce02fc08d8fb10416141c342406785b60bb419382b28033229449a897106ea1f440bd8b0e80130024195800f0032002400584ff11de17740008019001e13fc27e800b11de002447a806701061a7c38980870112179c747817f11fa23e40348708810f0e341c8837f082600bc01485931081020e00c800f09fe23fc04380830032003c27f8009001623bc044808711fa23d4747823e811302a40498d68810f006400784ff0016179c47740838012006400784ff11ea23fc00588ef071a23f41918e8f0ef61f147bf88da80cf006400784ff11c613f4004800b11de173422a83890726019c34f80ed0e260a3c0bf85431d6616ca033c019001e13fc00588ef09fa00241ca88e108da0e242f38e95010e17341e68455010614840338d30810723fc47e88f51d521f143b4878f1c1223e42c7806f0a122392033c019001e13fc00588ef001223fc47a84fd1a3a019c2d98005050a0bf41978449200e3b6447c40678cf2038201cc39106fe00e41f6405783fa0a74200401980320cac00440198106179c00c405580a217ea00cc009010600642c98219015217742f480d1071a0e241de88e710b623f446e8089087e1eac30082911ba61d62012c92f1dbd006604185dd001e020c00c86a502923ebc27680e10d060b9482880ff07760af40b74019810617a447e88e7015e3a3c101801911ba10fc1a740198012003c04185e9015e080c052869f11ce23f401280191d1e23d406781bd0a8e015c0338443005e01542d940578d3e151c0de839308b210440f8833b02e6007c15e4019801e020c2f480af11fa239c2698025014a1a7c06981bd0a8e00641e488fd11ba10fc00484d31d1e23d41e283b90eb2) (q (ReplayFast.packedGroup 6 0x5e1908db4802700740048003003e003400c84f5004613ac431886b10e221b40098865088210f42368327107639dc7b180170efa21bc30686150ece1bcc76f80cd1daa219a011c00d003a0f241e28003000a026400c800d0006001400e83c50792008c500824516fd007e2f4800c801300342f49061001a0c8400e84eb00ce0f240048025110e0a64109801e804b0064011c32705a1007e3cd8884803b303400640198bd6003200bce770f423cba007c003003d002e27c800e8003000c43988d7001a24a400c8919064e22dc19090ab068224141608001124a002c1298927003a37342ed8016803b268c7df89a08003000c19388b705820c84006834121560ca4000801d134600ac16840018006241444c800d068242ac193802904361d140118001122206340bd8b07047a2c0a011c003113222dc48380950bce01fc16882d2803b000c19388b705820c84482800d2156201c012801d004e0e64026890d00460bb2013c01d004e0bb408b833f08461d043db811304c5009e2c786830cfa0b7c3d44025801a24a419089050652226485588b7100e084c10f82eb05ce10bc4838177041200044868911006205ec4898f55121e051423f80530219008e0018327116e0034494868105b21a246e587b3124a2fc43918e9904a218143068dbd0bba005a00cc00311ae006419388b68033000c00689290046249c2bd8f5b002e24942ca80188047085c3cb85870bc2005a00cc2c300310086812815480231064008401f981a065200dc003108d005e0018920802721a4430843f10e100460388d08801f049c6c78f4e801333ac00440018002061400b8918800300040098913001e249c008808512520f848238921002e246401e8cdf00be008401480250141005e00088b7001e249c1f090471242161c10b890306de0762000c00f124e004404289291132004c48983e1208e248419180012156243c0ef852b00360d8c26981831219004e007892700220122007c64d0026003c008889880270f84011801311320e2419283e1011602ca009c1910df1003e49380271232007c48983e103221aac0078025035e40ac6ad80130a420dbc01685a31242165403286a10632201c1ee80a1002e096446b402d99be182448c8595124208ec7544013a056356c0e6852107c2201c1ec8c271c1a10ec07180c7002624843ce8027832a24a2012c47508f62434487852b09aa0fcc12d87c906de1de46a78c26803f00941f09047003e249a012c191032e0124013867f0b1e356c0128918804f01bc0314025832201244938687032e24a40078d871ede20f200fc1e1116e0b142ca85dd123200663438217002b3cc45288bf68017249430882530016241c00a8026801724941298611001624343448d471bc2162c01289188017002c4898925003e340448c890f0a2e316c37a400b924a094c3088019121a002c013cde11231006622a892504a6184434485f71bc20f347948918802b0064489861104a6009c12983cd079e24446968f6f002a24343448d470d523c9c33987270a420a4c189401588ea353428e801502ea1f14392878f01b60c4a013cd5f0f260854486800b89e20e340058d931221006621f81e1116e004444c807f00321c7c3a786d107f60b0c13c85f10ca900962ee89208033085448688d7001a24a400c82d71221008e1c4858f0bce177421081a31ab900863068619007a249200fc8d702ee21ca005c38d100e022453784f11ad214bc33f8101003e241c00582a10d2a387c095401f871a14bc487852d0bce249c4038d6908ee29bc080846b003e0ed446b401f871a177400e89210592249200ccffd10e5005629085371ede1aba008c32911ad003e30686110c26249406a892080170244194885a801330c41548ede800f07cc06080eb05a9001611b90271861000e0018005000e00242778d79001a0d4a004c005000e000c190800b001e046427f83531056423c1938fc100f220cc40687eb00120cd4010400f800a001c0078f470019003e001800b001e00442ee882a8023178c007c003017202d42ae800706a6001419482db016e02ac03d80770016385c17f8f8905fa007c34c851f13de20ac4b185e70ee202e405a80ab016e385c518807500ee206c02d810f02c609c43f440098f5a20ba003c00300161fbc2f487f8800b001400785dd05b6000c002908f017202dc05a80ab0046385c1828353001a1a7c60684270bca0c0c25a8024800b000c00587dc800700442ee800300120b6c0088f59000e35e40ab822d09de0cfc190800d05da00140b540118006002400880150dee3f2c6bc81570292164c11583210b6613bc0068c6f0786017200ac0090022000c00a85e7004d005600a804b0031009e004800300220c9c168801506420ca4013800d10860edc63182b1007200742d982690326190401f8b71172201141398a52804f17a40084019843600fc1d0401585b60bb410d821f007e0c6a008c0030012004437b8fcb1af2055c016822b064235ac277800d1fa613b401d40118022002c2f5888a8023000c00384ef0bd9001e005888b09d6000e00385e10005001e00185dd000600240138009064e002400a8007024e043c19480030d460b6c00582d10022231c1bb807300323bac17f830f065e0a54452898b12ca26241db8ebf1e6210bc04789708033002408b80030246) (ReplayFast.packedGroup 4 0x20014001800f0bd6178c48f85e9122e0c9c00488b4800b17a40028003001e004c2f1800d122a184c0058011064e001a006c0030c9a001400985e3001e002c008857b1216005433c8a6d0f3e3d44193870d1166247410b800c802b00146fe8012800b000c00780050bc6248c2f4891b0b0e003c002800306fa0c9c45c40138bc6004c001857b10d5004e001886c80231a1c3448908801f000c00d88d70bc6140400788d30bd6236446a857b0bd22342006c2c3002900262c3837c800f3cc44584005801a3da40068f47001a178c0068003001200743498005003e13ac01083c10792008c0098017000e004405d89c08023005c2b38010802f005c12082451391005e4e2824d1565004606c801903b6415c0088027004a2ae455b89c5157a105412586bb155a420455a80170daa06c46d68ab0804b0abc06c8019001a076c82b8693048a08f44e789d51386105435d8017139613ec01289c6804f2afc12289d6802303640eb8019001a076c82b84eb0c1a3b7c0138ab7138a092c5569081002e1b4c36a8ab10e6200441e981ad026e2aea013c0d903ae091411e82a5139a273c4e183550b72005c30b819d138e1cec02c873d04ca0f4c09b89d0804b0b440d885ef04da015a003c019000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24554 : (runProg 6 (evenMask 217) (s24554,get4 s24554 0) p24554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h46 h54 h61 h64 h84 h94 h96 h100 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u20 Z1399 20) 28) 32)
  have u26 := (R u32 (R u28 (R u20 Z1405 20) 28) 32)
  have u12 := (R u32 (R u28 (R u20 Z1411 20) 28) 32)
  have u60 := (R u32 (R u28 (R u20 Z1412 20) 28) 32)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s24554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4358 u27 27),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z6834,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1954,Z2764⟩,⟨⟨Z269,(R Z4879 u12 12),Z269,Z269⟩,⟨(R u94 Z1104 94),Z7148,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u121 Z2126 121),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R Z5425 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u92 92),Z7309,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u100 Z2288 100),Z3452⟩,⟨⟨Z635,(R Z5850 u60 60),Z635,Z635⟩,⟨Z1743,Z7584,Z1743,Z1743⟩,(R Z2505 u128 128),Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4644 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z6895,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1995 7),Z2850⟩,⟨⟨(R u7 Z312 7),(R Z5027 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z7189,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2187 u110 110) u122 122),(R u121 Z3058 121)⟩,⟨⟨Z479,(R (R Z5501 u27 27) u60 60),Z479,Z479⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7379,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2401,Z3534⟩,⟨⟨Z679,Z6457,Z679,Z679⟩,⟨(R Z1790 u36 36),Z7701,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2560,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4777 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6950,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2050,Z2872⟩,⟨⟨(R u71 Z330 71),(R Z5283 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z7233,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,Z2233,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z519 u27 27),(R Z5715 u60 60),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1601 u96 96),Z7441,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2434,Z3649⟩,⟨⟨(R u71 Z733 71),Z6749,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7788,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u116 Z2643 116),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4802 u12 12) u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z7042,Z1067,Z1067⟩,(R u100 Z2073 100),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z5380 u26 26) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z7274,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2271,Z3384⟩,⟨⟨Z579,(R Z5794 u60 60),Z579,Z579⟩,⟨(R u65 Z1695 65),Z7490,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2454,Z3713⟩,⟨⟨(R u32 Z778 32),Z6782,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1905,Z7839,Z1905,Z1905⟩,(R u116 (R u100 Z2698 100) 116),(R Z4036 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4366 u27 27),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z6866,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1973 u118 118),(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z292,(R (R Z4887 u12 12) u60 60),Z292,Z292⟩,⟨(R u94 Z1113 94),Z7159,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2151,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z430 65),(R Z5467 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z7328,Z1447,Z1447⟩,(R (R Z2316 u46 46) u61 61),Z3501⟩,⟨⟨Z647,(R Z5860 u60 60),Z647,Z647⟩,⟨(R u100 Z1750 100),Z7631,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2512 57),Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),Z6900,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u71 Z2010 71),Z2854⟩,⟨⟨(R u7 Z317 7),(R Z5052 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z7198,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2196,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z486,(R (R Z5508 u27 27) u60 60),Z486,Z486⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7392,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2405,Z3610⟩,⟨⟨(R Z700 u110 110),Z6529,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u100 Z1799 100),Z7719,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2586 u52 52) u54 54),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4785 u12 12) u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),Z6973,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u100 Z2057 100),Z2876⟩,⟨⟨Z334,(R Z5305 u60 60),Z334,Z334⟩,⟨(R u32 Z1202 32),Z7240,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2237,Z3321⟩,⟨⟨Z529,(R Z5741 u60 60),Z529,Z529⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7458,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2439,Z3665⟩,⟨⟨(R u71 Z742 71),Z6753,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7795,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u116 Z2649 116),Z3885⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4806 u12 12) u27 27),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1074,Z7055,Z1074,Z1074⟩,Z2080,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z367 71),(R Z5403 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,Z7286,Z1322,Z1322⟩,Z2275,Z3390⟩,⟨⟨(R Z593 u92 92),(R Z5812 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1703 65),Z7508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2472,Z3735⟩,⟨⟨Z802,Z6798,Z802,Z802⟩,Z1919,(R u116 (R u100 Z2706 100) 116),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4548 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z6886,Z859,Z859⟩,Z1977,Z2827⟩,⟨⟨Z296,(R (R Z4901 u12 12) u60 60),Z296,Z296⟩,⟨(R Z1125 u118 118),Z7167,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2162 u46 46),(R u57 Z3032 57)⟩,⟨⟨Z447,(R (R Z5486 u27 27) u60 60),Z447,Z447⟩,⟨(R (R Z1470 u30 30) u61 61),Z7339,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2332,Z3509⟩,⟨⟨Z652,(R Z5868 u60 60),Z652,Z652⟩,⟨(R u100 Z1754 100),Z7642,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2541 121),Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4724 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z6920,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2018 71),Z2860⟩,⟨⟨(R u71 Z321 71),(R Z5216 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z7215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2216,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z491,(R Z5557 u60 60),Z491,Z491⟩,⟨(R u32 Z1555 32),Z7407,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2425,Z3620⟩,⟨⟨(R u7 Z713 7),Z6717,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7729,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2602 116),Z3868⟩⟩,⟨⟨⟨Z87,(R (R Z4792 u12 12) u26 26),Z87,Z87⟩,⟨Z1023,Z6988,Z1023,Z1023⟩,(R u100 Z2062 100),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z5321 u26 26) u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z7245,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2241,Z3335⟩,⟨⟨Z540,(R Z5759 u60 60),Z540,Z540⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7467,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2444,Z3677⟩,⟨⟨(R u71 Z749 71),Z6758,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,Z7812,Z1893,Z1893⟩,Z2656,(R (R Z3986 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4810 u12 12) u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z7077,Z1079,Z1079⟩,(R u57 Z2095 57),(R u57 Z2945 57)⟩,⟨⟨Z386,(R Z5407 u26 26),Z386,Z386⟩,⟨Z1379,Z7294,Z1379,Z1379⟩,(R u100 Z2279 100),Z3427⟩,⟨⟨(R Z597 u92 92),(R Z5826 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1720,Z7521,Z1720,Z1720⟩,(R (R Z2480 u46 46) u64 64),Z3754⟩,⟨⟨(R Z808 u96 96),Z6807,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1924,Z2735,(R Z4295 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z6890,Z897,Z897⟩,(R u7 Z1987 7),Z2836⟩,⟨⟨(R u7 Z304 7),(R (R Z4964 u27 27) u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z7179,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2177,(R u121 Z3048 121)⟩,⟨⟨Z470,(R (R Z5497 u27 27) u60 60),Z470,Z470⟩,⟨(R u94 Z1481 94),Z7349,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R Z2344 u110 110) u125 125),Z3525⟩,⟨⟨Z663,Z6029,Z663,Z663⟩,⟨Z1758,Z7674,Z1758,Z1758⟩,(R u121 Z2548 121),Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u12 12) u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z6933,Z969,Z969⟩,(R u71 Z2023 71),Z2865⟩,⟨⟨(R u71 Z326 71),(R Z5221 u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z7220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2225,Z3255⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5579 u60 60),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1592,Z7436,Z1592,Z1592⟩,Z2430,Z3642⟩,⟨⟨(R u7 Z720 7),Z6732,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7777,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2632,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4796 u12 12) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z7021,Z1049,Z1049⟩,(R u100 Z2069 100),(R u116 Z2910 116)⟩,⟨⟨(R u7 Z343 7),(R (R Z5326 u26 26) u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z7261,Z1235,Z1235⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3359⟩,⟨⟨Z573,(R Z5781 u60 60),Z573,Z573⟩,⟨(R u1 Z1672 1),Z7479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2450,Z3696⟩,⟨⟨(R u32 Z761 32),Z6764,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1899,Z7829,Z1899,Z1899⟩,Z2665,(R Z4008 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4824 u12 12) u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7114,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2119 121),(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5413 u26 26) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z7303,Z1386,Z1386⟩,Z2284,Z3445⟩,⟨⟨Z605,(R Z5837 u60 60),Z605,Z605⟩,⟨(R Z1738 u36 36),Z7567,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2501 u110 110) u128 128),Z3762⟩,⟨⟨(R u1 Z814 1),Z6817,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1937,(R (R Z2744 u54 54) u61 61),(R (R Z4308 u26 26) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4361 u27 27) u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z6835,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1957,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z270,(R (R Z4881 u12 12) u60 60),Z270,Z270⟩,⟨(R u94 Z1107 94),Z7154,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u121 Z2128 121),(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),(R Z5427 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u92 92),Z7311,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2291,Z3456⟩,⟨⟨Z638,(R Z5852 u60 60),Z638,Z638⟩,⟨Z1744,Z7587,Z1744,Z1744⟩,(R (R Z2506 u110 110) u128 128),Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4655,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),Z6896,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1996 7),Z2851⟩,⟨⟨(R u7 Z314 7),(R Z5040 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z7191,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2188 u110 110) u122 122),(R u121 Z3059 121)⟩,⟨⟨Z480,(R Z5502 u27 27),Z480,Z480⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7380,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2402,Z3589⟩,⟨⟨(R u94 Z684 94),Z6497,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1791,Z7702,Z1791,Z1791⟩,(R (R Z2581 u52 52) u54 54),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4782 u12 12) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z6955,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2052 u36 36),Z2873⟩,⟨⟨(R u71 Z331 71),(R Z5290 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1195 20),Z7234,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2234,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z522,(R Z5723 u60 60),Z522,Z522⟩,⟨(R Z1602 u96 96),Z7443,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2435,Z3651⟩,⟨⟨(R u71 Z736 71),Z6750,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7790,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u116 Z2644 116),Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u12 12) u27 27),Z141,Z141⟩,⟨Z1070,Z7044,Z1070,Z1070⟩,(R u100 Z2074 100),(R u57 Z2933 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5388 u26 26) u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z7279,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2272,Z3385⟩,⟨⟨Z581,(R Z5800 u60 60),Z581,Z581⟩,⟨(R u65 Z1698 65),Z7496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3729⟩,⟨⟨Z791,Z6793,Z791,Z791⟩,⟨Z1909,Z7845,Z1909,Z1909⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4044 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4408,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z6878,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1974 u110 110) u118 118),(R Z2771 u125 125)⟩,⟨⟨Z293,(R (R Z4892 u12 12) u60 60),Z293,Z293⟩,⟨Z1114,Z7163,Z1114,Z1114⟩,(R Z2157 u46 46),Z3018⟩,⟨⟨(R u65 Z431 65),(R Z5468 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z7332,Z1461,Z1461⟩,(R (R Z2318 u46 46) u61 61),Z3503⟩,⟨⟨Z649,(R Z5862 u60 60),Z649,Z649⟩,⟨(R u100 Z1751 100),Z7634,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2518 57),Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4688 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z6913,Z954,Z954⟩,(R u71 Z2012 71),Z2855⟩,⟨⟨(R u71 Z318 71),(R Z5054 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z7199,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2198,Z3211⟩,⟨⟨Z487,(R Z5540 u60 60),Z487,Z487⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7394,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2407,Z3613⟩,⟨⟨Z705,Z6713,Z705,Z705⟩,⟨Z1805,Z7720,Z1805,Z1805⟩,(R u116 Z2589 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4788 u12 12) u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z6976,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2058,Z2877⟩,⟨⟨(R u7 Z335 7),(R Z5308 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z7241,Z1212,Z1212⟩,Z2238,Z3323⟩,⟨⟨Z531,(R Z5745 u60 60),Z531,Z531⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7463,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2440,Z3666⟩,⟨⟨(R u71 Z745 71),Z6755,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1866 100),Z7802,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2651,Z3886⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4807 u12 12) u27 27),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,Z7064,Z1075,Z1075⟩,Z2083,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),(R Z5404 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1331 94),Z7287,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u100 Z2276 100),Z3422⟩,⟨⟨Z594,(R Z5814 u60 60),Z594,Z594⟩,⟨(R u65 Z1704 65),Z7513,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2475 u46 46) u64 64),Z3738⟩,⟨⟨(R Z805 u96 96),Z6801,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1920,(R u116 (R u100 Z2709 100) 116),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4584 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z6887,Z864,Z864⟩,(R u7 Z1981 7),Z2830⟩,⟨⟨Z297,(R (R Z4903 u12 12) u60 60),Z297,Z297⟩,⟨Z1129,Z7169,Z1129,Z1129⟩,Z2164,(R u121 Z3045 121)⟩,⟨⟨Z458,(R (R Z5492 u27 27) u60 60),Z458,Z458⟩,⟨(R (R Z1472 u30 30) u61 61),Z7340,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2334,Z3519⟩,⟨⟨Z653,(R Z5869 u60 60),Z653,Z653⟩,⟨Z1755,Z7656,Z1755,Z1755⟩,(R u121 Z2542 121),Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4732 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z6921,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2019 71),Z2862⟩,⟨⟨(R u71 Z322 71),(R Z5217 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z7216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2219,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z492,(R Z5570 u60 60),Z492,Z492⟩,⟨(R u32 Z1556 32),Z7412,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2426,Z3633⟩,⟨⟨(R u7 Z714 7),Z6719,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1848 100),Z7731,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2611 u118 118) u122 122),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4793 u12 12) u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z6991,Z1032,Z1032⟩,Z2064,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5322 u26 26) u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),Z7257,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2242,Z3351⟩,⟨⟨Z541,(R Z5766 u60 60),Z541,Z541⟩,⟨Z1659,Z7469,Z1659,Z1659⟩,Z2446,Z3689⟩,⟨⟨(R u71 Z751 71),Z6760,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,Z7814,Z1894,Z1894⟩,Z2657,(R (R Z3988 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4811 u12 12) u27 27) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z7078,Z1082,Z1082⟩,(R u121 Z2112 121),(R u57 Z2946 57)⟩,⟨⟨Z387,(R Z5408 u26 26),Z387,Z387⟩,⟨Z1381,Z7296,Z1381,Z1381⟩,Z2281,Z3428⟩,⟨⟨(R Z598 u92 92),(R Z5830 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1729,Z7535,Z1729,Z1729⟩,Z2485,Z3756⟩,⟨⟨(R Z809 u96 96),Z6812,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1925,(R (R Z2740 u54 54) u61 61),(R (R Z4305 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4616 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z6892,Z899,Z899⟩,(R u7 Z1990 7),Z2838⟩,⟨⟨(R u7 Z305 7),(R Z4977 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z7183,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2183 u110 110) u122 122),(R u121 Z3055 121)⟩,⟨⟨Z476,(R Z5498 u27 27),Z476,Z476⟩,⟨Z1485,Z7350,Z1485,Z1485⟩,(R (R Z2345 u110 110) u125 125),Z3527⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6041,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1763,Z7682,Z1763,Z1763⟩,(R u121 Z2550 121),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4769 u12 12) u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),Z6935,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2030,Z2866⟩,⟨⟨(R u71 Z327 71),(R Z5233 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z7221,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2226,Z3257⟩,⟨⟨(R Z515 u12 12),(R Z5582 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1597,Z7437,Z1597,Z1597⟩,Z2431,Z3644⟩,⟨⟨(R u7 Z722 7),Z6733,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7781,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2633,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4797 u12 12) u26 26) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z7030,Z1053,Z1053⟩,Z2070,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z344 7),(R (R Z5338 u26 26) u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z7262,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3372⟩,⟨⟨Z574,(R Z5784 u60 60),Z574,Z574⟩,⟨(R u65 Z1689 65),Z7482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2451,Z3708⟩,⟨⟨(R u32 Z768 32),Z6770,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1900,Z7831,Z1900,Z1900⟩,(R u116 Z2693 116),(R Z4020 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4857 u12 12) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7124,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2121 121),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R Z5414 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z7304,Z1387,Z1387⟩,(R u100 Z2285 100),Z3446⟩,⟨⟨Z609,(R Z5841 u60 60),Z609,Z609⟩,⟨(R u100 Z1739 100),Z7574,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2502 u110 110),Z3763⟩,⟨⟨(R u1 Z817 1),Z6818,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1948 u46 46) u54 54),Z2757,(R Z4334 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4362 u27 27) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z6838,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1963,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z286,(R Z4883 u12 12),Z286,Z286⟩,⟨Z1108,Z7157,Z1108,Z1108⟩,Z2131,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R Z5429 u27 27) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u92 92),Z7316,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2295,Z3458⟩,⟨⟨Z644,(R Z5855 u60 60),Z644,Z644⟩,⟨Z1746,Z7615,Z1746,Z1746⟩,Z2507,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4666 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u84 84),Z6897,(R Z914 u84 84),(R Z914 u84 84)⟩,(R u7 Z1997 7),Z2852⟩,⟨⟨(R u7 Z315 7),(R Z5045 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z7193,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2189,(R u121 Z3060 121)⟩,⟨⟨Z481,(R (R Z5504 u27 27) u60 60),Z481,Z481⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7382,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2403,Z3591⟩,⟨⟨Z689,Z6513,Z689,Z689⟩,⟨(R u100 Z1793 100),Z7711,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2582 u52 52) u54 54),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4783 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6967,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R Z2053 u36 36),Z2874⟩,⟨⟨(R u71 Z332 71),(R Z5296 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1197 32),Z7237,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2235,(R Z3263 u125 125)⟩,⟨⟨Z523,(R Z5730 u60 60),Z523,Z523⟩,⟨(R Z1603 u96 96),Z7456,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2437,Z3661⟩,⟨⟨(R u71 Z739 71),Z6751,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7791,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u116 Z2646 116),Z3882⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4804 u12 12) u27 27),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1072,Z7048,Z1072,Z1072⟩,(R u100 Z2075 100),(R u57 Z2935 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5395 u26 26) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z7283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2273 100),Z3386⟩,⟨⟨Z583,(R Z5805 u60 60),Z583,Z583⟩,⟨(R u65 Z1700 65),Z7497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3732⟩,⟨⟨Z797,Z6794,Z797,Z797⟩,⟨Z1911,Z7847,Z1911,Z1911⟩,(R u116 Z2703 116),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4416 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z6884,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1975 u110 110) u118 118),Z2825⟩,⟨⟨Z294,(R (R Z4896 u12 12) u60 60),Z294,Z294⟩,⟨(R u94 Z1116 94),Z7164,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R Z2159 u46 46),(R u57 Z3029 57)⟩,⟨⟨Z436,(R (R Z5471 u27 27) u60 60),Z436,Z436⟩,⟨Z1464,Z7336,Z1464,Z1464⟩,(R (R Z2319 u46 46) u61 61),Z3505⟩,⟨⟨Z650,(R Z5864 u60 60),Z650,Z650⟩,⟨(R u100 Z1752 100),Z7639,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2535 121),Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4703 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z6918,Z958,Z958⟩,(R u71 Z2013 71),Z2856⟩,⟨⟨(R u71 Z319 71),(R Z5056 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z7202,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2200,Z3231⟩,⟨⟨Z488,(R Z5549 u60 60),Z488,Z488⟩,⟨(R (R u94 Z1547 94) u96 96),Z7398,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2413,Z3615⟩,⟨⟨(R u7 Z707 7),Z6715,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z7723,Z1817,Z1817⟩,(R u116 Z2590 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u12 12) u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6978,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2059,Z2878⟩,⟨⟨(R u7 Z336 7),(R Z5310 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z7243,Z1224,Z1224⟩,Z2239,Z3326⟩,⟨⟨Z535,(R Z5748 u60 60),Z535,Z535⟩,⟨(R u32 Z1614 32),Z7464,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2441,Z3670⟩,⟨⟨(R u71 Z746 71),Z6756,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z7809,Z1871,Z1871⟩,Z2652,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4808 u12 12) u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z7069,Z1076,Z1076⟩,(R u57 Z2086 57),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),(R Z5405 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1338 u92 92) u122 122),Z7289,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u100 Z2277 100),Z3424⟩,⟨⟨(R Z595 u92 92),(R Z5816 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1706,Z7514,Z1706,Z1706⟩,(R (R Z2477 u46 46) u64 64),Z3739⟩,⟨⟨Z806,Z6802,Z806,Z806⟩,Z1921,(R u116 (R Z2714 u84 84) 116),(R Z4286 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z868 20),Z6888,(R u20 Z868 20),(R u20 Z868 20)⟩,(R u7 Z1984 7),Z2832⟩,⟨⟨Z298,(R Z4935 u60 60),Z298,Z298⟩,⟨(R u7 Z1132 7),Z7173,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2166,(R u121 Z3046 121)⟩,⟨⟨Z467,(R Z5494 u27 27),Z467,Z467⟩,⟨(R u94 Z1475 94),Z7342,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2336,Z3522⟩,⟨⟨Z654,(R Z5871 u60 60),Z654,Z654⟩,⟨Z1756,Z7666,Z1756,Z1756⟩,(R u121 Z2544 121),Z3822⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4735 u12 12) u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z6923,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2021 71),Z2863⟩,⟨⟨(R u71 Z324 71),(R Z5219 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z7218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2222,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z493,(R Z5575 u60 60),Z493,Z493⟩,⟨(R u32 Z1557 32),Z7419,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2427,Z3635⟩,⟨⟨(R u7 Z716 7),Z6720,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7772,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2613,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4794 u12 12) u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z7005,Z1044,Z1044⟩,(R u100 Z2067 100),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z5324 u26 26) u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z7258,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2243,Z3353⟩,⟨⟨Z544,(R Z5772 u60 60),Z544,Z544⟩,⟨(R u1 Z1663 1),Z7473,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2448,Z3690⟩,⟨⟨Z754,Z6761,Z754,Z754⟩,⟨Z1897,Z7822,Z1897,Z1897⟩,Z2658,(R (R Z3990 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4812 u12 12) u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z7079,Z1088,Z1088⟩,(R u121 Z2115 121),(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5410 u26 26) u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z7298,Z1384,Z1384⟩,(R u100 Z2282 100),Z3430⟩,⟨⟨Z599,(R Z5833 u60 60),Z599,Z599⟩,⟨Z1732,Z7553,Z1732,Z1732⟩,Z2487,Z3757⟩,⟨⟨(R Z810 u96 96),Z6813,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1928,(R (R Z2741 u54 54) u61 61),(R (R Z4306 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z6893,Z909,Z909⟩,(R u7 Z1992 7),Z2839⟩,⟨⟨(R u7 Z306 7),(R Z5010 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z7184,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2185 u110 110) u122 122),(R u121 Z3056 121)⟩,⟨⟨Z477,(R Z5499 u27 27),Z477,Z477⟩,⟨Z1487,Z7366,Z1487,Z1487⟩,(R (R Z2346 u110 110) u125 125),Z3528⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6057,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1787 u36 36),Z7684,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2551 121),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4774 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6942,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2038,Z2868⟩,⟨⟨(R u71 Z328 71),(R Z5266 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z7224,Z1182,Z1182⟩,Z2228,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5584 u60 60),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1598,Z7439,Z1598,Z1598⟩,Z2432,Z3645⟩,⟨⟨(R u7 Z723 7),Z6744,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7783,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R Z2635 u52 52),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4798 u12 12) u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z7031,Z1058,Z1058⟩,Z2071,Z2914⟩,⟨⟨(R u71 Z361 71),(R (R Z5371 u26 26) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z7264,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2269,Z3375⟩,⟨⟨Z576,(R Z5786 u60 60),Z576,Z576⟩,⟨(R u65 Z1692 65),Z7485,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2452,Z3710⟩,⟨⟨Z773,Z6779,Z773,Z773⟩,⟨Z1902,Z7836,Z1902,Z1902⟩,(R u116 (R u100 Z2695 100) 116),(R Z4028 u12 12)⟩⟩,⟨⟨⟨Z247,(R (R Z4866 u12 12) u60 60),Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z7141,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2123 121),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5415 u26 26) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u92 92),Z7306,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u100 Z2286 100),Z3447⟩,⟨⟨Z621,(R Z5845 u60 60),Z621,Z621⟩,⟨(R u100 Z1740 100),Z7582,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2503 u110 110) u128 128),Z3775⟩,⟨⟨(R u1 Z823 1),Z6825,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1949 u46 46) u54 54),Z2758,(R Z4342 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4364 u27 27) u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z6852,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1971 u110 110) u118 118),(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z289,(R Z4884 u12 12),Z289,Z289⟩,⟨(R u94 Z1110 94),Z7158,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2136,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5462 u27 27) u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z7323,Z1393,Z1393⟩,Z2310,Z3500⟩,⟨⟨Z646,(R Z5858 u60 60),Z646,Z646⟩,⟨(R u100 Z1749 100),Z7627,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2509 57),Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4668 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z6898,Z917,Z917⟩,(R u71 Z2007 71),Z2853⟩,⟨⟨(R u7 Z316 7),(R Z5049 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z7197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2194,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z482,(R (R Z5506 u27 27) u60 60),Z482,Z482⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7384,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2404,Z3596⟩,⟨⟨(R u94 Z692 94),Z6521,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u100 Z1797 100),Z7717,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2585 u54 54),Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6971,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R Z2055 u36 36),Z2875⟩,⟨⟨(R u71 Z333 71),(R Z5301 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z7239,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,Z2236,Z3319⟩,⟨⟨Z525,(R Z5736 u60 60),Z525,Z525⟩,⟨(R Z1604 u96 96),Z7457,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2438,Z3663⟩,⟨⟨(R u71 Z740 71),Z6752,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7793,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 Z2648 116),Z3883⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4805 u12 12) u27 27),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1073,Z7049,Z1073,Z1073⟩,Z2076,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5401 u26 26) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1319 94),Z7284,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2274,Z3388⟩,⟨⟨Z585,(R Z5809 u60 60),Z585,Z585⟩,⟨(R u65 Z1701 65),Z7503,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2463,Z3733⟩,⟨⟨Z799,Z6795,Z799,Z799⟩,⟨Z1914,Z7850,Z1914,Z1914⟩,(R u116 (R u100 Z2704 100) 116),(R Z4113 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4535,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z6885,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1976 u110 110) u118 118),Z2826⟩,⟨⟨Z295,(R (R Z4899 u12 12) u60 60),Z295,Z295⟩,⟨(R u94 Z1119 94),Z7166,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2161 u46 46),(R u57 Z3030 57)⟩,⟨⟨Z440,(R (R Z5479 u27 27) u60 60),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z7337,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3508⟩,⟨⟨Z651,(R Z5866 u60 60),Z651,Z651⟩,⟨(R u100 Z1753 100),Z7640,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2538 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4716 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z6919,Z961,Z961⟩,(R u71 Z2016 71),Z2859⟩,⟨⟨(R u71 Z320 71),(R (R Z5206 u26 26) u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z7211,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2207,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z489,Z5550,Z489,Z489⟩,⟨Z1553,Z7400,Z1553,Z1553⟩,Z2423,Z3619⟩,⟨⟨(R u7 Z710 7),Z6716,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1845 100),Z7727,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2596,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4791 u12 12) u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z993 20) u52 52),Z6983,(R (R u20 Z993 20) u52 52),(R (R u20 Z993 20) u52 52)⟩,(R u100 Z2061 100),Z2888⟩,⟨⟨(R u7 Z338 7),(R Z5312 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7244,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2240,Z3328⟩,⟨⟨Z538,(R Z5750 u60 60),Z538,Z538⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7465,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2443,Z3675⟩,⟨⟨(R u71 Z748 71),Z6757,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z7811,Z1879,Z1879⟩,Z2655,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4809 u12 12) u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z7071,Z1077,Z1077⟩,(R u57 Z2089 57),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z5406 u26 26) u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z7291,Z1378,Z1378⟩,Z2278,Z3425⟩,⟨⟨(R Z596 u92 92),(R Z5821 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1712,Z7518,Z1712,Z1712⟩,(R (R Z2478 u46 46) u64 64),Z3741⟩,⟨⟨(R Z807 u96 96),Z6806,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1923,Z2719,(R Z4292 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),Z6889,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1986 7),Z2834⟩,⟨⟨(R u7 Z302 7),(R (R Z4950 u26 26) u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z7175,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2171,(R u121 Z3047 121)⟩,⟨⟨Z469,(R Z5496 u27 27),Z469,Z469⟩,⟨(R u94 Z1478 94),Z7346,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R Z2342 u110 110) u125 125),Z3524⟩,⟨⟨Z657,(R Z5872 u60 60),Z657,Z657⟩,⟨Z1757,Z7672,Z1757,Z1757⟩,(R u121 Z2547 121),Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4749 u12 12) u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z6928,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2022 71),Z2864⟩,⟨⟨(R u71 Z325 71),(R (R Z5220 u27 27) u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z7219,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2224,Z3254⟩,⟨⟨Z506,Z5576,Z506,Z506⟩,⟨(R Z1579 u27 27),Z7430,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2428,Z3637⟩,⟨⟨(R u7 Z719 7),Z6727,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1851 100),Z7775,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2629,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4795 u12 12) u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z7017,Z1046,Z1046⟩,(R u100 Z2068 100),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5325 u26 26) u27 27) u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u96 96),Z7260,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3355⟩,⟨⟨Z545,(R Z5777 u60 60),Z545,Z545⟩,⟨(R u1 Z1666 1),Z7475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2449,Z3691⟩,⟨⟨Z758,Z6763,Z758,Z758⟩,⟨Z1898,Z7826,Z1898,Z1898⟩,Z2659,(R Z3996 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4822 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7091,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2117 121),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z392 1),(R Z5412 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,Z7300,Z1385,Z1385⟩,(R u100 Z2283 100),Z3443⟩,⟨⟨Z602,(R Z5835 u60 60),Z602,Z602⟩,⟨(R Z1736 u36 36),Z7561,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2489,Z3759⟩,⟨⟨Z811,Z6814,Z811,Z811⟩,Z1931,(R (R Z2743 u54 54) u61 61),(R (R Z4307 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z6894,Z910,Z910⟩,(R u7 Z1993 7),Z2848⟩,⟨⟨(R u7 Z309 7),(R Z5019 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z7185,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2186 u122 122),(R u121 Z3057 121)⟩,⟨⟨Z478,(R Z5500 u27 27),Z478,Z478⟩,⟨(R Z1499 u125 125),Z7367,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2347 u125 125),Z3531⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6065,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1788 u36 36),Z7700,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2556,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4775 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),Z6945,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2044,Z2869⟩,⟨⟨(R u71 Z329 71),(R Z5275 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u32 Z1191 32),Z7226,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2232,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5586 u60 60),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1600 u96 96),Z7440,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2433,Z3647⟩,⟨⟨(R u7 Z725 7),Z6748,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),Z7787,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u116 Z2640 116),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4799 u12 12) u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,Z7033,Z1062,Z1062⟩,Z2072,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z362 71),(R Z5376 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z7267,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2270 100),Z3382⟩,⟨⟨Z577,(R Z5788 u60 60),Z577,Z577⟩,⟨(R u65 Z1694 65),Z7487,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2453,Z3712⟩,⟨⟨(R u32 Z774 32),Z6780,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1903,Z7837,Z1903,Z1903⟩,(R u116 Z2697 116),(R Z4031 u12 12)⟩⟩,⟨⟨⟨Z267,(R (R Z4874 u12 12) u60 60),Z267,Z267⟩,⟨Z1103,Z7144,Z1103,Z1103⟩,(R u121 Z2125 121),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5417 u26 26) u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u92 92),Z7308,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2287,Z3449⟩,⟨⟨Z625,(R Z5848 u60 60),Z625,Z625⟩,⟨(R u100 Z1741 100),Z7583,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2504 u110 110) u128 128),Z3776⟩,⟨⟨(R u65 Z840 65),Z6833,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1951,Z2761,(R Z4350 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24554 ok24554)
