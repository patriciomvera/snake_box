import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8781650060673777647638) (lf 57349)) (node (lf 123705863954589) (lf 774704900767809564) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 918839882200645686) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 7010483398720960593928) (lf 6510288929) (lf 6510288929))) (node (node (lf 106507) (lf 954848891969896476) (lf 1071944679627096096) (lf 106507)) (node (lf 10920724719606218145828) (lf 9371900838335818137628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99740291233317385855918090) (lf 9150593969139103825978) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 6272559594774731063308) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027202705) (lf 119856096297012) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 1117018059967332392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 941365585509941392) (lf 8486511190180933402696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523604031) (lf 8781541968785162420236) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 1008916274136809479) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 136347495350324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 9150621011627589025888) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7453367392674450538516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7453232287984164061210) (lf 1597575)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 13690830902) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 6272640657369000624136) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 94567060045864) (lf 828752497295687716) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 136349911810076) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 7896161332227578953792) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 7231799293808627335180) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1946329107) (lf 116557561364534) (lf 891813887195267128) (lf 1946329107)) (node (lf 1387139475112869908) (lf 837764092583657516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 126457528238156) (lf 14430134419) (lf 14430134419)) (node (lf 794689) (lf 6272586620770541846548) (lf 794689) (lf 794689))) (node (node (lf 15944730714125) (lf 14228217940) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 1026930672914726964) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558295504352788506) (lf 5682227753418909384712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 6125039690877872898070) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 891797394520850458) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 864776894657511452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 1117018059967332406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 125353386082344) (lf 792724799788285990) (lf 1433745)) (node (lf 11611234445) (lf 426024) (lf 11611234445) (lf 11611234445)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 864793387331960843) (lf 999907975236354118) (lf 5838921751)) (node (lf 3825655861) (lf 8486403088396713525292) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 139652204838996) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1144031962425442390) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1008923970718318644) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664186910) (lf 6124985639985762959368) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3277119) (lf 7674593214670058078230) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 94567060045835) (lf 7674638256163890004000) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8412580074508629049372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 105565599039546) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 135805726941383) (lf 7674728314962298044424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 11543085067) (lf 891803991590617126) (lf 5435957261)) (node (lf 11879702699) (lf 918844280247222312) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 7453232280287582666764) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764553) (lf 1144016569262653498) (lf 2214764553) (lf 2214764553)) (node (lf 8120639529) (lf 123156845821996) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 136353804124246) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522841) (lf 8191102047635353419796) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 1035953267681312868) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 15435874356) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 6493929528659879837704) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244363) (lf 828744800714293270) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 6789122479731647971354) (lf 548871)) (node (lf 123708011454621) (lf 1026906483658653724) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115941660810297348) (lf 1026926274868150326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709957996704) (lf 720650713075810312) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155211) (lf 981870486713761803) (lf 7453232293481722200100) (lf 1155211)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 126456320278586) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 126453166161972) (lf 999895880608448560) (lf 1812127763)) (node (lf 864788446912544912) (lf 15704342568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 126457259802696) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 5903633724897170210836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 13422878792) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581229) (lf 1053944574500094004) (lf 1581229) (lf 1581229)) (node (lf 8120901717) (lf 126459138850916) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 891794095985967124) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7453250302382673575962) (lf 1335443)) (node (lf 12013854883) (lf 837755296490618908) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1144030862041055286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 7231871349203642138632) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980976582794) (lf 9060139048) (lf 7674737337554715590692) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 837764092583575592) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 8781325796003048243212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 123154362794038) (lf 936849883469054008) (lf 46732801187861)) (node (lf 34638441930791) (lf 1026915279751790636) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 981902375571374166) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 954875276826345524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 6272523563778688778248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 7674566193072293806102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 936833390794637338) (lf 11074084997)) (node (lf 125355869642914) (lf 1116978477548355612) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486466157489704943750) (lf 15704342582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238163494748198) (lf 792708307113869320) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695883) (lf 1138728) (lf 7453313359374526644262) (lf 1695883)) (node (lf 11611185293) (lf 105557411676200) (lf 11611185293) (lf 11611185293)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 117657878806662) (lf 954865384912748602) (lf 117657878806662) (lf 117657878806662)) (node (lf 3825655849) (lf 8412670155297269645356) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 14630469643) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 1117010363385823284) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195735) (lf 7010429355525432049672) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195205) (lf 7010528442413815775254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 774704907143184412) (lf 7674674284960909033504) (lf 1630343)) (node (lf 126455515504774) (lf 9371810766343270563868) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514274869385) (lf 9150485882748046737466) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504023753) (lf 8191246156226359771144) (lf 15504023753) (lf 15504023753))) (node (node (lf 3288604689) (lf 9060139060) (lf 792726998811541546) (lf 3288604689)) (node (lf 11745452199) (lf 14227767336) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 9150539933640156676168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 6789194529629104635916) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155861) (lf 963875879145439243) (lf 5973155861) (lf 5973155861)) (node (lf 2031801) (lf 126455380754476) (lf 2031801) (lf 2031801)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293467) (lf 6789194534027151147028) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 1117019160485757030) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 17046683700) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 7305586267904576503816) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3178833) (lf 8191210135125922136086) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7674566195271317061658) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 774704901304713244) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377182403) (lf 918844280247222326) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 1035913685531148316) (lf 6789194542823244169252) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 139650460008506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857655943338) (lf 666609716570521612) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 1138740) (lf 855785090176237624) (lf 14161191059)) (node (lf 3959857203) (lf 837764092583641132) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 136352864600136) (lf 5839151171) (lf 5839151171)) (node (lf 140204243140798) (lf 6493929535256949604372) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6862900449933387776138) (lf 1144026464867303500) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9372063007504822370404) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3457387) (lf 7453277323980437848090) (lf 1089541)) (node (lf 8338730055520019054755) (lf 963856087936040988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1144031961552699446) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603336999258325028) (lf 747672310840082440) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 105557411561483) (lf 999889283538681892) (lf 385035)) (node (lf 1351106279510458404) (lf 1116987273641295912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114362968260804) (lf 9371909865326282195008) (lf 114362968260804) (lf 114362968260804)) (node (lf 1076488969238724782) (lf 6789095450437302304780) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 126452897726518) (lf 891817185730150462) (lf 954848892909928580)) (node (lf 34638307581975) (lf 7896044227642150830124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 123159530176596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 10805813403) (lf 1008923973604081750) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866543) (lf 981901273039798324) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410617757850) (lf 7305541231908302716936) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 6493992586751244533782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 6493992592248802672672) (lf 13221601413)) (node (lf 125355869642884) (lf 7896044218846057807900) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 7379562422871689527354) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 7674674271766769500168) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 837764097751072812) (lf 8781478932684030279718) (lf 1433759)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 128655746220096) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7674566187574735667212) (lf 1728691) (lf 1728691))) (node (node (lf 3825393685) (lf 1008908580441292858) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 9371900847131911159852) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 6494001592850987663380) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1144034160575987764) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 7674512142180183867400) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211591) (lf 7231916392896497319958) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 85770967105564) (lf 7305793446681575456800) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7822338307344378200092) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 7896161328929044070458) (lf 114912455598217) (lf 114912455598217)) (node (lf 16644882660) (lf 8191291192222633558024) (lf 16644882660) (lf 16644882660))) (node (node (lf 10805715085) (lf 105557411659787) (lf 7231952435987167510576) (lf 10805715085)) (node (lf 16040452263) (lf 14362001448) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 117661166649416) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783959) (lf 7231952416195958210572) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155849) (lf 12886007872) (lf 5973155849) (lf 5973155849)) (node (lf 34638576050203) (lf 139649520484396) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 136354072559706) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 8781442893991406600212) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 1144042957541720170) (lf 2214830097) (lf 2214830097)) (node (lf 13624729795) (lf 963872580610506806) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297)) (node (lf 3293521) (lf 7674728322658879438870) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 738675007189975066) (lf 1335429)) (node (lf 2617548835) (lf 7895981168451274506268) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1035937872303685686) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 7305649318299359805448) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 10470121500) (lf 792723700276658212) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 9150611967044938924060) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 109964048269376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 6051207673089068548108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 139647305891892) (lf 7453367412465659838520) (lf 12013756563)) (node (lf 12550824099) (lf 1008900880973856812) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 9150566957436944203852) (lf 14295916739) (lf 14295916739)) (node (lf 1040481) (lf 675621313871790100) (lf 1040481) (lf 1040481))) (node (node (lf 8043618172539877081226) (lf 1035944471588290644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 1144019866924613684) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033349713947) (lf 139653681234026) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 6125012669280108625942) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 7674674281662374150170) (lf 1409392645)) (node (lf 55528357437477) (lf 10469408796) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 15033172022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 7010528434717234380808) (lf 15369789605) (lf 15369789605))) (node (node (lf 81605370723245044590002182) (lf 117656804573224) (lf 7010528451209908797478) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 109955995041832) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968211596) (lf 119859653066816) (lf 114362968211596) (lf 114362968211596)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 116558702747780) (lf 136348770959414) (lf 999906875724726340) (lf 116558702747780)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295908500) (lf 9371981933915436531796) (lf 14295908500) (lf 14295908500)) (node (lf 3211529) (lf 7305631310497920057364) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 14362402902) (lf 10805813397) (lf 10805813397)) (node (lf 1144019871287689374) (lf 14227767348) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701915) (lf 5534689829625983565832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 6494001593950499291158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3219847) (lf 747685504979615776) (lf 1105927)) (node (lf 56628003282983) (lf 7379562406379015110684) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 8265006138411358617658) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 855758701897170952) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 981879282806915083) (lf 7305793449980110340134) (lf 1187857)) (node (lf 4228243499) (lf 1008911876090232872) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7822338331533634011208) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 738667310608580620) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959255) (lf 1116994971498381370) (lf 5972959255) (lf 5972959255)) (node (lf 8120639541) (lf 9150548925446248644652) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 9371972927815693402198) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 7305658332095684329492) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 15033524320) (lf 10805829783) (lf 10805829783)) (node (lf 12953526433) (lf 1144037459110920244) (lf 12953526433) (lf 12953526433)) (node (lf 140202833862815) (lf 5903633718300100444168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408201) (lf 8191147084731138834454) (lf 3408201) (lf 3408201)))) (node (node (node (lf 109960357789828) (lf 837755296490422283) (lf 891800693055733792) (lf 109960357789828)) (node (lf 31339370061861) (lf 8486457122796149047324) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 116557561364532) (lf 8781478938181588418608) (lf 11879456905)) (node (lf 35737416622125) (lf 1026943867054456872) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724066449) (lf 8486484168583169130568) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264353848) (lf 8781478918390379118604) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1269787) (lf 1144019867529101376) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 116553870131252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 125359358771296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 8191183112428646236180) (lf 3277089) (lf 3277089))) (node (node (lf 4362346513) (lf 17046757502) (lf 4362346513) (lf 4362346513)) (node (lf 15235375299) (lf 12482723894) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 6051252706886319079432) (lf 6510338129) (lf 6510338129)) (node (lf 3424597) (lf 7674755344256643710998) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 6051252716781923729434) (lf 155653)) (node (lf 123708011454623) (lf 85765396955164) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 954868679756480566) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7231844327605877866504) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 221195) (lf 954848892238331932) (lf 6494001601647080685604) (lf 221195)) (node (lf 10920724715757726105608) (lf 8265105201110486532124) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99740291233317385788735498) (lf 9371954898024021098554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 6493920523659648335884) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 123154362794036) (lf 891809489148756016) (lf 1204243)) (node (lf 864788446912544912) (lf 1144039658134208552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 123158724870216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 936825694213242892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 1008916276754251848) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581243) (lf 139646432886836) (lf 1581243) (lf 1581243)) (node (lf 6510288981) (lf 128657893703776) (lf 6510288981) (lf 6510288981)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8191102050933888303130) (lf 1204363)) (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 963886874261880886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 6494001586253917896712) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 9060122664) (lf 8781478931584518651940) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 139648446742556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 8043735284817523802176) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 7453160222693544607756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3557007381) (lf 117656804573238) (lf 8191246182614638837816) (lf 3557007381)) (node (lf 11363446580124630417428) (lf 900814488306368556) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 136353133035596) (lf 14698569923) (lf 14698569923)) (node (lf 1729451534196670528) (lf 6789095454835348815892) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 1035937872303685684) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765570287405265141786) (lf 5903588682303826657288) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309873) (lf 6789122477532624715798) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 8191246166121964421146) (lf 4630814725)) (node (lf 125905692565667) (lf 954848888547098652) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1144039658134208566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 56631493189671) (lf 7305703361494888349704) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 126452897726504) (lf 7010591501604692099110) (lf 1695889)) (node (lf 11879686309) (lf 136347495333928) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 123158187999296) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 6051252709085342334988) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 900822184887795723) (lf 999913472794493008) (lf 84023517546408279781031942)) (node (lf 66524279136309) (lf 109962706092076) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587207) (lf 9372062998708729348180) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1008926169741606923) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 1026938369496236084) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658228184424664121374) (lf 6272559592575707807752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 747680007421476886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 117656804573195) (lf 792721501253402656) (lf 1122439)) (node (lf 95668720124038) (lf 8486367050803601473564) (lf 95668720124038) (lf 95668720124038)) (node (lf 12101460473106039078920) (lf 9150449853951027707962) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407143297191) (lf 882780299661443080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 11543863340) (lf 936839987864404006) (lf 2214731785)) (node (lf 11879702695) (lf 13422362664) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 6789167508031340363788) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959253) (lf 900825487650652224) (lf 5972959253) (lf 5972959253)) (node (lf 1573049) (lf 125355869110316) (lf 1573049) (lf 1573049)) (node (lf 999917328870719638) (lf 139652339056726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195163) (lf 6494019607249497178132) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 15301640203) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1144040757645852724) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 6789077433839769534472) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260747) (lf 8191183113528157863958) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 7231844337501482516506) (lf 286731)) (node (lf 123708011454609) (lf 10469310492) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 1035933474257109046) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709957996704) (lf 8191075019440519381000) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1269899) (lf 981870490002604060) (lf 747687704002871332) (lf 1269899)) (node (lf 58826892337187) (lf 9150548916650155622428) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 9371981919621785370682) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7305577262904345001996) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 425991) (lf 7231979461982978293816) (lf 10134659219)) (node (lf 105564995960976) (lf 16643981352) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 9371981927318366765128) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 6051207677487115059220) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073885339) (lf 13422362635) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581213) (lf 12482723892) (lf 1581213) (lf 1581213)) (node (lf 66526963769417) (lf 128658162139236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408169) (lf 7674755343157132083220) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7674611231267590848538) (lf 1597587)) (node (lf 15235080355) (lf 864776894657495068) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1008923970718318646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3624206347) (lf 891802892078989348) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 900814488306286632) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9371900858127027437632) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 6051225687487578062860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 123151745204235) (lf 8191291218610912624696) (lf 117108525670547)) (node (lf 34638441930775) (lf 11543167020) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 693635712381304852) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305586188) (lf 981902375839809622) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117051) (lf 13690830900) (lf 140200686117051) (lf 140200686117051)) (node (lf 122060489244874) (lf 6493884492663606050824) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473717) (lf 720658409657204758) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 999883785980543002) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1144000075715231772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 16643981366) (lf 1646665) (lf 1646665)) (node (lf 13208400242012120989734) (lf 7010591485112017682440) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302663) (lf 136348502523944) (lf 7674674288259443916838) (lf 1302663)) (node (lf 792728653582860428) (lf 125351036895272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 9371972915721065496640) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6789122472035066576908) (lf 2023603) (lf 2023603))) (node (node (lf 117658348609670) (lf 963872584167505978) (lf 117658348609670) (lf 117658348609670)) (node (lf 66524279136297) (lf 8634031084182186917932) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232641470535) (lf 8412724221582542372950) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 14630871130) (lf 2080595991) (lf 2080595991)) (node (lf 12953575609) (lf 1144031961552699444) (lf 12953575609) (lf 12953575609)) (node (lf 123710025195727) (lf 7231790284410349322248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 765694405930991638) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 85770967089180) (lf 828750298272432160) (lf 1122313)) (node (lf 1035923583015338118) (lf 7527172387765978988572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 9371846811632964010042) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 7674755336560062316552) (lf 16711999689) (lf 16711999689))) (node (node (lf 5436088337) (lf 3624304651) (lf 7010591503803715354666) (lf 5436088337)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 9371900862525073948744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 792710506137124876) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475593) (lf 981890277923356683) (lf 3825475593) (lf 3825475593)) (node (lf 16644571321) (lf 9371981911925203976236) (lf 16644571321) (lf 16644571321)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326235) (lf 7231916391796985692180) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 1144040758250029158) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1144050653250650164) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 7674521149379438624776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211601) (lf 8781505945485701529622) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 720660608680460314) (lf 1106053)) (node (lf 1008911880453079184) (lf 774704901438930972) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 954873077803057206) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 6789140484234552836104) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 1053928084040663068) (lf 7305703376888051138596) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 9372062984415078187066) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 8191020978444014092300) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 136348502523956) (lf 8191210153817619808312) (lf 10403111059)) (node (lf 3557187619) (lf 900814488306352172) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 139651399532616) (lf 5839151123) (lf 5839151123)) (node (lf 140203706269886) (lf 6789077440436839301140) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043492070650799079562) (lf 963886877550231636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 1008911876090232884) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048137830297584173128) (lf 136354877866086) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260715) (lf 999880487445659668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3539307) (lf 792718202718519322) (lf 872488965)) (node (lf 1351717) (lf 981870486713958428) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 14630469686) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 8191102041038283653128) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385031) (lf 116557292929064) (lf 1071946878650351652) (lf 385031)) (node (lf 1351106279510458380) (lf 1144008871808172072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 8265123235300205346880) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144045712696787118) (lf 7010456379322219577356) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 116558702747794) (lf 1105974) (lf 7674737355146901635140) (lf 116558702747794)) (node (lf 65425170161703) (lf 8412553061706957799468) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531272257522401300) (lf 9150593983432754987092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 6789122476433113088020) (lf 3514795) (lf 3514795))) (node (node (lf 10537361557) (lf 1026938371845161046) (lf 10537361557) (lf 10537361557)) (node (lf 140200551866527) (lf 1008922871206674484) (lf 140200551866527) (lf 140200551866527)) (node (lf 999919527894007962) (lf 7453115184498247565320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 6789140491931134230550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 738678305724858400) (lf 11074183301)) (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 7822284280641524072506) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 828737104132898824) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695903) (lf 837764092583575563) (lf 855775194571587622) (lf 1695903)) (node (lf 4228259887) (lf 12482723880) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 136352327729216) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 720652912099065868) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972877333) (lf 12483354682) (lf 5972877333) (lf 5972877333)) (node (lf 66524816023605) (lf 8412679162496524402732) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976631495) (lf 9371954913417183887446) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 6789149498030877360148) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 1026943867054456884) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862871) (lf 666607517547266056) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227975) (lf 7305703369191469744150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 85771235541020) (lf 882793493800976416) (lf 79174032212100)) (node (lf 31339370061863) (lf 9150503880653881835548) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495625) (lf 116560715481146) (lf 13490495625) (lf 13490495625)) (node (lf 15436906696) (lf 999873890375893000) (lf 15436906696) (lf 15436906696))) (node (node (lf 11879456909) (lf 109960223064116) (lf 7305739412282139934768) (lf 11879456909)) (node (lf 16040583343) (lf 1117010363385823272) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 9150548940839411433544) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 7453313345080875483148) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450144256008) (lf 12885426187) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 32439015923739) (lf 9372062976718496792620) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 139652607492186) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 7010591491709087449108) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 16644104312) (lf 4362346525) (lf 4362346525)) (node (lf 14161600707) (lf 1008908577555300406) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 6493947543058389352456) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 882787996242837526) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 6272640667264605274138) (lf 1597573)) (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 13422362678) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 7453223270889304653832) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 1116978478555529244) (lf 8781442902787499622436) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 9371972895929856196636) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 6124994649384040972300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 102263909990454) (lf 7674728341350577111096) (lf 14161240211)) (node (lf 12550824083) (lf 11543150636) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 8486511192379956658252) (lf 14295916691) (lf 14295916691)) (node (lf 1040449) (lf 5903651739295679725588) (lf 1040449) (lf 1040449))) (node (node (lf 1286173) (lf 1053958870366240852) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 918844280247222324) (lf 69823350956079) (lf 69823350956079)) (node (lf 1558297154224275530) (lf 139654620758136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506477) (lf 693636811892932630) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 8191183115727181119514) (lf 2483134469)) (node (lf 55528894308389) (lf 1116978477548339228) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 1117015860944044086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 765686709349597192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 119856096297000) (lf 6789194543922755797030) (lf 1187979)) (node (lf 11879686315) (lf 116553870114856) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7674539165976971395084) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 139647037456438) (lf 8781560015069509140550) (lf 1237015)) (node (lf 1515577) (lf 9150449846254446313516) (lf 1515577) (lf 1515577)) (node (lf 117112082825364) (lf 128657088397396) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 7674566191972782178324) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 1117010364392734806) (lf 10805813389) (lf 10805813389)) (node (lf 9371810785588751483038) (lf 1117009263874179124) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701911) (lf 5682263782215928414216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 6789149499130388987926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3416479) (lf 765699903489130528) (lf 73735)) (node (lf 56628540153895) (lf 7822284264148849655836) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 8412580091001303466042) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 8191210127429340741640) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 7674728331454972461094) (lf 1140957193)) (node (lf 4228243495) (lf 12885426216) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 8781388846397831544844) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825393673) (lf 1144016568389681159) (lf 3825393673) (lf 3825393673)) (node (lf 4362543145) (lf 9371909854331165917228) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 126458199326806) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 7453232284685629177876) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 12953460897) (lf 15301640244) (lf 12953460897) (lf 12953460897)) (node (lf 140202699612375) (lf 6051207670890045292552) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457353) (lf 7010591492808599076886) (lf 3457353) (lf 3457353)))) (node (node (node (lf 109960827576454) (lf 837755301926486044) (lf 909815091565248544) (lf 109960827576454)) (node (lf 26940786647049) (lf 8634031075386093895708) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 119859250413626) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940553) (lf 117656804573236) (lf 7305793455477668479024) (lf 14026940553)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 119860189937736) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130745) (lf 855760900920426508) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 1144019866924613643) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325099) (lf 117653515976756) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 9150612004428334268512) (lf 5973401673) (lf 5973401673)) (node (lf 3293473) (lf 8781478922788425629716) (lf 3293473) (lf 3293473))) (node (node (lf 6510092321) (lf 17046683659) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1116994970222805046) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 936831191771381782) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 6125039693076896153626) (lf 286725)) (node (lf 106113677893777) (lf 864776894657396764) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 963875879145439286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313232) (lf 7305631303900850290696) (lf 15101313232) (lf 15101313232))) (node (node (lf 352267) (lf 963856091493089308) (lf 6789149506826970382372) (lf 352267)) (node (lf 10920724719606218145800) (lf 8412679153700431380508) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813212455107) (lf 125356808634426) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962059) (lf 6789068428839538032652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 125353386082356) (lf 8191246178216592326704) (lf 1543675923)) (node (lf 105564995961004) (lf 15435874344) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322158224) (lf 9371954905720602493000) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310388959) (lf 8781650055176219508748) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590831888008332066826) (lf 1035937874518523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532077) (lf 864793387331960884) (lf 1532077) (lf 1532077)) (node (lf 66526426865737) (lf 136354475212896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 882786896731209748) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3408231) (lf 6789167515727921758234) (lf 1335435)) (node (lf 15235063971) (lf 9371720694350722990108) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 14227767350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 6789149491433807593480) (lf 15772442819) (lf 15772442819))) (node (node (lf 7526974222789667537028) (lf 3489988619) (lf 882795692824231972) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 9372062967922403770396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 8265096213702441074752) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485263) (lf 7674521151578461880332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704491029) (lf 117657073008694) (lf 8781541992974418231352) (lf 5704491029)) (node (lf 1387137825643986964) (lf 963864884029079596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 139651667968076) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 1144030862041055243) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216672799) (lf 13422362676) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245066955) (lf 6051162634893771505672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 7010483406417541988374) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 909811793030365210) (lf 9463472261)) (node (lf 125905692565637) (lf 963856087936057372) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 15435874358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 327687) (lf 7231952430489609371686) (lf 1302667)) (node (lf 97318390243469) (lf 139646432870440) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 6125039685380314759180) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86871553228934) (lf 918836587893719098) (lf 86871553228934) (lf 86871553228934)) (node (lf 35737953558569) (lf 9150503889449974857772) (lf 35737953558569) (lf 35737953558569)) (node (lf 52232775721031) (lf 8412697199984778100822) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 6789140490831622602772) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 1008926172627337306) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1035945568885194804) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 6493920521460625080328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 85771235426332) (lf 7231952427191074488352) (lf 1237127)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 9371810782835944980538) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 1144008871808172043) (lf 999890383050309670) (lf 3288473609)) (node (lf 12819243183) (lf 13690830888) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8486457146985404858440) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825377289) (lf 954868679756480523) (lf 3825377289) (lf 3825377289)) (node (lf 16644571321) (lf 9150611975841031946284) (lf 16644571321) (lf 16644571321)) (node (lf 1108007568553951382) (lf 9372062999808240975958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 765693306419363860) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 15704342580) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 7010438362724686807048) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3342667) (lf 8781478923887937257494) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7305631313796454940698) (lf 548875)) (node (lf 864779649745649808) (lf 1116978477548240924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289283) (lf 12885426230) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 6125057697579801018376) (lf 15101198496) (lf 15101198496))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 6789167521225479897124) (lf 1400971)) (node (lf 58827831877675) (lf 8265123215508996046876) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 9371999934020294885434) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 7453151215494289850380) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 1105972) (lf 7305766438277950718008) (lf 10403094675)) (node (lf 105564995944592) (lf 17046683688) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 128656283091016) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271902) (lf 6124994653782087483412) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073901723) (lf 13422911560) (lf 120409073901723) (lf 120409073901723)) (node (lf 1417373) (lf 1144016568389681204) (lf 1417373) (lf 1417373)) (node (lf 6510288969) (lf 136354743648356) (lf 6510288969) (lf 6510288969)) (node (lf 3457321) (lf 909808494495481876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3391851) (lf 765696604954247194) (lf 1597603)) (node (lf 12013887651) (lf 900805692213329948) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 14362001462) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848542276) (lf 7453232278088559411208) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253969) (lf 102263909990440) (lf 8781541981979301953572) (lf 253969)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8412679173491640680512) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 6125012663782550487052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108525670533) (lf 123154631229494) (lf 999900278654959672) (lf 117108525670533)) (node (lf 31339772698647) (lf 7379535393577343860780) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522516036) (lf 9371909876321398472788) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397525) (lf 1008923973335646294) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 1117004865827602484) (lf 140200686117039) (lf 140200686117039)) (node (lf 122060489244826) (lf 6789032397843495747592) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506485) (lf 6125057705276382412822) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 1071941381092212762) (lf 10000375941)) (node (lf 125355399856260) (lf 7084387479601361141788) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 17046683702) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 7231952413996934955016) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433735) (lf 139647037456424) (lf 828753596807315494) (lf 1433735)) (node (lf 1433647) (lf 442408) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 126456722931776) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 2214780949) (lf 981886979388424203) (lf 2214780949) (lf 2214780949)) (node (lf 8120639543) (lf 116559775957036) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 8634085150467459645526) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 7674584206371291693076) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1144034160575987723) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 1008926169741606964) (lf 12953575601) (lf 12953575601)) (node (lf 140202833862875) (lf 7305577260705321746440) (lf 140202833862875) (lf 140202833862875)) (node (lf 3342661) (lf 8781415873493153955862) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751602697) (lf 85765396856843) (lf 8191183119025716002848) (lf 2751602697)) (node (lf 26940786663461) (lf 7822320292945868685340) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 9150503897146556252218) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 909801897425715208) (lf 16711983305) (lf 16711983305))) (node (node (lf 5436219409) (lf 9328574516) (lf 8781478934883053535274) (lf 5436219409)) (node (lf 16040452267) (lf 1144030862041055272) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 8043744296414825070664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130775) (lf 8781442889593360089100) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959241) (lf 1008911878707740736) (lf 5972959241) (lf 5972959241)) (node (lf 16644571321) (lf 128654404042796) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348821) (lf 125358956118106) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 2214846493) (lf 15704580202) (lf 2214846493) (lf 2214846493)) (node (lf 14161584323) (lf 900822184887795766) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 675614716802023432) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244369) (lf 7305793441184017317910) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 6789140494130157486106) (lf 1138821)) (node (lf 1008911880453062800) (lf 7379472334386467536924) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840344261) (lf 963880277192015926) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 7010501413119470108680) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 7453277329477995986980) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 9371954881531346681884) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456714) (lf 8043681241621995257920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 8781316788803793485836) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 139647037456436) (lf 8781505964177399201848) (lf 12013723795)) (node (lf 3557187603) (lf 954857684640104492) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 116561923440716) (lf 14430150867) (lf 14430150867)) (node (lf 1148553160883421374) (lf 7010438369321756573716) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043618172539944263818) (lf 963886877818667092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244511) (lf 12885426228) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 139653412798566) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 1071938082557329428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3260783) (lf 7010591495007622332442) (lf 2483101701)) (node (lf 55528357404707) (lf 1026906483658752028) (lf 55528357404707) (lf 55528357404707)) (node (lf 98530627489893313900199942) (lf 1144034160575987766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848296484) (lf 6494019600652427411464) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385055) (lf 116553870016523) (lf 8781650068370359042084) (lf 385055)) (node (lf 1351104630041640972) (lf 3624304680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114362968260748) (lf 8412697187890150195264) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144045712428351662) (lf 7231817308207136849932) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 116558232961156) (lf 1138742) (lf 891820484265033796) (lf 116558232961156)) (node (lf 93696104730989123407855654) (lf 102266124582956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 125358553464916) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7010483405318030360596) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 1035945571099918422) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299262110) (lf 1026937269984591924) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 738672808166719510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 6494001599448057430048) (lf 13221666949)) (node (lf 56627600613411) (lf 102265050841116) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120453641) (lf 7896071256936496496698) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 8191183105831576469512) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695919) (lf 954857684640038923) (lf 8191210143922015158310) (lf 1695919)) (node (lf 7449485359) (lf 1116994970222805032) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 139650862661696) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 2214780937) (lf 12482723851) (lf 2214780937) (lf 2214780937)) (node (lf 3825639465) (lf 8486466138791496826924) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 125358687682646) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 7010510426915794632724) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 15033172020) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 7674638250666331865110) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 837755296490422279) (lf 8191237162221244547104) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8043735265026314502172) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 9371900854828492554298) (lf 14027399305) (lf 14027399305)) (node (lf 16644882632) (lf 8781650052977196253192) (lf 16644882632) (lf 16644882632))) (node (node (lf 14026940557) (lf 109960491499572) (lf 7674674293757002055728) (lf 14026940557)) (node (lf 1450033) (lf 1053962166686400552) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9371909869724328706120) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 7674674273965792755724) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030750228) (lf 12886040640) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1414164371814629418) (lf 105557411676212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 9372063002007264231514) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 7674674278363839266836) (lf 3178785) (lf 3178785))) (node (node (lf 6509830173) (lf 16643981323) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 1026922976333217846) (lf 15235342531) (lf 15235342531)) (node (lf 6510338137) (lf 7453178234893030866952) (lf 6510338137) (lf 6510338137)) (node (lf 3375445) (lf 7674737329858134196246) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 6789149501329412243482) (lf 1204359)) (node (lf 2886000675) (lf 8486276978811053899804) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1144024264971190326) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7674584199774221926408) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 1144000075715018763) (lf 7010591500505180471332) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 6272568601973985820684) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 109960223064118) (lf 882806687940509752) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 1116987273641361452) (lf 102266595197074) (lf 102266595197074)) (node (lf 14698602707) (lf 123158993305676) (lf 14698602707) (lf 14698602707)) (node (lf 991329) (lf 6051225691885624573972) (lf 991329) (lf 991329))) (node (node (lf 18143888236565) (lf 14228185172) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 954873077803057204) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275482) (lf 5460866824533992112136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522861) (lf 8191048005539336503318) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7453340374375221149722) (lf 4630618117)) (node (lf 55528894341157) (lf 1144000075715215388) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1144037459110920246) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 6789194527430081380360) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187975) (lf 123154362794024) (lf 7305703377987562766374) (lf 1187975)) (node (lf 11611234469) (lf 117653515960360) (lf 11611234469) (lf 11611234469)) (node (lf 5436465227) (lf 9371927879724791709760) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 693631314334793740) (lf 974899) (lf 974899))) (node (node (lf 5838659603) (lf 139646432886795) (lf 936857580050448454) (lf 5838659603)) (node (lf 35737953558581) (lf 7822320301741961707564) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112082825364) (lf 9371999948313946046548) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178765) (lf 720657310145576980) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 1144031962157006934) (lf 10537312397) (lf 10537312397)) (node (lf 1144019871287591070) (lf 1144030862041055284) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451415) (lf 5903624711100845686792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 7231871356900223533078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3383707) (lf 7231916398394055458848) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8043645193033766928412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8486367067296275890234) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731789) (lf 1053936880133685292) (lf 882796792335859750) (lf 2214731789)) (node (lf 7449468967) (lf 1116998268757737512) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8486421118188385828936) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877321) (lf 1144016568994218042) (lf 5972877321) (lf 5972877321)) (node (lf 66524816023593) (lf 9150566939844758159404) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804653068439) (lf 9371981935014948159574) (lf 135804653068439) (lf 135804653068439)) (node (lf 3408153) (lf 7674593213570546450452) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 1144037459110920203) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 1117018059967332404) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 6124994647185017716744) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162443) (lf 7305739397988488773654) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109960827576452) (lf 864776894657298443) (lf 936836689329520672) (lf 109960827576452)) (node (lf 31338833158153) (lf 116558702215196) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 9371927876426256826426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 6051198665889813790732) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879587985) (lf 117657073008692) (lf 7674728336952530599984) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 1117015860944044072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 9150566955237920948296) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712122552) (lf 8781532961585907662860) (lf 16712122552) (lf 16712122552))) (node (node (lf 50029859676187) (lf 954873081225707592) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 125351036895284) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 9371972933313251541088) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 855765298966937620) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919820304) (lf 1144050653854679160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 1144016568389681206) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 6493974564656153624584) (lf 6510338081) (lf 6510338081)) (node (lf 3490133) (lf 8191291199919214952470) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 6272613645666841002010) (lf 548869)) (node (lf 123705863938193) (lf 954848888546983964) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 1008911876090232886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313184) (lf 7674566185375712411656) (lf 15101313184) (lf 15101313184))) (node (node (lf 614411) (lf 981870489734168604) (lf 7305658340891777351716) (lf 614411)) (node (lf 10920724719606218129416) (lf 8634040082585348653084) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 9371972912422530613306) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 126452897726516) (lf 936845485422542896) (lf 1812111379)) (node (lf 97318457409680) (lf 1144040757645852712) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 125357748158536) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310388927) (lf 5682272796012252938260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590957989897410068490) (lf 13422362631) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532061) (lf 954865381221548084) (lf 1532061) (lf 1532061)) (node (lf 5973385289) (lf 139653010145376) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 7674737328758622568468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3424615) (lf 7010528444612839030810) (lf 1597579)) (node (lf 11476983971) (lf 85765531271196) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1117009263874179126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 7010510420318724866056) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046280383705464964) (lf 9328558120) (lf 8781532974780047196196) (lf 7527046280383705464964)) (node (lf 1417261) (lf 94561624227880) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 116561118134336) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485231) (lf 675616915825278988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 119856096297014) (lf 7674755362948341383224) (lf 5704687637)) (node (lf 1387139475112755220) (lf 1008900880973873196) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 1144030862913814612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251527134608856825886) (lf 1144024264971190324) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066907) (lf 6124949611188743929864) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 7305631311597431685142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3539315) (lf 8191264180520473935898) (lf 10000343173)) (node (lf 94569074278532) (lf 10469425180) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486466157489772093574) (lf 1144040757645852726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219110) (lf 7674638242969750470664) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 1105960) (lf 7305739406784581795878) (lf 1433739)) (node (lf 11879686285) (lf 102258474139688) (lf 11879686285) (lf 11879686285)) (node (lf 6375989323) (lf 9371954901322555981888) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 6272613637970259607564) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 954865381221548043) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543159) (lf 8043735273822407524396) (lf 4362543159) (lf 4362543159)) (node (lf 52232775720983) (lf 119861129461846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 7010501419716539875348) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1053962168901124186) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 14362001460) (lf 4362592305) (lf 4362592305)) (node (lf 105785658223678075989245982) (lf 6789068426640514777096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178821) (lf 6494019608349008805910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 774704906874748956) (lf 7305739403486046912544) (lf 1368199)) (node (lf 126455045701766) (lf 9150449837458353291292) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512069) (lf 109963645616186) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 891787498916200456) (lf 16711999717) (lf 16711999717))) (node (node (lf 5435957257) (lf 1144008872681259052) (lf 6789194546121779052586) (lf 5435957257)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 765688908372852748) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972860937) (lf 963875882433953856) (lf 5972860937) (lf 5972860937)) (node (lf 16644571321) (lf 9371972904725949218860) (lf 16644571321) (lf 16644571321)) (node (lf 1108003719927611542) (lf 8412724223781565628506) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 8781415872393642328084) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 15435874315) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 16643981364) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 7231799291609604079624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457357) (lf 855766398478565398) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 7453205266386399789082) (lf 548899)) (node (lf 1008894837821505680) (lf 1144000075715117084) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311491) (lf 1116998268757737526) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 1026906486276390940) (lf 765702102512386084) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 9371927859933582409756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 136351925076026) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 7674512144379207122956) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 425995) (lf 7674701319752812838968) (lf 12013707411)) (node (lf 3691421747) (lf 94561624293420) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 9150639012831959007304) (lf 6107619411) (lf 6107619411)) (node (lf 140204243271870) (lf 6272568606372032331796) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073868947) (lf 13691347020) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565599924380) (lf 954868679756480564) (lf 105565599924380) (lf 105565599924380)) (node (lf 8120967257) (lf 139653278580836) (lf 8120967257) (lf 8120967257)) (node (lf 3522857) (lf 936830092259754004) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 8191120065332397817882) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 954848888547082268) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1117010363385823286) (lf 1630279) (lf 1630279)) (node (lf 195719848542244) (lf 7674593206973476683784) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647185) (lf 105562176487464) (lf 936838888352776228) (lf 647185)) (node (lf 26941055082509) (lf 11543085096) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 117660629778496) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 6272586616372495335436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85771907383428) (lf 125353386082358) (lf 1071957873766629432) (lf 85771907383428)) (node (lf 34638307680295) (lf 7822257251347178405932) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522515988) (lf 9150566961834990714964) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1008923970718318603) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117023) (lf 1144026463994478644) (lf 140200686117023) (lf 140200686117023)) (node (lf 122060489179290) (lf 7231754255613330292744) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 6272631657866327261206) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 6125057710773940551712) (lf 11074117765)) (node (lf 1026915284114751620) (lf 7822257242551085383708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1144050653250650166) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007367) (lf 7305739390291907379208) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695879) (lf 94567060111404) (lf 8191183122324250886182) (lf 1695879)) (node (lf 3288719403) (lf 136347495350312) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9371981922920320254016) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 1543675913) (lf 981886982677020730) (lf 1543675913) (lf 1543675913)) (node (lf 35737953542185) (lf 9150539918246993887276) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232641372183) (lf 123159664394326) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 738671708655091732) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1144034161448697946) (lf 6375596059) (lf 6375596059)) (node (lf 12953575585) (lf 14630469684) (lf 12953575585) (lf 12953575585)) (node (lf 123710025195679) (lf 7453151213295266594824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162439) (lf 6789194535126662774806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899282953) (lf 85771235524636) (lf 855771896036704288) (lf 4899282953)) (node (lf 31338833174565) (lf 109961632350236) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 9371864826031473524794) (lf 14027399365) (lf 14027399365)) (node (lf 136354878750920) (lf 936823495189987336) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 9731940489) (lf 102263909990452) (lf 7010591507102250238000) (lf 9731940489)) (node (lf 12819226791) (lf 1008923970718318632) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 8265105225299742343240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 7010591487311040937996) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155873) (lf 1008911876090232843) (lf 5973155873) (lf 5973155873)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 9371972930014716657754) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 792714904183635988) (lf 3440925) (lf 3440925))) (node (node (lf 4362346527) (lf 15704612970) (lf 4362346527) (lf 4362346527)) (node (lf 15235326147) (lf 954865381221548086) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 8191029983444245594120) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260753) (lf 7453367393773962166294) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453223280784909303834) (lf 1204357)) (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 1008916274136809526) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 7231862342004387381256) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 125354795368476) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 8265042170506912530496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 5682272791614206427148) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 139646432870411) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 3959873587) (lf 963864884029063212) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 9150548943038434689100) (lf 14698586323) (lf 14698586323)) (node (lf 1040505) (lf 7305586274501646270484) (lf 1040505) (lf 1040505))) (node (node (lf 8043618171440365453450) (lf 1008922873824018516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956091) (lf 1116998268757737524) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 8781650059574266019860) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7453313352777456877594) (lf 4630585349)) (node (lf 29140078370853) (lf 1035913683047710748) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1026943867054456886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 6789167505832317108232) (lf 15369789637) (lf 15369789637))) (node (node (lf 647215) (lf 116557561364520) (lf 6789167522324991524902) (lf 647215)) (node (lf 1351106279510409228) (lf 105557411659816) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713499443340) (lf 8486484164185122619456) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372022478413690945710) (lf 7305604284502109274124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848892909928580) (lf 136348502523958) (lf 936856480538820676) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 9150422824656682041388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295908548) (lf 126458065109076) (lf 14295908548) (lf 14295908548)) (node (lf 3178761) (lf 7231844334202947633172) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1053959969877868630) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287689390) (lf 1035944469373550644) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690034775) (lf 630578720528236552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 8191093041535610290198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 6789149504627947126816) (lf 13221798021)) (node (lf 30239724216359) (lf 9371783744745506291740) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 8043645209526441345082) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 8781478916191355863048) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581133446) (lf 963864884028997643) (lf 8781505954281794551846) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 981890277923356712) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 9372062987713613070400) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 6789140486433576091660) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475607) (lf 12483387450) (lf 3825475607) (lf 3825475607)) (node (lf 66524279119913) (lf 117659287601196) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 9150611998930776129622) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 7231871355800711905300) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 15033171979) (lf 10805829787) (lf 10805829787)) (node (lf 12953526449) (lf 1117015860944044084) (lf 12953526449) (lf 12953526449)) (node (lf 140202833862863) (lf 5682272789415183171592) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342663) (lf 792716003695263766) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900799099506311300) (lf 837755301658050588) (lf 7674737335355692335136) (lf 900799099506311300)) (node (lf 31338833174537) (lf 8412670146501176623132) (lf 31338833174537) (lf 31338833174537)) (node (lf 936859236700815496) (lf 9150548933142830039098) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16644866248) (lf 5534689831825006821388) (lf 16644866248) (lf 16644866248))) (node (node (lf 10805715081) (lf 116557292929076) (lf 828759094365454384) (lf 10805715081)) (node (lf 26941189365801) (lf 14630469672) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556937) (lf 8265123239698251857992) (lf 123709085556937) (lf 123709085556937)) (node (lf 8120901689) (lf 828739303156154380) (lf 8120901689) (lf 8120901689))) (node (node (lf 10330573028833030733832) (lf 1116998269764829248) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1414164371814629402) (lf 109955995058228) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288983) (lf 8486529217773582450784) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 828743701202665492) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 16644137080) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1035930175722176566) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 693629115311538184) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391829) (lf 891795195497594902) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 7231871359099246788634) (lf 1335431)) (node (lf 11208532131) (lf 8633850931400998748188) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1035940071326974006) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 738665111585325064) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 1144000076588236828) (lf 7305739405685070168100) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 9371981903129110954012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 112163071557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 6493929530858903093260) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 116557292929078) (lf 7674737348549831868472) (lf 1220629)) (node (lf 1387139475112869924) (lf 1144008871808237612) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 125358016593996) (lf 14430134467) (lf 14430134467)) (node (lf 991297) (lf 6125012668180596998164) (lf 991297) (lf 991297))) (node (node (lf 18143888236557) (lf 14227767307) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 1008916274136809524) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 5534653800828964536328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 6051252714582900473878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 855768597501820954) (lf 2483200005)) (node (lf 55528357404677) (lf 837755296490635292) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023044291) (lf 15301640246) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909249589412) (lf 7010555456314998652936) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1302673) (lf 123151745089547) (lf 7453277330577507614758) (lf 1302673)) (node (lf 95119232770189) (lf 123151745187880) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 139647305891894) (lf 8191291226307494019142) (lf 5838725143)) (node (lf 31339772813353) (lf 8043681230626878980140) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295793812) (lf 136353669906516) (lf 14295793812) (lf 14295793812)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 1144031961552699403) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019321196232862) (lf 981902372551442484) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105784551419033653416149022) (lf 6051198663690790535176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3178881) (lf 7305703374689027883040) (lf 319495)) (node (lf 88859811084653856798556166) (lf 8265006121918684200988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 8633941019886220738618) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 7453367386077380771848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 11543830572) (lf 7674737338654227218470) (lf 3288473613)) (node (lf 7449600047) (lf 1144019866924613672) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 9150503904843137646664) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 6789149493632830849036) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155863) (lf 1144016568389681163) (lf 5973155863) (lf 5973155863)) (node (lf 8120705081) (lf 8412724198492798189612) (lf 8120705081) (lf 8120705081)) (node (lf 135804116066455) (lf 128657222615126) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490073) (lf 747678907909849108) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 1144037459983581280) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 1144039658134208564) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699612319) (lf 6272568599774962565128) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195211) (lf 7674674279463350894614) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 900805696709787676) (lf 999887084515426336) (lf 1138699)) (node (lf 31339370061833) (lf 9150539909450900865052) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 123157785346106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 6124985642184786214924) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14027071633) (lf 119852807651339) (lf 882802289893998640) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 15301640232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322191048) (lf 9371927884122838220872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089087) (lf 891789697939456012) (lf 2089087) (lf 2089087))) (node (node (lf 32437539397651) (lf 963880280480464968) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 442420) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 126458870415456) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 1144050654123114616) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 900825483422728246) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 6789122469836043321352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539285) (lf 999881586957287446) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p30342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1e15a92858f561e6641e87989beb37d4807816d2089489e1c4820c9713489c5c45283837649e607880890592028a3d0c06524f11d9e04281cd06e21d9c0c147918f421e428e9c06503b2474a93fc08324fd11260348448a50307742f7527f830e1d9e3b38292a45b14742d84767a45a1d9a93ec0ff0a0149ee36487108fcb1f0c3f247878102037c157803b01291cb6008872d0f0d49e60ec8144a4ef076406b5213a4260a4a8a8c08d22a11d3e031804900ed02e63a780b8a3cb011403191e4a4eb01248b751938092464a939c10124e3135406b4073803e0064039477f8efe0262937c46d00ed28fe51f83991499474e8e98144a4db01940a391d3802e474a03ec04b00f91cde3e78736a4d7016c043873124a9493e033846b249d49a61f39248a4cf040493347df90b21f7a933c08d05c2035a24ac08f09291d2602d80b90e92215c39b8071000a216a932c5f90b85498e38185c68933023c24c4b09960a2c2434c8b0ca4c3116c274525d839a020c92e525f81860354183525d82120cc48fb525b8066026292cc0c30615495625e805b07ce495292bc05b24ab115421b474d8e9a02e2929c7e909d5494617686b28e9b1d3439d8070a49f197422347538ea602e2926c0bf2497034418352498cf6120a8eec7490171216e8ee825e9083216c42086c4958f0e5c563524780a604ba180c3c5060149162fd84ee8f8320dc3e05243817e034418551e78eae1d92394c0110172479c394479590261e523e5c8490f951f5e3e187d6a4830f44185523fa38e486a3bfc77f017148f602782bf24770884123474b8e9602e291cc37123d302e48f48182a46f03cc18152358e2e363a919c73b0e810a3e1b8828ea46316dc6be522f810a0a3a3d3c85b0f4d1ede42d87b6a45b20dc3c9522b80c6011c8e9521d80c64872914c0fd061548363f987c30e8d0b1604480f3058a4832397c72f0fe5489e091812714f51cb6409872c8f1b20f43c65225817e032c8fd480790b6201a911c46b0a01213e428884e8ea31d4405c47f790b61fda910c3110641487e1888376a43b03e48fd521b86220c7a8f9c0f123e5486626b80d6a3b302fc06291d8a42f0604907521580ca07940a2520f8622483a909c0b923ce1e42908c06301f611d403d478390921e0a39dc8490e7547de02e80b923ee050a907c31f237a0dda3dac85d0f691e9e3d3831e8e7f216439f51e18d8a478440c520d809e028a900c08500be087490082910f02482e42c8790a413017c90051f58386067c05c80970eff1d2442b873c8e631f5c397c0b90e621d4a393c77f0f0e1c9c39787370faa47d2903c74d017147d68fa80708fa721243e952058f0e204c3ea520389b617ba900c21d04bd47fe0db820ca2d701248b551fd812a0bf439f87a190b21e828fdc04700e501d60238074a3f3134406b475790921d5a8fbc75710921d323d1c72f0f4547d60038436a3e702240db91d88eab215c3aa426380ce098a8f8c8370ecd11962328426a3df08ec6a551ed87a608323b1c8590ec51f3e42b87cea3d702e48f4c76323cf21643a54195811606528f2c0ef00e5478e08581448eb31d6441b8784a3c3217441f4251811a09428bdc08f22f5477e3978786905b216c41651dd8f0e02e4397875084a30bac15042498492006412841998116044c0cc51db85fa02e43cf88570e91476602680a2a3af02fc06083be80f3018c03c51d5803600b41235155809645528e9c0f700e547460458198a39f1c5c5b843b989be18121dbc3b901a20eda8e6c4130a6d46f68de87b4845308a411586d2a397096c7e151c9830206928e3c84d238b216c3d351c381aa17b28e0d17f005d1ec642e87b0a37f096c87151bd90ba1e928ddc50d0a5d46e60a08336a36f0c3c12d83349087210c36251b58ede1fe642887f8900b201442e876c8ebf1ba438747338e661d7a8d9c06f0af637b239ac735100a166a8d8c80d102e1ef28d7c85d100946b6104860c90031fd442e8800a357048c19051a98ede1ea642887a8a34f143c2ce51a5845e0bb414f51a38dce15dc0a08550a3430bac14e519f883a12c2283c48d096113fe27f80c30a0d46762b7919b8a1614b28ccc017005610928cbc221057a0a728cac55b0aa604728c9c06301f201ca8c8c10f025d45661f89158a31f023c26c83f109314636085812ea317193c3695189825e00a412651878186034c107518580d2110c379844080eb018c07b8074a307110c8c0c64f0cb21b4a8bfc223044a1b4a2b1c6f30ac601a426c8442a2fb01a426c8440a2f7136c24c51798dd21bb42f2517796de0e14647517581ee0764106517389c6035a8b8c6c70d9a15928b7c0f722db018c0394215821604c2108c215017e084259dcb3b070a318a8b5c06308ea01da8b4c6e90df9459e301916589aa14128b1c6eb0df9458603180f900ed457e031847300ed457607e83dd0615456e17386b4a2b3023c26c84908ad315a43648562a2af15942b186f30bd1454e04783eb22a517a6269806908ca0fa422145e58bd2034c2f245eb83ba180c26a85eaa2ab018c07d847100e9454e25484d10921454617682a0a29f089c14e481b90b6206a8a6c47b0b41452e27a84fd01ad452608d81928aeb15d469885711a9d15d62ba85811a51451e28c851b005d451618b839306e909ae11382e904d50d1612d83450501) (ReplayFast.packedGroup 6 0x184c31952b780ae4ada969c49f093a3a2292dc36b0dda496c0ed92d2a7133a440ae8e76a70f053c0b38fd6a70b37846e281531c914e0e0348568a7031384386537f81fe03c4747537d8b2e11f29bdc45f08b63fca76ec2cf05a23b729bcc0530269496e0ed83b524b603041095377839604240c15375811a0bac06b525b876a0edc179925a8f230b3c17e8791245d4dce167821b05520a429b8c1df0226051a9b7c4df088d4d6e26c935a861b07841bf82eb07690c1618680c106094db6271915a865743341958fc2a6d71844317456d8a1615b42975369903618ba9b3c51d0b5904e60868190826704e400b8132a6cb104c29f53638a2e47329b0c5170a6d4d7e1769196a6bb03d4281535b87e2110a216c7a92441108e211801b08594d6607a80a6a6af1ebc18f53558a2e14e29a9c7f7103618b435f852c8b4716f42d153518a2e14f29a7c5150a754d3620c853ea697145429c5349883a18fa9a3d1bd24414d1630c868ca68712342d55341831616b299fc083010e4c94286933d90121fe4297533b8f921faa99cc3fb0c594cde30e861b005d4cd628b85aa8403081c10080d6a667143c2d1533185e61ac2997c12903514cb63da876ca6570c441bc532984420a7a993c6130d054c9628685a0a6471bc438a400b80be1f543e991df240e002c12f5321811203c406b531f863a4c7600b8246a637014405243a986e20ea224ac49509320fac25c531980a6093298bd2fd1f394c5639f87d08e6f10dc39b8070a4e3077407f9270a627187c34650ffa1fe440c22e90faa1ff114422b90fea623077c0898190a61f169c8a4530d8de21c3a985c0f922bf012c8af530983be0512983c63d0a7210aa982c51d0b9216aa981c10d03ae06b40c8530187d2156c95952ff81c200f42518098a5fb06440ca811b0b554bee18380d50a014bb607c92eca5f307641ea8212a51304041eb830a8cc3189c944465f8cbe198436952f78ba618121fac3f507e61b4a97ac1b9041948e604282d92471484e04282d906e2484a979c2e507a24b9a978c3ed08494bbe2698442a5db11d403d52eb8a2a14da974c2e70e1d4b9e080830aa5cb137c22452e388ce110a970c4c10fb94b7e0118144a5bb03cc18552db805204ba96cc6f10ba61c4296bc1e702894b56352870ca5a70e1c10652d1a42a005c8b652cf83ca0b941e883b4a59b0b9c183527780ca49da965c0d104194b260808500a58f0f54961c0fd25854b162ca8186a5870b9418552c185ca07a4939517383d245ca359c6b50d66187c34952bf8a2a473295ec5ff09d14aee1f18434a573042c0a3528d83ca019494652b787da10a28b9c2f322e54ad630c8692a567137c22052b18c721b4a957c31106e94ab62518096a55703ec8b652a989a61102953c46708814a960168426a4a71f7492952a385e61ad2950c3bf07060ef294fc1bd01454a5694a83b4a53b0fa4224529b8e7601c294cc3e908854a5e39587a4a52b0bcc38652938de21c32112c247044a1a4a941c3e908ce10a2937c7e909d149ae0279282a4d318f421447358e6a1e92931c46723050fbe07a84af014d0fb61f783ed0da549860e787dca4bb1bc492dc5d30e19495e3d887a4a493011c8b6524585a209b48fac0df00760abc8fa520588da1d3a900c04922d947f60dd80a2a3f7481421b51f5810247f23bfc0810efd216e02f885aa3bb03748fa518380d2460a8c4c4c524d51c9e03087268ac7158c2b2476785b21d9a147c085051d217e073926090bb1304922430185a60c0242cc0872491215e043926890a3133c931484985b64972423c05323112116034926e908712fc92b483d8102496a41dc2d7240120e6029824680e3016c03841838106060a12ec05f04b902660408098852302141484185810606120c3c083030d10de0308436812b020404a447f810e11fa21ac061086910ee030843a8873018421c426180be098212fc05f04bd050e02e814288fb021c23e4481810e120204bc081012d026e040809a852702141494483810e120a41bc06523f5209e4288842902f21444134011909200423eec85723b91c9642b87248f8b215c3ee47bf8f8a1efa3d7c7c50f5d1e763e2879c8f1f1f143c747738f8a1dca3b0c7c50ec1203640b880c8ffb205c3fe4771902e1dc2418c83d106120a641e88288fcf20f43f347db907a1f6a40ec83d10391cae42e872a90572174415482390ba208a3e1c7c3107520563e188148fe71f0c3f947cd8f861f32409c8131071204641b88108ef320dc3bc47c990b21f223bec8590ef91c8e42f87228d8b211c362483f908a1b12395c83f0d89004639580108e4b1c94008524f89a6493a948c6ed0df9469604691a4a34302348d0528f80a646428cbc08d232d459e07f91668923023c24840ab811202aa053c089014d124e0478492892f023c24b426780ce099a132c06704c909a60338268854b0234152429d811a0a7214fc08d053d0a8604682a0a29f02348a742a3811a0a8a221c069088505160328144829701940a5407b80c601ea052c0890149028e04480a281530224054414980ca05220a3c065028d01de0318076a293022c8a441938116064a0c8c08b0321065e0458196888b01a4222444780d2111a220c069088145f61f8917ca2d703ec8b5426b80ce09aa946c2f324314a2e0ec91e380ca478a944c625005d)) (q (ReplayFast.packedGroup 6 0x1ca249fc181127340ec7ce832d2045249e063802504c524962a0886511f31bf406480c5011e022c36486e90bda16ca439c2251272219496f80c9018a023c013808b071621cc47c859503024a4449286fd0dd61ba4224893f0bde16f498b904b0a92410a47cc865011e022c49385b111c71b2437e4225926a2194471822511f1252628a85d30de21592112c38b113222ec4a78949011e022400a808d0116272c48889ef03020d0c1128eb1055a40524a4c08d011625224a7c08d01160a344a4c911068640940c089ca91f3238c1c588991342276438b886525be023c04588f9260a223c2d785b11382246e2da85090aa123e638b88f91236273c4c88181129123e6046808b11f2272c4f78181051a40941a588c89237031c0478089011a0094045898f1396024c0c08eaf12360a3413289ef12971a843484949818e0224012808b0126098c48d492d89ee183247cc08f011a4ad40448027002a23e2490c6970e25246e7588e97065a3ab241fc83f0ffa14b2484c6b50d2924067998f23033e3a1247ed3bb0f5923e625b84b509ee10a247ac62f11df20743d548ed861e46aa45bc30f064122b6796819f1cf9229e2c486f890cb21941b4489184724f02447c08f011617342d7486587162192442c47b0b3521fe2c191ba90cb031c012826325be22dc456886510fe048c476487f802a02ec8b688bb0116048c47788a71202060443f8153029e37da43fc08b1f32375c12d806f121219ac47a48658046005409780c7004a098c05d916d10e621bc432934b110a05048d9887f269a19ac447824d112208ec12d8fac915b22dc0118015025e009418e833b25be0324013808d011622b4439887b10de0c5c19087a50f6223e444285150dda4d3c931856691f30c5c9de48bb811e022c9e548ad923622dc0118015025e031c0128263017645b496f8089011622ec456934b129605047868db91e0e09d41ee8f109177246c45b8023002a04bc063802504c602ec8b692df018a0224046808b11f223f41078f351e363cc40c09355117523f648d88b700460054097935511f9246e45b8023002a04bc05d916d06764b7c044808d0116246c47688f906220c843d68771125a2544490492d82b224869aa81a50302249a45bc023002a04bc05d916d06764b7c044808d0116220c45b891b10e623b4490831106421eb43b887fd11f225249ee93db124a023c2868927260a4f5c496494990e6031405d808f011607ac10781a50302249c98285b1124a14249ec48f99e1e3c1c1e98f149107220c092812311f1220e4378127110522de4a78023002a04bc063802504c60cec96f80c50176023c046808b1292220c47c831706421e943d888b7041e23f49828995277b1b9c0a08f0f066d22de45b80bb002a45b4044808b1e0e3cc479ac15912a305546e9494f8046005409780c7004a098c05d916d06764b7c062808d0116253c43d886f10ca0c5c19087a50f5a1ec43fe89511e623cd46e08db9066205040ac8dc9110a14bc1df850d277e222a79ac31702aa05b478783370d7614ba798cf2f1b7a3c2419882751e6a0f447984951862e0cec43783210f5a1ccc0118015025e02ec8b6808d011607ac1e993e127be4f8a4a7c023002a04bc063802504c602ec8b6833b25be4ef447788ad061e0c843d687330ffa25444a781eb07ba0f4c9f093df1e1a09d478853dfa7be05741988f5ea7c305cc6e483311b81253e047808901163c1c0a0894b260a253c28693dd8a5e05640ae8dbc92a3031405d8951041e4f5a9dec023002a04bc05d916d25be0314044808b27ba23f41078f07277a06049eb89c4a77b022c6dd815d27793c1e7838e77033e3c2247ed2df0676031c012826311fa02ec00a916d0192009c9f092d924ba174c1e985690c1619549f2c46b08854f8696f80c7018a023404583bf27c24f8e7878f14a7c3022c9ef833127c24f0a9efcdc902ba3df247ec317011a022c47e83210f4a4f7c7878141066226ac9f0c1811e3d3c3e78783711e0d23f6045890111fa06040a08f06a7bf0c5c3d887b506ee06044d591b98dce46e29eec023002a04bc06380bb22da0cec96f80c5011e022c91685af0b6216d428493dd0b9a0efc18b855111fa270419083a30f5a3c546e487fd02ba14ba9eec023002a04bc06280bb041e4f5c2a889b0a7b7142c9ecc5730a5d4f5e2c193d583ea3cf22a8c6e7028215cc0928551100214ba9e9c613051a11ec34153d18a5e4f3e19093cd8f5e1ffa9e5c5170b614b7e06292dea79316d4388464d8c9a1b4a3ddc28d06f219fc41887baa78f207431653c584724daa9e1c9cf0746249a9e0c6130c5d4efe047808b0a3a176c2d949d98e3a276277dcf7d03423bea9dec08901163cac80981a31d794eee3fe852ea773174c303522d811e022c91653b7a4ae0cda75dc1a3033a3aea9dacef7033e41aa9d9c1a11da5256638f8958a76308b411786d2a75f02141678750a75b4d641c680a4a75717b405f8502a5c70fa497153a98c8a10e29d3d36709314e9604384c70fb94e8e06f80e91b4517162f985c4a0eb4e8c2f985ff20e94e8e89c85fb20e54e8607e939f83b6035a9cec3dd06094e6e07e939983ba035a9cbc4e1088d4e5617082b92727088414e437386e621029c8c7171b294e3e38b8d12a71b4e346cd871b19a54e3638b871f19a94e0e0329382a717) (ReplayFast.packedGroup 6 0x934033806500c622e447d89b304764d5e706815d1f5924167348e71120a274c94d89830cd6444c98b4983930626b42c6897e930715dc2bd8982a53701a403291438a2a159a4e9c9d30cd644fe89f85870b06260a89fc9970b1a25f24e9d01b13a6160c4ccc99904b6247a4e9c92904b6274a80dc8bd0b0622ca738c0cf01961bb494d4905819e02f403280630026007c4828ded1cde39c4825901b1c9209b470f824d1ffb19b42824e7180ca018c034801d00261bb42b38515026a374c1c58880920b3f8c0348065003a004c4828ffb1ce21bb42b38515026a053c7c74e7180ca3fec8258275220e0f740aa907c920b3f8c73480cf019601944828e710bce406c7eb8275117222f445488a3100222cc28b853708de3fc2738c06900ca007400986ed0ace145409a8f1900ca05847d583dd270e09d445181271165241606780bd0a0a033c06580bd003a004c00f866d049a140c0a781551ce24afc09a8f3d1e9e083c48282711f8b0e344504e71a096406c13a8271213139a6034806700ca004c00f85691ce2396c7348fff21ca412c13890b1049a19b47fe4e6980ce01947348fc51ce2396c889866b1ff9444e2bb892913a6096c45e4e699ce2057472dc06900ca018c7398def0a9239a2705c06500c637bc49181591cb60f4c7054e7180ca01a42b4911300ca019c0318e7121ca38cc0ae8fc49ce30194034856911723f8c37487111ce2450c06680bd04ea0c2c032913ea2870194034856907a222e413a913fa21205747ec4e7180ca01a42b480631ce23fc433593169ffb01940348569019e02f428291431ffa44fc22b854912fd4c5e4da892304b622e2931c0cf01964c5a7f1c0cf01960194931935726be057498b8fe2a6bf4d5c06780cb262e44b29abd263019e032c032815b02e23ffc98bc6fd25224a6e37485eca4c7033c065806500c61bf494886e90bda39cc72a815f1bdd48b6916806500c638246ffcdd902be37fa916c06500c648b472981591bc548b6032806302de055c6f651ab819602f48d1c2130716083a72dc06500c637bc1988e5a915f22f40fd88aea22726f438c89aca1af47141904963930607ec4b150d5824e48843d687fd27b542e69e69220a09722e40a088a8a08709d41389090930b247412d8984a07740ec1a08349114540ee454835511d1409e13a90f2a04b004c00f824ca04722f439088ae9fe3033c05e85049003142c7f888012345406e06680bd202b0e241834ff1824e15b27f5d16d1fd300641314fc985a2216a393c72704bd3e761528385053d3e661f1844f08693cd610c8f3385ba097a798c53702693c8e274929b0fd927be02289ee804f006c0108027005a3c6e8a3853a9e1f13842214f0787d612422d3c5a723a13a9611482629d43165c0c34143839604240a14e9780ba074c3a84a7787f21b4a4f8c0bd01760fac02a802e93df03bc03b49df86b60d4456149d98842014c31f49cf836604e24dbc20b136d271e26e868507f2124a4a4d34b27724a2c4a449c584021822405c8311015270641587a4926b1b6436d86dd0d7a1ae438e871f126a20cc3df8c39185a4b642e98391138230341d58c3317f24d9c0bc83769383303496c925d07220eac6228bf90d420dd41bb8c49051a0604595838d148d24d649a8c3893630a341c18c7e926b30b496c925d0ba61a5c17989b1181a0ebc622893512661aa435080d71892082c33e847b184226de27d86089363497434b8c4518661a849828c4908f219f24d5c7af10aa1be247bc8f70246049c53b48f7946a04945da488191ee21ac093888091ef049409188f6920b26ac4608237120926ae11e82391145269e7a58f4f0a923c2a4d0c065028e008c06b499b8b3a265640281a693231bbc3864957808e01e249cc4010a661fec3ff881d0f5e18cc3608322924f1aec35e93d0924b14742d5935b0ad5246e11d83230f561eb440e87fd0c5e1afc29749098c324ad49af868c91cf123425b48dd8c320a5c34748db805e451c29c812b0419227e02880aa9133184c3178893a6ae2082439c0db00661dfa112c95710ca21cc44c8225124e224c37e890911ba19e496f80c9018e031437586e911b61adc1df88e70d320e8c7f59115065a435a449c865124e0e2c96f80c7018a023448d899511260a3437e86e9077e227c1d1892492372194493929125be032406380c50116246c2ca81810dfa1ba448483bf0bde24e44c8828d136e16f44f84991811a022c812901b0652409a4c7c08f011212d248dc8651322263c146891b132b1bf4484c0c9018e023c04686c70dd61ba4484491ba522023c04589c7136e22ec2d785b11236266a4c8c3a3132a2644948808f0116223c2d785b11382246c4d34995917626468b493c2931f249c96f80c7018a02344929169077d24fe09293da924b42e47e4832d21d5089611289f6913308944fb838b113123e611c8634913322644c7892510ca249c43992df11f24a4406480c5011626ac2f3893e91f3219491688f8931f023c04585b50b5e249443286fd0dda1ba44d589b10b722702492c38b124925464a88ea5093a3a824a8c49f09423fc2492c54110e6219496f80c9018e0314012808b124a179c4a886eb0dd209941df898f127226441d193c30302227a4c8d1131fd20cb486a498f931e27142dd89ce931f16dc2de89de92a3219437e494f87ce))) (q (q (ReplayFast.packedGroup 6 0xf5c4e78e3f1c86388c7248dfd1bc239146d58df30a92131406e88488e8b0f041c488d100c64e8c0668065003e0a7443088df12a61d144e9cddb27b2387a3a2c06700ca018c01d80990e8a1e8c17e826d13a638c24a9c06700c60b441678e2091bf018c9d1806900ce019402c8db11b4636946d98da71b3e3b740e2826d098a476a468c0cd00c6007c153829d1c6636941548da888c722f400e801308c60e1c0974463917a112c39b8e0b095212bc46f8737117a382c2e980cd25ce007c94d83fb0c0613940318953119e0a742318e331c71233e00e80130fb70e3409744639372234446792210f5615ec3ed84629c7301940318db71b4605646cf4e3385560abc70749ed8d421c3a4a9c06500c639246fe81591bc1237e06589cf019e237c29a841d0b6217bc934913f0cdd237e0668021003a004c00f8429026e0e3414e92b511be033406583bb00c627b44a989f912e20a341cb8e389c17018c72a80631ce6396c9c180671c66032c05e86071c164bd2735c0cd017a0c2a6dace6b094236d28eec44b0ce9437e38f89da8e6f1cdc4ea4eff819602f4034820f0426066c0db83c1248a3bfa811c06900ce438481190de9fc742ac22f90a89bab3e1c22f8f88917b018c03488bd1b9a019478b815d1f1122f66ea873708963f8c7f8845108aa3e0c45e8f4d201b18f481248bd80ce3d7413888bc9fc7375422b84551f263e3c03286031e32055479e4dd580c6371c6ea93ef201a22bc6e98453089e49046e88fe31b9540369f780631baa1cdc0318dc727e2114c2278dd11b9649047f1859113b53f8e031844b00b2008400985c926964fb48a9900d084a36f46e78dbf093612bc7f18087098a36748ee8dbaa7e3018c6e953ef80c6375422593ef1306374a9f7c06300ca36e49f68dbd02b2374a920c06300ce370406680bd05b60b446e492411b894fb630193eb9ba6114c6e853e988963fc239bc5f10e6d4f9e1c5812ea7c71eac3c68282a3bb00ec8ee53d78d9a1b1c2b3535f8cee19d430b863e9e07019c87182d104e201947fd80cb017a055483e820f0426066c0db83c123ea3c0a94dc63d263127f638c89fca4d31bcc94d5263a38a0c9a806c021002649a2767d263201a068476752638346067475b5141891a1a3239bc8af0e6d44c61e98212a2270f9c23e4fe3819600740c98f7f870e47426f8c71d0e4225da6d0c23b243526664cc8dbd1b3a067c6dd49999332368c0d08df09333068c0ce8da0930b08f431a47378e3a27ca002c00f000a1cda482c45508b63dfa481cdcd089a372a459c999116522be4638985115e240c482806700ca018c00e8013228224747f191310df64f5c9df8fc307a6053c0a093df222625fa8a0c66d2263231c4c288af120a019c009801f1fc6093489893bf21160f7413d90c0a26309c413a935f07ba4262825c1270a65261646380cb017a084c4578905019a02f4032830b277e09d47eb896382aa418a457c903120a033406580bd00ce018c009801f1ce638c49318e71130a084c70489630cda0c2c724824d1c3e09b4457498580ca018c6f6801d0026261482588a3253604d445981271ba5261603380631c6201946f68013003e26141268e1f04da39241e88e59066223a411d892e9207018c482890300ce004c00f914124c64f9c8988e31118e4f5c1268e1f04da0f5c724513180d2019c032845527c63fdc87083d3226201bc19888a8a7cf032c05e821327c6032c05e821300c638244ea81fb12e1450603480631ce611548a053e380d2019422a8ff727c3055483c5113a53604d24e9cddd02b237ea494c06700ca05740b68fa0920b241437d8fe2920b241449489d30cd6444c89f9316a7bb38440ae8fb0a7b305646fc53d78cce24cc12d89e4a52f15247d650bd80d2019c0318e2b210f421c13d90bca27f1bb494d502380d2019c031845308be38aa7fed297063d2616333866d13093ea612d89069cd309b41388e4893a3224c9b5490593064a6c89f49038196241405e821300ca018c48189d11cd23ea40ac8ffd1bd53ea673480631ffa381a734c06502ba05b47fe8fa893a327447348ffd20f939a603281551ffa3fea4e8c0631ffa39ba481c905019602f41098e691ce203340318013003e093448189d126be408c7378e09115e09b49738e48a04709c4811535f80ca018c80dcfb51c3e055482949d19ce2032c05e82131206004c00f824d019a0194031801d203627449af813506164f0c9e5cdbf02a6376a9e1c27502ce3d0a9afce71019e033406580bd00c64a6c2f389830a2e47341858503212e09d470e501b917a406c2bb929b1171274606680bd00ca018c00e801304e209b44e8813506164d5e6f081531b89274673880cf019a032c05e80632536179c4c18517239a0c2c2818e469207004c00f824d003a4efc9dd9357026a4a6c9af8577117a240c11d89d0a77f019c03280631c624ef67e1815520b124167348e711fc6019c0328063003a004c00f8905125238c48718fc31ffa0934845814f02aa3d7c82c813507ba4a6c860827b20953ff606780bd1ff924a600e801312524a6c09a93bb80ce019403193bb1bba059c78653bb80ce018c0ae81531b814d5e033806500c64d5a9c3c30f047618449b586e523c124a64c1866d26be004c00f824d00ce01942bb8929117a240c4e8814104763eb29afc013003e) (ReplayFast.packedGroup 6 0x215e262885690a307544284def897a37ba8a7c1e30e89260e01c8982a23f07640a3510782264c22881c0f925a120f606d883ca1bf19144f3411b83c6046a2c5c2eb0b1542f60f1930ea12b1a1c8d2508785d2453a838c6450009408e0c585aea02b020c042932aa01b138c17680d69c8b391470d82752129391613682711c893fd61048608843f087c1314fed824e4f6a7f1c23b0c5d3f261d5870e9f8b0b8c1344f3384723c0e141936b10361e2a77fc029002e093277dc10b002e00ac9a584289dbb03c48fe4e6d843e099a72dc3d324b5395607a80a88e4f137417686890d61001600287269c771bc428e85db0ac138e62ed93669c67014c09b45a79df640fa082c1052766404a0b4c1691b71046e08d85a69c43086416d825c842b011c10a4e0b8a2e16b2701c1e3027137ce07084c30efd0fb636983ed0c47188c0174def87ca127423e4a358caa3c3a4cbd08704ea265a504c1d901e247fa500c62509161a32357c6af1402284411d8a1a940308dc11c8a348d5f2804504823d14051ab635680d50d5d37ae02880a29bd3374c0ad8f189bcf1164251803d01c212fc1f18de71f321f443e987c90fda10142c184e89bcf1164251803d01c215cc2bb8405267613a26e6c0830212072c3944d338ae615dc2be8d32935b020c0308545039e1cc47cc496387c612fc251803d25fe1dfc3a0813f0fa610d2184c07b00f2030c00d844080b31914799402180ca112c18489630042016422b84551ff63fc4032802112c60c246e6805908ae11547fd89ad1ffe180c6d3c1611f5526b62da860700b2115c03284551ff611447f985b51b62019c7e18da71fae09d44d68ea7019602f48068fb5055e3f14106405980ca018c08f80671bda3774229844f1bd6379c6d38de100b237a49c18def0a8a40346ed826d117137a603280631bda180c6eac1631bb1276e286852c8fb708643ed47458b52064a2c5c37b232d15fe9178795275d04160d1819d1d790086184814f0041016602c8dd480430c240a9802080b301a40328569269616d4457858b0afe16144ed402180c637344b18309023e032c05e814d1c120084731844d1cde0f6410986030a7e4e0c739854f1326049c47d402186123734031814d1c120f64225896300c60c2408f8dcd029a38240108e6f019602f4106819b097e018c08280cd0196016400f81bb03620e341c38db71bee0a7407081cb1c7648e41da8e588043018c06580bd004239b48d58603270639cc6d8854f041a06c43a28df69b9b0c240318dcd029e054c7294dcd92c601940318de308ae3f824d6c0bd002612bc9d649638612258c0a789ac8043008400984a922a64d5421249ad80d201940b38ff693470e24051496da1be25b24cbc2712125260e0d180dd012d162e4cb858b1345258e184806300d201946f481531ccd254e366853c8eb70abc04c472f902a1d6a276c72f09d922f60d8820c90c71ffc3d783268e8b16bc2cb89a888c71b44365856a86130c242da938300ce0194031801f117a254c3a289631b9a26b426589831c9239bc6f68e3101da0b44226854f1cc6218c94d8e971c3e477c10c826d04ba0cc472c8605019602f48988462930716d49c1844b0c0a260a4d6c06900c616d49c180651cca399c6f485f30a8e18144d64dcd8b6a4e0c03480651b9a408c6f9845f1fea44042a38e029be701a481185b500ca007c89e91031fee116c89a929b1fc6181477f93e09b9b16d400f845108ae115489b9107253642bc3028f0292a70c242da80651b9a4fa470584571be6254c78c4df38612382c2a788bd1b9a4fa422b8e210b6a4e0c6f98e031edd38862da806712a63d7a705c30927d216d403480651c16254c78b4e0b861237349f485b500d205744a98f889c0709d445c4dcda7d237341848df38b6a254a6e6c3090b6a4e0c034806500c637346dc854f1371375622589829b630f643034da7819a02f480a92e692c701a44b18dd508ae11547c7496380d2018c9f58dcc917b0c2445e874507ae39aa45ec5b50896033c06680bd0a0a181c1ed92e68e8b01a43a288bd08ae237e22a9128917b4484424c45f223d118e2da938300ca018c7048e6f1bda17ec2a789ac861322f423180cd017a007400988cf27ce0c22231c8bd08c6237c22b845100ca2344424907302aa3fca450c21d10b5212645e846311be115c0338065003e258c7eb8fc3253609d47da88cf10923a9c15788a092c722f423188df08ae23444b188bd08c6237c22b88d1277e118c13a88c69b4708f419389cf91de18d246fc8bd0e6e273c46f4d9f85ae48224e7c46300ca01a44e78ff70e6e22f44a9860327c1273e231845d0e6e22f44a9860300d2273c838806900ca05547f649cf917a118c00f929b139e231c17a82752179273e00e801327ce01a40328e6b02ba3f4a4a9c8d10c0d118e39b88bd08c6237e30688d1803a004c0dc812e8e8b01a40318e4f1ca6114c7284463917a1cdc7058603245a118c3a24861870a06423a2c0bd0896033c28044638e6e22f470584630e89212605e8013253d1d163a2884900c6387c0338e31019a4a24724826d118d2126301806900ca018c4248de902b23812424c06500c6113c6f381591c051f6e1368fc88e8b0074009801f0fb620e2231c4af0952126c39b88bd1c16180c065806900ce0194031801f2536118c1c187450796)) (q (ReplayFast.packedGroup 6 0xd4e1a98cc506ae2b621aecbd7157e0d745c95507843a484a6c0cafd04b636025c2c5250b592dd65ba83a317092b766968adca9171bd4a054d2d86b2522a675cceb0b0e541a675cd2d0af633aaa83c57319e954165e38579174933ce6b185791a2533a667485870ae633ca242c4850969540e69f85731ac1121624a848522f532862c4857d0e3e3282674cd2b0af633a2a80c9cf063d53fe2b392d70ac153f649a86f8a9f71b5c36d8d62a9f31b5c36e8c4ca9ef1bd433b54f58b6217ba5f5c71b17d50ef606080bf077953ce11e823b156153c61f48444a9df0b941de54ed861e52eaa75c84d0df153a638f8b38a9cf1c7c65354e59a261c6c64c54e387564b62a70cb6f047a2f9aa6fc3632521537618793d0a9b71f7c3f554d9818617baa6bc71b1ae55356286850f1a55519627d84f301ad224ea32834d16f9188e449862e8c431bcc36986210c45534e206853ca9a300b412546c38d86167256ecadd13be2e5aa67d20d09d153362f0870c8aff0b3c2bf4ffd861e0d0c7fe54cb9af21c646c754c9a79a14c2a4bd4970f49514611e9450a98f0c3c1a09444a7a3049c2c393d0a98b02e440885be9273049c49c54c3823e4d2aa52c30f06825292a60c01109921f8423e5451a8a22c7aa5fc14f1fad52061a89480a97b184c33f54bb847a2262799c25b1e6552e68e2875ca96f096c32354b58ebe138c93454b389b6179a27cc4dd14ee1262278c4f109f1202e405867ca96300b429354af847a5122a56c6e928f952ae1fa8448a953500431a54a7861e14349e854a5824e0c82a51c58d0aee3382a50c5870ae633baa4fc0c30bd92e7e2c38b9ea93b0354176930d0bce1c4aa4dc11702915266377870ea92f46bc2ce5455861e08dca2a5445824e5112a4ac4db0925524e38e8bd490ff049c43f54918de251daa47c50d0b39523600c802d0849522e1a68ab506ba2dd2a44d28b22ad0d4e1a9834f15f923ce01088f2a90f3f84729814f1eed2b761ac835115b9521638e8912a907136c26e943e97971b7436d8b7a977f2efc5e885b717952efe2dd85b9177d0c6e06185e686330c6418d802ea9030d041aa8ac895bb2b746075419a83212daa3fc4b701ea1412a3ec3630df951ee271870ea8f303542f3547787561c42a3ac3eb092551ce11b831ea8e308cc193546fa2fe091a1f6c02f06320fb2449c6bd11254eae09193aaa8db07d40d24d458b723512a1bc23d286d51ae015801b025d51a607980a2a8cf01bc0bb546586860d5c5654d4b8b7a352aa31c5170a6e4d541f5946180aa109aa2fc7211525511e37986d2a717511c9c5545d91ea0c9aa2dc51700ae014c29e4ae7846e2b9a6a4c50b1a91516638e871f197d515e38e8d7ca8ab0cfc18f535388064d4aa29c0f101453fae07c8fea9273161c49c53cfa79e14caa28c23b1565513e38d8a2a8767100c316418d831a0ecc93d85aca89b1eac40e936aa8970c3c372872a92fb00844be5449861e0c7aa23c8ef064d23f647e88b6a88b4f3c7f654438ffe1d840ba54418de610f42b0543f8dd21c32a1ec30f067a0c7aa1dc04f015550e61878343063d29de1fb8a76a86f08ec5564d919b221c646bd542f866a495c45b53eda85e1c7c9f65433903e20843d787fd28660c92a1ac4d10c0950ce3618530a86303d40524add867e2b72a17caa50e36299aa16d1c5275550ae34b83910e25063e292818f0b5950a611d936aa75304a49d4519b8806466aa13c3f109b2124aa12c7210e3225eaa11d32f28434cb480a4805900a4c92a0fc4a909a214dc28c85170931507637886d2a8371bcc33254198932134425c541781a60ef26a2c5bb1a895056086812ea8274c0c303541193f227542dd89b8a36346c41bc540f9a621c7469f540d9a821c5c69f52d1a81a1c6c968540d99561c7c6a14d87a81a361c38b8d849b0f361ca06c7190e3a366aa05d40b0e3e1c846c2540b99a61c746615241a8161c7c920540b97d61c6c5cb540983c20eeaa03c02b003604d2a02c01b049913e627c80d68a3f147c01743f987f21262a01c6f30ac14abe8de92aea8031ff440f53ff89ba0bb4152802d09314ff642691c50fee0c849fdc6c30a5d4fe63098fe2a7ef1a6468453f5828246ca9f9c69917c14fc6017831b27df148436953ed8e2e29a29f5c0ed24a52016402932ea7d31c6c38f8c92a7c34cac8de921aa7b71c6c5c74683904e20bc34152f9a7b61c8497c53db99aa1c6466153d9972a1c845ea53b389ee1812668ccd10e42360a9d7c4150c7d4eb619e88b6a7570d0c45b53a98f5e22da7bdc41f1ef3091431f4f739ee63dec3818f78885b0cec21653a3954204a469f53a18f520c826cccd990e2e365a99dc9f90e2e27ca987cbe90e362e52984c1d701ad4c1e38b8be8a5f3361c38d8cc2a28b1edc8a252f590c614ca968c71719514ab611382e905494a7e5f4871717cd4a2606080bf054a00a40c852698dd21c4292dcf3d1f1e17ec7c952418e2e2e62791c0e71e4548e602b9306a45b073491c5213839a484a4d6c4cb1359482607b807aa3ff13549d545c5898217121d4c2d9075146260739188a3fb03f497c475b80761d6a821c27720853fae1718fea9d43073c75049df86be277a8edc4cd275146ae07092aca34b0b949d045518a1615422d1c50f0b450a3e16c828e90bb03ac42e430181d20c0242cc4c910b1) (ReplayFast.packedGroup 6 0x4d2c0f385390a36051a17ec2ab059e0bf2127c63d049d561e9d891a0ab0b19443695583884e00ac097558185b61f72abdc1eb2af6181c02a819b2ad60e0c701819f033655fe097810b1baf55fc0b681591bad55fe6fb81551f3555eeabd8538aafb02fc0698500aaf707acab581a3033e066c30390bd1b7605b4795557989a251d2abbc2491b7d55b600b956c86ef0c5c1bb557583c60642ab9c1e7029555c602b802f0822093aab7c08501063aba31dc63b049d1e4610d82a90f2155b60158426aad707ac3e6d1550c190ba63e68746844f089c1748262aad33ea4134811701a20512ab3c6eb0dda559613480d10295558e0238134aac313641f884488017002c21b800d001e216aaafc5150ac95576aae8cc703ea29a2aaec1fb03e62a528adc2e724b2456a95ec4532579556e1f59494aab3133c34f5553891a16c2a42c5cd0b594f260858148a6bb0bc413452f383ca052a86bc12721ad49462e594350b5547e609488b68c471ae431151e9861e0d0ca22424f80ae093a7e6c4db09213aa67e682ad1d513b9e02b8ee6895712ac9ae40038106000400191e8a29f075c04580ff23f144c60eb8190835f06bc0eb8191003a4c827f8c0ed09d51d3602d874c9f5308a41334fa78cba4b8a738c449005a099a4fec4cb1f3127ae25f85491f3126f604682e901ad26ee26283e708690a86150829d045e1a324b3c113229d248e1f1844f0a561012465c68924a1226e07a84d10956029400d84908fb31864347454b8fee1f62065d03b13aa152c065871d1375032e4ea88cb1246152c47d802112fe22bc2fa85b50e2201940318013003e45a433680cb136622e4126823b20351cde0aa8fb48a97248c46589d500d2019439b89bd061e226c45791690b6a1c440658967019622bc4ea89770bf605041c888af0dce01a4033806500c63fdc6f68fc3066e3fec2a587b31fe24bcc420866b1fae190c13a88c28197032c05e913093d30cc488849bd8e6e2754033806511e615dc0a08fc3290a19ac7d488a2935325b49104979916e25b69e6856c9137275444d948492770e449e4493781ca01c244dc73712da55640a0838b11351cde49b85b50e6d24de491893713aa15dc465893b13aa032c05e85fd0e2244c44bbc06900ca3eac2a79078926f22bcaac89369247248c4fc49678a8e15142fb8fa692471c644ea48cb91962754aac8721124524ee03480652242153c7f0492393aa25dc45786e90dda25e42dd896692274454322910c9197275438e88ca919b1a2424948cbaab62754465891311f622bc37485bb1229232eaad89d500d2019c03288cb115e1ba43758e71124624ec2dd89e913d6233412d95531f8524ee36489bd0b7226a449d85ac93d301a403385bb0a9e151c4f588cd04b64382465d55d2ab6019c03289bb06d2232c7dd8141126d232e46589d5126e096c4f486ef13f9226e4ea80cb017a019400e8013113604bc10781f502463c22aaed55b2aba2754aaf8923067e22e42dd88ccaabf22bc4fe555d8dd224dc19f88ca9277032c00e838307160642491c9230b7624eaaadc6f10dda55644fe89d4aab31c744ea555786221caaaaace250c8a393aaa9c5451f7d38864a9863e9be310649b0472d84321cb471043a9839a0ea24b6cdf112d94ffe34493fe8eb7037c3ad55518216447a4b1c05d12c54f7e0a793dea78709c49e1554f857a465c6f4824f05da4d128fdc64523f60162aa6c9ab2441552e374870d05e649a2355c6ef0d561c3aaa4c4332241551e0949220884b01542125545a39246a49105543841654f2aa0c4870b5546d628681250a5e46d48e4553f85ce4e6aa9ec3af075a035aa9dc5cd0c1154e60a89486aa6f014402a81beaa6b1a3c8438664aa67022404784b6823b1b24365811c8eaf1d943ab8142814f03bc053553183d20eeaa97c055026943f687e8cd6956f430c1388e4a93bf277c55b5521851a0ac29f7c5c921d206c430350e98b924d9a873c36d2121423e2e48606a11b10440134eeb8de64fba771d0e7211a0abc7714ee7811e548276cced921d23bac15690989db33b6415482af1dcd3b6676c82ab211d2e1626a85ec97070e4c5c1418983122e12a96c2e105ce1a3aa95c2e1053954a61468374aa4f012c03c5525a1de3bbc157909ca35700f48d54de984420a8a0b2c34906aa2e020a8cde902ca05446f65523851a4f8298ec029263954861f5802eaa3f125c30d83eb0c7d369e6d3951d9e7a374c0aa8f189b4f543c6d38decaa1f05340a78e08aa1b0fdc24855099ca643dc13a90cca9b302fca6c54d585de099255bc35906c22ada896c2f30d6d440626f8442a1fb324c1c98c4e9c8f391c87e84512201410e888912d0e0644ba6a4d4950b6134bea6a8d491a5d318e2a78cee97db543c7be4ad1aa12318a564c39717d92b1e5688ac71591384ea868e1320864212a8dc2370501546611b921aaa2f045c369483f862220fa1f7c05107dd544e0698442aa1b544ca864ad187320e8c568551585e2099235dc5890b1e338a296c6bb0a59318e63183a3181d0d7686690a104e2394a1a9c35306b9544e13d826d1c492fc61cb839917e1543ea878fe6aa230d44562550f829e3962a51c5832945543685d90431c79542e18e86d29807314c1d18c02aa130e641cb8bfaa903520455a8347156d2f5e08781110da52e4e188830f17e5)))) (q (q (q (ReplayFast.packedGroup 6 0x4dcc1358e80a20703b427785f31d2139be24d83e71d1a0f8433c94950bf23a4a731c1e5028a005c748845308ae3a3c9558d9c9cb707047318e7b0f42044c0a58e79039e07347498e8707a6396c06083bd076a174c1c382109cc7070c8838e78838f567c2368e8b26163a2407c808505ba017c32284cd07c6474c73d91031d0e01ec2258475086e071c7474ccb8c8a0f8c266843a8483086c1548241245e32ae9a3921e9917050c8f393768c9b194c3264a3588ce28d262dcc5b1cc6115489b4c5b889a114473746bb8b221aea480ccab18ca32f48da8a688e871d0c4804c0b9816322c1c98c469887310c6658393190d2fd65fa8c090746316a5fac399072e2fd25fbcc0b07320e5c5fb42298aa615641144dff9bfe3824835815b1f5537fe6ff815d02e23e8a87ecad121f9301e60383a318b13c260ae816702da3c22ad5c0bf22d93a6674c82ad05523a7a74cce9905563ec2654cca914ce04a45cb55a98abe1b4aad3d5a7142e049c50855a78246049458a480b8a1e202a969d2d31f053e2ead38f8b09423a3aad3c4a3093a3a3299ec4bf0bfe114c2774cb18036110a215c057085504de02a813694f329e40938a3698f3049c0928a3c97e7143499e859a83230e5c1cc8bf2823304640c84ac987322b22618cc7918620e4c65855a5871604caad1c0f900f9567e07c807aaa6700640168428aa431454a234ffd8dba3ff29dbc50b0ae214ba433c50d024a14ba082c10510cd4a1620e9532a007106497549758e3e25d2405c47b1016166a767c2ad05563d0a762c38907060892359c6b30d213b0e3738141276d38d630a850f289522b64568f1c9b573b0c80181a11e59253e262894e82ff5464942952082f705ec0bf87289b530684762477b9d9e1dea6d2cda91c6a36941548daa9c6b0aac1568e109c1f031c06282250769071e3eb81c69b5336a470782af1c694f8e9f18322ab2f4d6c97784b4aaf700b4015831c92a710744a993488a4700ac29185b12aea16aa7f1ca2b1fc62812a1bc08d011e4ad27bcc4211ef147be07980a497a71874121934896bf176c9494b198e3a30e254dd57b1769283e54d823b141d2afe55f8bd304722c6257cd43716be08dc57c4aefa3de2bba656c71f19595626360831e8f4f1e9c3d9557b84722c528f0c2090c0d18b68f0862c895f12bc98d4a7f83d2181a491ca7f024e28ea020c041124555ae188954f851a0de2a9fd41b087a19daa5bc61f0d1d4b0637294b6a54b187c350868ea42707a42f351fb84760cfc1878898a3eb16cc988856a87ef0fdc2d284989c0716c470185aaa153387422b90a8a30b0064952507181ee083a805c41d0a6d4026271953e9f4f1a84a1f4f398de2178c3884f3789c6136c989431384b60c5c19a41fd86260c82053c5fb03f9011602280a696672ccc588823b1551317e1b884c90cf6484c0fc8c5e9e4f14549a585371e4b01548c64ecda6963ad602a8536910b143c4424ccf80aa04ba3a1cccf0e8606848044eb1821a04442d64ccf83461d0a62ec1a3033a3ab2605cccf18ba0e8c6054e37899a41c270dc0db00e1071e0e380eb0ea5377e17682a49baf134c2234b7daa7a1c42594c60501fe181a558cab1034206747664ab19d6a068c805477b8ef63a2a3bbc7771cfd21a600d807690cf3a44795819f1e791e1e792819f1e6d1dee79c819f1e4d1dde78f819f1e5d1dd67448e7f1d16133410c83e3089e47ea3a1cecb033a3ac21e6c44f07c6087426691fa85fb2c04561823d1561060e11b823917b9055e0ab8b7d046e2ca20abc23b04722c3a04ac38b071255acacb809505fa1cda06ed5a301ba05640ab8e5281bb568c6f1816f1bd902560c1959703d65624303860d2af655ac2f883c100760254156805507ae0e0c09780292a56568c6ef409581ba219c434809525821d0c3bc81fd038e07146f2816d1fcd060e0c1959703d61834abd956b0c760bf439b82af08de285217ed58900aa56820c1c1eb01ba55acac495970c1a181c26a85352af60f042f8844b0ef6060c17e83e9230a18ec3ba81c503fa1ddc1e6873f0f0e1cda3bac5f108960fa48c28775079a1cdc9228fa71bb91dd60378775079a1cda31dc63b02da05547eb463baa9e37821e6d28f22fe18ec369418380aa03741e083d7079a0e0c0978e030052040c6eb81c303fa1ddc3b181832b4654ac6ef83711c9637940af8e589bbf38dc0ab8dde8ef707ac06e956b2b12565c303860d00aa55ec1e085f122a616542d48dd7038607f4097877702061d8c0c242fdab3e07ac30385f105f91cdead3816d0e6d1dd606e878723ea1d0c05a877903f90bf6225805501ba0f041c18e03025e375c014802b038607f43bb877b0eea1cfc3d187872b52386c17e95a4ab3f567c0aa954f82b2392270dc29d0546553c16682ed1c364d1404b849b084d5696ad2816d02aa3f2aad4c06f263a569e70f81591bb556961278e0eab4705b40b581551fc1568698e812e9c37020400080330fba38642628e1aab3f3f5c6f084571fa5567638b8aa2ab3711bc306559997ae04baacbd589021601549f3558fa7620a72ac4d56b03d656240b1958f0c0d56560f0837f25f9564e1c1829cab2315e436d83570df2471ca39558d89b63c1aac4d56b03d6563430381552b1205b478c558d83d6181cac4958cab1f56246d3558d9ba6562e0ac8db8ab13) (ReplayFast.packedGroup 6 0xf9c2e18f9d0d6e3a0437f870506e248b41d486d3030e0e9c199832f0c1e1664413876f079206aa2e1c05f03ca19e424185950f261b4c34385c28f271c142ae85ee8f0b02bc10c81131cf2020c00881cd016239fc02f802b022a045c16b87530fca0ae48f8810300523a4c3c28e8d0b2e3a841b88e811f3a1a1c33c86d309060f9c745855f245d1e1673c85c50ecb16b424c45c580be19e434485c3aa0e3a0216bc2d71d26132c2638e8b1d1a0dee917926d2b510b5e1688e8b05ae131474642d18ab648ba15cc0af0432044c73c81cd016239fc02f8083022e0454008802b01720b4474982b9097e12f47458e8d0ab6197cab042b98056045408b80af022639e40e68083002202c473f805f043202e4011801d03ca12ec06b82d11d261e140148e8f24e603ec7418d9d04ea0ae474584c51d1a0b5c3208d9f1d021a247ce42d78d621ad434287050da50b4626084cb1d160ae632f8dcd1e1d086600e802303ca036496180d709ae3a3a057c1131cf207340588e7f0022040c00e80230052079474a821901b24b0c06b8e8f09a613542688e8b1d263a3432287030b2e02bc41a87e32ab2215c0fbc6791f3a3a02057d2c31d1e135474984d11d1a165c05791f1102206142e1819b0be207dc8c38e7a84333a540898e79039a02c473f805f0106004410c825d0172481c40887d3057215041688e8b0c8a332c8ed843b1d12112c007885b2a4e01bc6ce42d18a82044c73c81cd0056007401181e50ab63a4c748870310a217142ca85971d1e3a3497784f122b10ae60f2814a84bb045408984cf099a13247498e8b1d1a4654ab0421983ca0864379814a8433190474a81131cf207341c880b11cfe017c0418117022a0044081802b002e00a4369861f0c2e3e747408381043a0dc410c828f05260a9c33d8e8d04ba02e421c91f1030e092c2ca8e7d22f608e474987150e06321a12ec115022600ac00e802303ca12ec26784c3099a124c7498e8f1d1613c48ca92a88433020c00881030f26482c8f8874b030e133426485951d16463c74640b789060dbc4de40b383ca052c37995848023004416680b18052098a008ce7f05b63a1c1688e8303ca008c16680110efa367400e91a5006b39ec0b68e90802339fc16d8e87059a079400883bf05ae3a0416d837b1d0d004616e8e9509ba3a342708e8b07ce138c749801d04ba3a3c16b8e8105a23a0c16d8e87016e02d405980b1059a040c01486ff0d4a0a7c15282b906de0dfc73e8e790432165c75087650ed6004440a80350b8636742fd957884bb0b7474a81e509ae0972936c4dd0d0a4e9a4d6c05b0be6130496181e50fba1fa442f89ad2712126c8ac859507aa531290cc46b255145760b68e7a926f09d449b49ada58613947468f8b097a13a241dc2e724310f360188d9d1cfe0f3413b82711d0a39f4161939c879b1a5c73f8641006236740b88e8522ba4e7417082a7296e3a0441d83cd0cf63a247378e8c87ab15040a5416b87aa0f4473d816b1d091f5607d807a83cb49b473d89ad1d0e07943ea8e76935b49b473d87d51cee079c4d68e92a4db00c493652c381ce03ac9615579806239eaa8bd2e31d11525601b8e88a577113495d52c5854a12641b792c4a59b03a407292c39cf600c46ce52aba2d639da554ce811cfa3a0c16582a9155149b69368d9ca4ef078c388516b806245aa4d6c0bf01a249b46ce916d003226b41318e7e935b3a449368d9d006239ec0ac8e7703be39e405f82db02da36748af8e8900f611b423a8e8b1d1e03ac4d6526d9d224e240b681d91cf50fce1f9853ca4cf039c3a65253a2da3672917c4e10891479e07e927689d712f41f2847e806303dc8f38e8b09d63a540188e8305ce4b341c4830a806300c48e98e76a3cf11b4904516b8faa39ea3acc371030d098610e833104c21d640a14f99a712367279ac1152a2d37362358e8e937b19e415247d582b23a423bec06301f2035a3bac4571d21097616882d71d06499c740424183ce051a039c4732a4d00c60398e7f05a203dc030915f1d223a241f1815f1d0a49d48b7807b1cfa00c423a821904da3a3c25f80ed13d637343e887d51cf2482c3be91df04ba0cc4743824107a60c34740407389d63a5407b82f10cae01cc13244eba3a639dc3ba84eb1d051dd69858e89099a45ac7488f990faa477c8c98e7d0eea0b8c8ae815f1d091dd62178e7f0eea0b74322821904de0984742833107ba4b0c74344eb81ee45b407b915f1d1245ac26680630036012473e8f351cfe01ec748844b08ea3e6474787d10fa603b490587ed09d613bc24d8f8b0be63a4c0ee84db292a26f433c93731d013cd61368ccb0c8a1f548ef8f34a2d715048b58e7703b249b28b5c5491d2101c607380709eff012c8b748a188a63a421fbc4db07ed01f61f383e51d163a24234807c8873021445041c584da09d473e8d9d001b00348b58e8e801b191426680ed1efe367493a8e911cf64cf422987ed0fa610dc21c83e7001a151474681c51d25440e32284cd0fa61e0c21b800f00b13dfe07682dd04ea115471b4e6f895255e23f8c2d110b61f6c10e8e7d0b163a023e1c8130fe107160e081c5038639dc73c81130b523dfc4b3400d87ce3a341f18e89001a0f8416a80ed097e01843a9875124a61fcc3e18795093613bc737869b0c82191473f91031d2656342d292391cfa)) (q (ReplayFast.packedGroup 6 0x2be2ad918108910016011801d03ca01f406b80051cf64dfc0728e9523ce3a0c26180b701b202bc74380b11cfe044c73c808303ee1fc2002c00b1d16039474a802b000a133c2618e931d1e05ae2ad9218800b044c73c81c303ee001474680e51d2a02dc011801d03ca01f406b80d9016239fc02f80830022040c015802901721d448f8881302d610e434f8e810cf24b120fbc00b1d160014746807d022639e40418115002200ac32095610886465422592e308d611b47488e931d123a3c4d68d9c82d7044c73c81c301060044011801d03ca01f406b80d9016239fc02f87530fe6002c74580051d1a045401586ff02d61904ab08443232a112c2358e9310ba3a3a0b5c0b11cfe017c0898e7901060044011801d03ca01f406b80d9017247c40058e8b000a3a3405b80af1d0e045c08a8103005610e474083bf06de061c2ca84990d161b4c2af86590891002e0728e95016e008c00e81e500fa035c06c80af1d0e02c473f81131cf2004432284cd001500160728e95016e008c00e81e500fa035c06c80af1d0e02c473f81131cf2004426480051d161914005c16b1cf6070c005416b81b200c49bf88a11c6e3672002c00500fa045c08a802b02d61124377918a82d7001437f80e51d2a1324011801d03ca01f406b80d9016239fc02f81131cf2020c08a80110a82465474981cf0b2e02e440885c6800b039474a84c9004600740f2807d01ae03640578e87016239fc02f81131cf2020c08a801102060014745816b232a0efc749836f039e47ac750416b81ca3a542648479004600740f2807d01ae03640578e87016239fc0898e79022e004408181f729ea3a4a002c0e51d2a02c473f8645000903960b5807d0d6a079408a8117015e3a1c10c80e51d1a190432f80051d15039634280e50da508660b5807d015e3a1c08b81150c9a44b2002c0b7004600740f2807d01ae03640578e87016239fc0898e790022131400581c31cf600c49bf88a1000a3672005ce63001507de02f8083039e02e48f883bf06de3a820b5c0b7004600740f2807d01ae03640578e87016239fc02f81131cf2020c08b81150022040c01580290dfe1c1c38586d31d26073c0b58e8d098e165c05c875323e220443f28ea10b8e0dbc2a081f7054a3a0421c86410d6107de33c861f090648bc1f38e8a816f008c00e807d015e3a1c0588e7f022e045401580b71d16460c2368d9d1d2209d474191a522b902de011801d03ca01f406b80d9015e3a1c0588e7f00be044c73c80830022040c01580b71d2a19140e284cd1d061df48d281011b3a39ec747827703863a1405c875123124b3c1e891f110263a341b783bd030e1bfc2ca869f0cf2126205bc02b0226045408b807d004600740f280d7016239fc32682d701b202bc743805f1cf2020c00880e50da61ad43858e93039e1d4c3f280b71d1a05ae342876481cb1c1c95040b787ce165c24186790d6101f60578e87016239fc02f81131cf2004401180c30976039405b816b00fa3a2c0fb8e95251a138c26e8e8f1d263a340e788a1274a1fa42fc84ee83ef3a040e28e83038e367413b8e85259e0f441c2830280fb05ac0588e7f01ca02dc740821d0976030c0578e8700be044c73c80830022040c26f84d909c23a4c7468e95039e165c33d875324fe1f941b7885900fa367413b82751d0a4b3c741416b816239fc07280b71d02044c73c811702d63a2c26f84d909c23a4c2d98e8d1d2a073c2cb867b03ee2bd20b5c16b1d1e02c473f80e5016e3a0425d80af1d0e017c0898e790106004408181e504323a5427184dd1d263a340e78597017247c44088ea106de0efc37f92648433087425d81131cf2004400b80590c8a1e2421c87d7039e0ae474983e709b63a320b5c0e5016e3a0425d80c3015e3a1c0588e7f022639e4008802309a64a3426a8e8b1d2a3a4c32281cf087103960578e87016239fc0898e79022e4b0c10c8e8f1d2a134c26a84d11d163a4c2d98e8d0c8a165c0b58d9d01ca038c7418e7b1d22115c1e68cf909ea47f20b5d2c31d1e00c473d80e925da3a0a05bc4bb016239fc0898e79002202dc0e781c31d2639ec27184df09aa00c474a8e8b1d1e367432288a1000a09dc72d8e84816f12ec06180af1d0e02c473f805f022639e40418011002e02e43a892070ea647c48ef87d30fca02dc74a832f09b213447458e8f0c8a0ae400783e300b23a240e28e8326160c2c0b58d9c857312ec061843710860ae2197c1131cf2020c00884bb016239fc02f80b923e21d4c3f280b71d2a481c3e980c30206005c0148e8d03ee0a941b78ea11d26137c26a8e8b1d1e19141f39255086e0ae66ce844b00ed07de7468e950976020c008805f0ea61f943a888130cf24d140fb85971d26137c74586450d3507de25d802b002e120c24083e707ca126c7458e8908ce109a05bc4bb020600a427084e309ba3a2c7498e8d0b2e3a841f380b6815f02c473f805f022639e40418011020600a40e680af04320ae48f8832f0976138427184dd0ea63a2c7498e8d0fca165c75083e706e207dc241432f815e045c08a864d057247c40578219022639e40e680b11cfe045c08a8103005600a416b8785065e3a342e28f9d22f63a042ca8758865f00ac057878505a23a2c10c81131cf2020c00881cd016239fc02f8115022e0b5c3a987e505721f048f881030052) (ReplayFast.packedGroup 6 0x86489e49ad96521404302494f825206923c8c62f11de1e4249bcd7303022a8a450cd7503022a9242ed0ed1df20aac87c485b9b261a646cb48598de6159a42bc5df0b5e16ac0f086c90e2921462d785ab25fa1b2436694770e2a0c3434a48458bba4b52421c23704722f6a41dc6a1262520d608a831c904f1a4c34682ed0d69204e2c8857d0b1233823f8d4a32942338c2bd8d268b8f171c74c8e9c8fcb4c7471947e38c0a522430347db8c2e511a109c0fd04250fd6abd83f48faf159c08594fe8f9338ec5af806d26c11f0612d814106711e8e0a084308f3f0eac3c9c6a10ebd1e4618883248f1306040f9839323924cb41bb43b38c220eca1bdd30d0d1e0e441bd4785862e21023c1c5db0f0314749a1477d8f5e0c8a217c42f0acd1dd611e881b238a562431747698e2e2c323acc6f51b0d1d460aa81591b6d1d26091812714b51b5e30886e30d890afe188950082d318640b5803511ce088402782bf02d1195e32b935c8d6f1bbc2eb86a90e191a7e730849f1cbd1a6e4a88fee8b8f024474c8faf055e3f1a2e2c3f50881170e06092ca8b3329e40928123176d157e07880a88a3f4a5438844cfa2b2133c23b44e187260e8c64d44d981d20f141b88790899f134424844c7898e4df2266c087129d12ee088851e832704340c94483809a50c2240c10d03ae064a21dc0f108730134052443182460d040ba94b9116d0f5611d945c879b5574108906a877b2fc460243a9805a0a7415182ed14010cce11d8333064d0e9e1d383a91bfa09c482a43a984f609b46fd43a7a0a237e413a904e87030dfc08d432f865e1be21bdc28906e90cce4778630865f24d436b8d72860712e425a83eb09310c061808125024e28e2180ca7d02462ee217fc2ff14ea048c5d842ff824a049c51942939a660a4c2c4858f1a4d0b5e04784db27310b46550812317cd0ae602e80611e2d0a4e69982931aa10a6e27b84b8852734cc2c18d2a851f078ca59425f83c6474208bd539022e097c78981671bc5097e0ae81531b8d09768c385ec8497400473a814f1f2d086662d845b1ccd07de3cf82fe83cb04048b240dd81ba37fa0eac5152015071e1879444838b0a6c349416b891a1a4a0b4c0a3018203d4283829e82a303d4051411782a2057c0b8816881cb13040ea87dc81c70bcc9cf40b981d64b8205bc6ad0d6a137434940b387d24a9a058c3e9088101c601b845b00e100c632a9396800b001401840af80ae18f412640ad89521402002d2ab000a07940a2407d809201e201ac6190c7d00c66ce80350062367400287a1271101b61f48a3480b307249d24011820220ea006c6891bbd00160028e7722d63e62005c2f10cc60992002c011020600ac0898115022e39e404180050016003474a82e705e60bb41788e831d0e3a0473f92cd06e2017c02c806d1d160b44749837b1d1a3a8426391ea80db07940a58005001a3a541788e7f05da3a0410e8011002e03041738e8300fa017c0898e7905e63a1c1b892cd022a0e040058083022e040c0148aa900da061c3b491f10f2a02e414784cb054e3a4c125855d256101b600b80050182003474a82f11cfe0b9c741807d05da3a04036821d0022097c8b68d9d00be4b3400581131cf2020c2ca80ad0e721d2c26284bf08623a34747893722a65252056c595000a003474a82e705e6045408982ed070239e47438e8106e2005c0608e8305e239fc03e8aa9043a00448b68d9d01aa00ac014920b0f920a3c14982a70cf2092c24c862b0c7a3a3474483e708f6114401b840680fb09d4929406d800a003474a82f11cfe017c0898e7905e63a1c1768e8106e208741738e83259a002c06a80830022040c01587810f06482c3b192070526061c262867900f901660068e95022e0454326400d801600140898e790106045c08a8011001a3a0c17082e31d0239fc0568059038e367403691811d1501b673f805f099a1d2c96180e31d1e39ec1e68e9080b302b43c08005001a3a0c1718e7f00be044c73c82e11d0208740058083002209743a580af1d1601640e3806d1b3902be002800d1d060b8c73f805f0016044c73c8083002202b412e874b25863a3c06a802b27c902b60898e79000a003474182e51d0e0b84740837105c639fc10e800b01aa0044081802b24161d8c14981870cf219ec03ec59509323a32006c00d1cfe045408b80290166099a006c0050182005c0068275038a36744228e8a801b4b34005800501aa044c73c8083005601f474984cf015a36740068e8b015e19042368442815f003474592cd01821f6c9028e7c801b4b3432287db001a39f2056c00b00be044c73c80830022481c3e9875123be07940568e8b0c8a016400783d5087502b600581131cf2020c008800501aa045c08a802b015a112c8c140ad8e921d3432080372a2d01f6015807d09861334747816b1d1501f602f92cd001600140898e790106045c08a801100561d443d191df00fa3a1c0568d9d00620c0473d40ad8016017c0898e7901060044903800501aa00ac0568e8b0eea440a056c55b08921104320844b0e9101f606a82eb1d02087402c80af1d15002e00280d50182044c73c8117022a0044015801d004602b40e781c3039a3a4c73d8e8722e600c48d282ef1d2a36747418e7f04ea02bc74587751c6d00160898e79022e0454015807d00163a2c00281cf1d26))) (q (q (ReplayFast.packedGroup 6 0x3d40c380d7020e0bc434881c11e7a3cac7be8f191f2a3d3c7c68f6500ba086c62f41c184c20674837905b06e207f2083c1c1020e0986809814d1f35041e041819d020e3eac837907b20a6418c839905900ba0f9401f833104da1cb20e0cf3d1e563df47a78f651ede3d7c13684d8830f04cc03188812a3905f61c680110006310c1c28389177604cc0be8f2b024604949ed417d8c0e07e40ec856903b6070430281330a8205f40c082ff1efa1c047c9417d83fa3df478c817d0212315c0c383990ead07f60918125170d05f67c98f190e06165c7ca8f8d27fe45648c7848b11363d9427b959705b2190433182611ebd004600185f1188615041c68385071207f40088bbb0c0a181c0fc81eb038207640ed8f39024639e409989011e563df478c8f9302fa31f463a91bb0ffe1ebc9d68bfc82fb0e4c0c081430e5e1702008c1fd0006310c1c68385071217542e98195062a1834008817d03e6048c65e81811e5604cc28a853703be4554abf417d80220c541c28c43071a17540ca85d300060e24809818129ae32f2008c3150c1a310c1c285d3071a17540ca81fd00060e241538c6512ba258463e81f30246404c79e817d0266145429b81df22a64554257812f20f63824769810f01b600cc1af839508f632341e390630576004434843c7878e0edc837439592c225744ad8c6f0efe0b34a32435f898a132483c90810cbe17a218acc43070a174c1c685d5032a07f400183890b86489c1dd80f701e203f418a8c6502460d7c1ca43c3897a1dfa1afc0031886174c1c28389071a07f42ea922701ee03c407e831518ca174409985150a6e077c097810f0e3e0d7c649439b834a1dbc3b687a9235e1b0c19043158baa174c2e183bb03d606542e88315197a060409189011bee069479581df0ede46343d48f9b02b6488218ac3150266048c1cac5a7078e3dba18ac1eb0a2a14dc0ef934b025e043c18a903f03021c7c6ba835f8dda322c6ef4315a696047c1c98c35062206048e490330ede0f0c9d041fd8006310c2a0838d070a0e240fe85b50baa174c2e8819517322f4448c8b8d122e24540f991b503022ef480981df2696170c3019227025e047c8c6939b0776412406c81030f1247247cd9033207e1db41698395235e47dc25e859e83fb000c621838d070a0e245dd860703f2076c79c8b9917a22e340c08b83207d000e1c68389000621bc435944f1cea28f20fccb29041a181a0f7c33b25220d7a001cc43071a0e141c488770dfe0edc1c28c43071a222c2e8838910ee39dc00185150a6e077c9a5812f0e2e1c6c53386ed1bbe39fc5eb40038baa06542da8541026639ec4438a53149a21d45278e5f10f60d440f781f90a1a14bc7be8f2b17e6156c3ff839b1f121ebc262832103fa000c18a84cc9cf741bc79e8e7b072e1d2273bc38518860e3444585d5032a0e2443b854103d639dc09988871cf7294c5268a4f1cbe21ec1a8850d0a5e04eca214e778ba2145429b81df269604bc0878e771bbe327273bc5150ab2322e73f86d291170e241c2838d188621dc5dd86051652181c91381d903b639e42a0813310f6221e38d8a5d14b632743a49291067632a243dca4d1cbe3c647be8f2b0732322a43bc8871cee21ec52b88771ce9221e44588871cea2a3a73bce7b0ba6174453483511cee2a0428a853703be4d2c097810b021e39f436991431cff193c9714e7d8dda4fb273dc6051652181c10681d903b63ce453483511cee2a0473cc51522ae14da73bcc79195139d63788e6f8ba61c3438892f7146a4ee2654d0b92375327637f93ec98870e141c48c43193a4e325ddc38d1652181c0eb92269247248c092812317752e0e5c18b8c972f32a49108b969bfb0e4c1bb4a4b872e0e4c5254c9d8bb638e43788dfc98870e341c283890dda310c64e85db1c7237f66fe871098871bb428e90e90b92310a64ec38925f1325e64e83fd192d399618888989cc708ec3c8435f9cc628ec1af8a2a9cc70d641a88a669cc3398456d8355172939861ad83511581397e0918127149d39766398e5b94aa04a45c54e1b88ce18fa6dbd3050b92181427b8db69bff14742ed8e390de2310e988856497eb310c5fa4dfd83c2147a6fcc2a50595377e3768f270acd373694482ca9b6f14749b393110ac5310e4e385aa97eb14742ed8e390de21c44a0e81e1023124965fa8c428ad714742ed8b5f1c721bc499a93110ad6249435094269b3f17849c04d9d8e3a353a51ac0ff14693546075933c8a4712242914d3389863fc2674c0d119d1349e262911299ff12742754cf9897e4aea4fec0331c3512ae26884aa91971374465443b8a8a27f20dbc1b7087512060d6848099ef0204ab741df8a2a3b320ccc1df033112be07a84ae92c711344b14ced80d64f7a674c3ad2939338e0a9950e9027204c674418d8bbe06321f9c3e907e533866768cff0b7633da665c0f126350a3e2d4828e9937014c8e04c87825e04cc02a9360815b13440564c5b85da1a2499442198432301662d845708a6113c73042198432301422e84591cc93016899845f1cb9086610c9134976f13dc20a84b097630bbc134446587d211921a3c34707262aa2189c6e5062509760ee825c95eb42f42b34aa9862e46e253cc617269129d69b08e6f266928d626b80e294034b64071925c8fc71f8c29b49bd8806466c9e387fa8433) (ReplayFast.packedGroup 6 0xbfe2e2866485b3146c09742c9a0161b349a4421b869e3682001c38d00060b64164821b05fe517a1a9c4150ce90bfe00182d91886086c16483b9070a0e2417f8c8106a6048c6b58315830248843d287ad0f6a1dc490f83c923910bfe39082c987720bfc16c800318860e341c28389062a31646598a5f198a33040c083bb194a04a41648cbf0cda0e6caa3835515b10e6e094850d0f4a1eb48d787710ffa4c94997853108f202441fd84b7192d0c566218389071a0ee417f82d9070a0c5465d8a5d196e315c1dd8ca302520e6c65a8ad70c22398a1cdc31518860e241c2838d05b232ec62b8a5d077219b464a839b15ad0c561c482d919a60e241c682ff062a0eec653439b83ea0d541cd431587720b641c6838507120a9c2c1842d149a0c541aa8a04885b04a48dd87f50ffe46bc3b984c9167604a48dd87ff0f5e10b2264c181239217f4a47442da522318419d9546878f4f348dd43c387862e7c5d943bb8a2a4d2c9758ddf077651ac233910087771bb428a83ba878716342c18b9c85ff0e2417f800328150e569d691bd1bf90bfe17f800307120e541dc83c3078e1324216811f02524d2c698838900060bfc1ca83b907860f1c39084c98cce4a4419d8181099248843d587a50f5a20743da8771243e47241c8860115b232fc9fc92f90f263342264c11f02524d2c65343c787860ee417f839500060e241e3812309920c443338ad9197e0d5411d891b057e32941fd92ea89933984232d2210f5a1dc40fa91c8878f0e5417f83c307720f1c216c42d06a24882216c7ad0ee207cc8e443c785fe048c1dc43c380060e141c48c610e4231fa1ddcf270ac90ee61c4800327b10e5617f800318860e141c4839518ae2e446598ad706aa19ac64a81f50737048c91094b906bd0e560018c430e4235a21afc58d28cd0bfe001838d05fe2a4219ed52d25cd0c560938ca885ff0e241c682d90e42537c53342d980060e24a4542c98c221e4411d8ad8858f0fa488042bb959231aa130d0a121ee09b486642298c2a4b020bdc415006900fe53281231729000e1c683850712000c10d803f0e3e047c9a5822924821c6c6a18129154900fe130800302f60e4c18b8389070a08a410d8c43071a0aec5f5833d06421e943da803f06ed0aee38f800284c3000c1c28389043608a438d826084531bc411442618e3e313a114c5d30e224ee40ed851e84370e24a6f41fd9b92057478a41f79e12058cac541ef89a60ee20f6c38927190706132826b05c60b2a0c3cc791502048c5de417b8712537c001838512b2000c1c2817b0ba64fa20bdc385071a000c1c486051652181c9c1816f0ad2134c50093e880070e24001838d02f625249c6417da2024f5a0bdd2eb2696077c28a86ed1bbe3c9c23383e90aca4404327959882df181c0ec81f88007000c9c1860716520e341c481f9018a034c50094df2719050e0c095472352253a090c6a32625000e0018c43071a0e141c485b50baa174c0ca8cb9026604846298b8f14b60604968812325220cec1cd81eb02da18349088dba824304840f78a69149a28ac2c38749193a2964910866d0cd61eac5308a63103a18447f141218242318428681810b3a202440787a90ee6050c38b8923172e05bc8e44143a5220cecaa38b948243143463c8c65173216240c08cd70b3a4a442168808820f2e3452b812918e903a602b863d250500fe38d88a0802328fc005ca4b14d20e8c520400398860e341c28389054e004437f800b03be4d2c975812f119e51ac01480230216043c08680031f3600fc8aa80e91bee0554809403f80ba4bac0ef85150c0a183482485d50ba2170c46d932107764e6c06c80f71d7a40fc8198df705a607440198187208a3c1c24d92bf0efe37cc25f904d2082197c221400380164d2c1c681df025e043c08588cf25d6145400886ff0006310c1c28389054e00fc2e180e90c0a17542e883bb020e4b8c6ef871715ba0d9c5689110820f1454a90864f10b103a62f58e78807f4d2c0ef812f021e042c01192eb0a2a181c30685d522a64554257803f0ab217a45eb861708ca126ca3282cd01d23eac83d8e091da601740e5835f10e503a60cf87511d4d00fe975860d095e14546ef8add06ce4ed2005c0110dfe000c621838d070a0a9c099817d0baa17440ca800b00ca156c01f8f2b1f12020c03081070c1a041479e889b05820b2416384af03863e347b28f4f1ede3e1426283e7059e086c02180e902f615fa083c061070a0e340ca8f2b00ca0e2415385c30c06489c8ba932107763e3c06c80fd1ba6169c00284bf1ede00cc0e682d3030e1dfc0e08f8c807f0e141c6819502661bfc1c481fd05fe0604820803f03d6170c99082290776169a01fc061070a0e340fe82ff0302220c0ca81330c1a041444d82c105920b1c07a80d7059a404c8229033205a4064074803f043607b409084cc80170e1400886ff07120edc1c28c43071a05f42ea81950ba204cc00886ff000615041c482a7020e18340f5922701b203dc07880fd0b4e08a47958f191ede374c00582d31ebe0cc413a81430eaa07da114c1fd072e048c5c891b5171d002e7958f191ede3e3c6e98005039a01741698033030e3e340e08df30efe3e5425f8f890452002a0e0c49b09463c1c7c24187893e0f0a083c38518860e340ca8133071217ac082808911360b0416482c7095e)) (q (ReplayFast.packedGroup 6 0x2df4a9e83890d921c4c5a1948526861a5c0bc87bb1a19241e2e6860491f7344448a88f3918e1e42474d35329d5231e2e6840d135a1b2492848c380261bbc35b8b7c8a97004c37485cd2a9649a44db83af16fa5194a41854b1fea4bf2460c8ef278922e61c8921e915f187ca9a479199ce22bc6838c6707122d0c5d28311024e08f419287a50f5a1e443da87fd0c1e184c3088fed1a1a342467886a106f522ce5bb90d5182922be673867718ce22bc6838c9916862e943908d03047a0c4409383510f2252eca2286111a1a33c468485d31f4d22be67d838d19322e94537835103e6050a454cc9911471c84681489f805252c244ac6c92a1a21dc96a4871847a04a43c8469f8dde27b2342c0ab113e013c01a4661aa5a48da0b5c48d02d656542d7462d8b9a1b3436385ab0d0a10122fec6370da517e628286d28beb1ba4206450580261982206c0130b9a223c31384058b9a1c321eac5cd0c0d0e7e2ed856486471a844c842dd83ae06b410642b7881a14da12bc37f032907de2a7865e838f3cd40a341358d3e36ba067c2dd0a0903361f18404819744848668645225d02f6187832280d342c4739827121c9019618b8257073e0cd2031cf511b8a09c47a140219c8a422485f827b1c59007e0928f0c802740ec009401d81260ada009c01f13e600844dc857d0e3a27540fb8065003a004c48680630412225409781231e3205044994063803e27cc01089b90afa07dc0328063003a004c9f38da68043007c4f9871d129e275200fc0212522007c01081f700ca018c00e801322d201a408b80dd041204c2034d411115d019e09a81168043007c010806900ce25fc4be891d038e23ca033c069003e02f433580cb00ce23ec48388a311d2096c2fc40cb9166264c2fc891e80cf007c0fb80690cd6004c00e813500ca018c0938067262e51142b9830f1b4e374c45483dd04ea2572033c06727763d7a034c01f017a004c00e813500d2019437693830ace1424526866d133a243406680cb024e22a449786c107a9033618780cb80d20194031812706421eb43fe85310a5e0fec23b86031e12562c4b840bd915e032c2da9382803f07dc89f801f13aa22bc2da85fd0bea26e4a08926912ee0f4c8b4401f949a19b40fb866b227e033405e806500c6004c00f824d019e26d449888c313c2241c2fc823b0282376c1c48275060e2902067ca4d0cda033c89f8871118222e445488a30c221b8c187944b0c5a1e941fd891b064121c60fb8a4d0cda033c89f88c7125e23a430883d5023e048c29f887108de46b2463c25b0bf226cc9c388fa8bf307dc0338065003a004c0a08fc32776256c033806500c605044948ddc819f008406789890cd62792067c5090042033c05e80671312473452589d5115e140c2fa85f9118e46fc4994a4b8a1214e401089890a6e07dc00e801308de18344adc209025d253e4a7933a83ef293c0fb895b20492586a5f8f6e83ef07dc46380631496387c4b08e6b1c91292e52988c704ea39ac5254a5383ee231c0668067277e422c9148961218123466ee826d1bb507de0fb8a5311a2231c066806500c64eec52e922914b209b49e54a5d82ce05741388f0a94b7059c0ae8f1094b30194031935694a7007c5278013049a256e529895a83ef293c4ad806500c6007c52d8a5903ee25c252dce6b118e019c03280630c770e9c31d816d02b21cdc1368ddc94b34c64529c66d06d9293e4ad833b149b00844c44a4b918e019c520815d213209c48604a4180ce01947d88a3f84e23ee251acda51db205742e34a2b8b2a12424fcc54f1f8525d60a08faa92e301940318f091bb2054c6de496180ce018c13d826d1c61257603380630026007c72490c104e24264336824c92b725c438f895b13e525464a8909e92b725c438d916913f125661398e1092a31914851494f8ba64e0a48dc11f0a7d246613d8e30922b1c74681490189ba1c3246dc71d15f5233e346869305da563a466d257067122b624f883c91431c5ca2b488795f22afa0d0c887115906760ce81a1033e3cea0cec005033a3b4244dca8d150616f454a488b81164c22443cdab0346067475545eb977e17ac5e6488391063bd40768ee89107037c07090f4877f1c341df488199321c7c688487b8102021c75c48778b4a136ca86487592ea27da439c71d1af11f0e5b882fb19a91a7639687c309860b5434e467b8cf633fa437c2fb16dd21ae25e849f09d2483404c485ba782207442994fc90b305347b747898a92151c882477f8a92197a3abc7171a491d566258cd30726323a34dc9510d363a8c2518ff88ea31c3c2f74749a1e615247e7472f897e130c25e913a8e5b130c27746c3821648940a3416f8a3a1bb42e4816f0ac91a8e30681dd0c09048609088268c4f1c443038a350c0904de71981370c7d0a6631382990d1d198e26e88cc8cbf33e498a92fe8c630234806437d8106498208cc1e106fa0462282c0db1c6d004605f80d30a09002e008800b14ad1806308823b0c6117ae5ec85bd178117a66a58d7c8bab16e42db8cf48b8348fc37c417d82fa45c22d3d451158a08e411d8b1e8b3b14742b2457f89864faa2accecf0009152e2e585ae899b1c3c804871089930214167920688c3216c6cd442d896a37ac258421b8476513410d43c98ade46742a5846087770e3455043b98c120e6e06180d30419) (q (ReplayFast.packedGroup 6 0x1474378839e848b09140094c978c2a1a649604c958b0a2e925ddcbbb0965324e20e9350967316a40f192029523145c6a48e0a87ef104c1fb403f807e2a4438f8589194d2a4638f803f0afa1bd45488cae869b08eca24403f95722ce41a686dd0df221348e2871f007d32360f981fa99170bec5ab4b398e3e1b741a686f9109a471456d8b9528aa0e3459c4c8181263bda63ec26718f3006403c412d92a64d24096812b126531d64a99349025a04ac942893298c709d48774ab98e3e3032548cc63271900fe5ca803f116d27562f189d494cb04940938a2c94b316d4a1543f789ee14dc25883f70c0923ee06888fa83f729940fd8a9093271bc452c472d8756264a076c0ed0e5903ae0758ab8814f03ac0534ac9a71e3442450c8a11b2114d629a8ac891db0d04476425783c2095a637c6f11b3d21ee041887a98d71464a69457f85aa15fa4b1c0e112c502e60e480b8957312fc95e40a78392029a17fc6c905fd2aa68be84b082732aa424980d302722ae2632c8c70c11318e4a4940a8bc34c342f0891e98c30c5caa74c5f869a0d845664c5d82924f2428d853898b316246124c578ba64b641e9860a98a714742e4944098a315f42c48d28989f1bbc2064581987216046124c4382524eda61ac57d178d307627a84fd123e230c2ec86ab1089305626a84d7077d302e96c933124b92ffe1878bf897fb3f6c0ae8e4a83ef41b48348ecb20ca419c0fb8fa297ef104c25c4bf588362fae029853e8bd335142f445b3892616ca5eccbf718152f4609195448eef1ddc62e8da9200925fe30a847b12fd2f361ac834d15692f063eb934a8d3b03b434e4bbf80a600ba5ddc01b014518ce35f863292ff0c5c4bf47e38b921f8a5d9c129279d2e865549354973f0a340c093e0973724d4a7c4b97926e32425c8c13300092e3e96c85d3136e247a5c6c093025200125c3c0d128f12e0e8bd870c96fb1c7c6304b778fb24ad4352849096e305e4ab54b3b8dea503256cc5890b1e34c256bd30524a2124a568c4f30c112b26088952e957f35fc2c08d3691bb0994a8a88dc8bd317a46b34ab99c16136c55442a185421a42554c5171c052a9605f949e952b3ad429c4977908a25dc06b4a8d821a065a541c93529f529a638f8b9494cf1c745484a5f8b1e15f46a74a5d8e3e299252cc5d30c4d2806500922094a71c7c6644a4f8a324b9204ad34b25d6047c04a47e38a2a1f8c9a545b98ede213c37c4095834a02540d4459d8b9216722b1cce10b7216f4677443f8ad2158c21f935a949b1c6468149e19a2213861bb938e85770aec5ff82bb09c2314215dc2bb07262b2460e41559fce39640aa906e8a97152c98947a3851a1e8a4cad3b1054525fe14686828f930c3c4e847a388f6143c0c091b10b411e7e4d583268db715f436d81232a99141e4ca85a086ef306c283897f0cee27846838a6f06ee340c0fa8ba502460d0447687ad0ee206943c98cf10f9219cc67d8ae3030247ec633879f1a191e4e0fa85770f450dde683850712fe19dc4f08a6f183619cc8b48ae306762e948fd83770f2634324c2c3fb130928060c0949686ef252467883910756319c55487b30f6e0ddc0bc8181140233ea415c819105652f2313c6270e19292e28b9355290a1734a094a419d62321a500c517290927ceabe860893db07640a549e587361ac24f0c38b12fd27562f080d683ff08140ff83d3296a1aac06b49c58e6e274c829815d1f3d26e611b8239174126d618894ba936726cc4da849f093a3bc24dad11909463bca09ac1351b6a12742518db293673bd489384a1223526767e78fb304f6378a4c9ce0f123d26462ec86b10e2525f64be8ab8931b4d64306498986160b2a4bfd4ad110125f611e8aaa8f231ba4313943e85ff1b3436882fe8a0f141c1c1879092ef082c30640a981e602a24b8c1411fe5004e0098f1a8c63004c318488b8026222a313c0130c4d25760098c9a899b004c266495b8026280216bc01305ad12ee00984ba8c43004c310494f80263b9a071c01301c524ce00993369263004c9f8492f80262df2494c0132ae1247e009953c923b004caa1490d8026453a479c0132011231e009946489e3004c278431980260c621f6c01307d922ce009939a9153004c9ba48a380264692438c01326410806009820090c7004c93840d78026035a422c013229500be009802e8f77004c8a3479199ce326445187911102141c4c68d0714de2e9409483850f762d0c678823d107f3fb41a888628f77004c3748e6e8f230e1c28345838b9a4d0a2a5d17d0cc9141e673879111661eec3748c6711520e242a588c71a0e340c5378b430b06141c686861310e22e92283c48d0f06211441d8cf10a0e34242858ba507f61844371883e8a0f1234a3f8506918f0e2c454454b911e152a454c8a90f7617d43c848b399ce23cc3dd8c670f22231c2ed85df1a0e45a4211833b11661fc40a5890d08063fcc0a08cf0918f231c3dd8791123a0e2c28e8bf5287d247668388c70f7623cc6339269287e13fc21187f125e645a433983d30caa2474201890d921a336a48ecff3226e44e489a907518c5246e97e85ae921b0cec86a8b9a920f16bc1c592fc918f1e4464c88c7114523ee00980d32afa27123ddcd110f221eec2e689148f77220447d8d0718ce1e4448a801318360c5c4c689b711863424483861109e6) (ReplayFast.packedGroup 6 0x361c53389351632340c68e8bd516c2024ca2a830f046e1eac3d795910f321f9c42a8d4f056a1be42b582891ad2197425284a68cbb11e423d92b519c1196e46d80a98152106429b86cd0c7d02a601f838918be1bd432d80a92b3e39e430b8b9b0cba0da45e087af10aa1be474481df26961bccacc4bc19d022f0411b9455064e048c5234bc194722eac5d280931b5919765608a0b02462b8c5668ac10ed22524746857915e1196e7218e790dea0da47108c811c263a5432d865d1d1214545e04c8195c62b945058aaf0b22320274ad0a11ca609ec87b4e9386222fe2710d52712ae3882190c8b706424fec6124e8b8e2e3a2c5518c4d109a04a4a164e8d861e0d0c74683209d2304cc1808004992b32545dc4e8f96320d0ca7e884d14ce47141a186f523f2503a746d1c729f9129622c84a49d171c5c37c8c4d06862fa218ec6f10bb638a4a3b831c8ad70e0c2b54cdf89ae337a744c5911d0f15f467844e3820a299a0e2c48d2282071441384e301a6246a742c3bd057610cc5ec4e83a21a443c22a8e4a885b12348a0882717e2135c2164e81963628849d58b2a86f34cac1bc831716fd39f638b85891a8139ee2c8858919cd39e637a86749cef1c5ca0685891ced37267aa8dc904e23d1a55bcab7213939de6a088e90ead36b60378dac9ceb15f46b1486f90de2c2a737c64f27ad39ae30f86a12a7d26268f2921109651c5638a82a28113023404480bb018e2622601cc0312ad39a635087d89cc7013c0514e5fa86e391218dc0bf063539569048e47a4221832721c55f1caa18323e6c04b22de1f32715c9971c5609b4721454b8c3e152a437c86f19a5199630c86ef0d421992415c82b2781391635386a501ad31be37786a11c8a20ea5afc2271f851e0e37786a106461c3c72392128d570eb435546b18f061bc428e85db16be1c4417986b118de13748fa4e598e422bea724c379264a0a24677c47925691996332866919dd391e26d883a9c8b22bc334917c908b21143064e418e3a31fa649c7f50f620ce2009cc93002538de1a9863e9a2f2d640498d169c67236c1a58b189c5f00d420c8674980f0f54603840c9c5b0d4c01a4c03a456300c8b6499181a2034c1d78990803f096c0a0801e9a9b15f46a64da199d24e4a65dce471b4232ea714c51d283937ae64e829a993737ac3024ab18d261a3435393928f0f2ac43c3800484cb0994a6a8c9a9c1f45143d94dd9a5ae3762128d15104a21c3a700c1490526369a4f9d573029607644f94715853a468406880d50d4e1d4438a4dd9a42a1c4242bc19503c249da25dc02f0976042c2b2485190ae2142241c4390906030c6ec43f9a83201340a880a30962030c1fc44d59c02536426a88e29c0715647a04e01935a034c0fc4dfd8e0a3f343464df7a81254c42d64df388e614da6f5d4d911c5377e30886469b3f138c4134c078d924c0ca42462d830216822c1c71f0afa32ba0b5c5cd0c5a160c0b5927a87271b6436e8c4483230e4c0c88c069a1f518c5d04cdf89c61812663cd0f19be11ec67e4c8380aa013414d469b8d3605b40ac8de48d3738040ae8fa4826b367c09a814f0d3531566289502987b03541324c318b8e053c6d24c0389fa18325fec1671c95238e351820d0c191896471853889170354a0b43a98c4a0ea424543939906331c1c98c3c97e3030406186b4877b30c41de83a317e231525f7cc03072e0e645f7415f8d261a44346415b82b6057c5fe41718e36344a0adcfe71cb2056c888415f82be05c46f24d218c6a4dac2018d209bb3112423b4db58de21a94a664d6fa46235ba6d9c29d016d122e24586929b5f05048004d79a202110c6a1cd790ac90cb66a1832c9b571834303810109ab13542804999a39e2dba0d0c1a1133136a680d8271277924164828f8308a23e1a6d0c45b08aa43ea481c9031ba1367e7c592d31f01364630f95209afb36fc1368dc09af3034c8f14429805610a246fcffb26f637b23bbcfff029e3e4a0d0c1a104e21dda424c84911bd35d68be9397268935ae11386570fb1352e29b92850f7532de2c88cb69947328c6864d499a9243340ae8fba9a9305c40ad8fc29a8b38ac2278e2881b7499c3a680db1de9350e6a18e2f08ba436a6a1c45f08b238a2694d0e121ba11348714d058036111246fd12111be394a67ac769161502de05b868e99df45f432a93448d230bb414e45058d1e1a44047850499a3096c3bb4919923239a470f82752131246686089192115330670f90af08aa42aa556d0b1221209ec7394961955a09d44b04aad9ebe053c7e1432d865a38c24f4c71d15590cb686e845b21c509de31e8cd084e75424196827304ee3922196ce3104fe4302195ccc11c610ca6195832913d23f82194c32d06523f9a195c32b21a5338638e8d8299af08e470b4cd1a9a210a2662d0ff04ea330686e845121c132fe06080d1041d32f6925820e8bab09fc13e82772105158e2b18ce10baa341265dce41089a390a65bc57b15e532d626a86069967040497d4849909239442298e4e9093115c4244ca789fe0862652d2f32ae61c42651d3f71a25140e2738d22879303fc28140f587fa10cc1e4401392a64a1420e908d2832013c0098bd30146030c07a8499233d2a4628b8a9107d616c25d3c377174d32768f980a309f6183264dc2f10e1d09161228e209697287c0948b4a873f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c6db4235807e0e2411a82bf06f61c7458c94ed16c10dee11a9492847f28a41468a10846b0e241c182bf046a2b2431794bb155d08d61c18a970e2e0afc1bd9307129218ac33c83f7174e121c5e586130936243c58d8bc72a0a242c5c594fd10b60a3418b884d047e08d4420882d0a22144c287867f29824c9a243cbcb161e2dec2bc84e086f70e0c1c482bf06f6121c297865d23f627a2297d4bb0e3a2e4a243d49306f708941bd8487173631ca243c37b152e089415f86130cf22ffca7e852f109a173441689b71186264448d8479090e19f448f892089c31be44268ab5103622421bdc2bf0e2e4c1c1bd8bbd061e47eca5d8ab286f7295c4da8a24857f0e2415f43799b6a2e3a15fc2bf06f233843ac8a97070615ac11e871d16322b1463f8ac928921ae43d2861f0d421ed48a0837b0f050de6a4982bf952e15d43158379057e183c4a483f709c22db43ba884d1abe15e4a7e460f8dea366215fc71707063b1415f89490c1e2cd451086db16ad183e11e8ac913a2183c6448a9d0db6356a15fca97239e1dd411e8623109a324437c82bf07f64bac29f8cf3190637aa1bcc57517ca4c1c4a48c3506f1183e19186a10dde1aac41d86b70bb222bc4bb917c86f32a5c1c1930702d625245e594fd109a1edc4038a3917162dfc5e38bcf0a1e06043c285a106f2183c3494623847a188a2bacc5719021bd43158ce10e3a299c6c3940f063a1ae42ba92a5044e39aa640d49318af0e0c1128c571736473c639cbff169a0c745104b9b8eea21345cd86f917fe39f262bc225152e2f94983816b0a5e2ffe4c98c508a5f53f45dc8bcf109a14343fb83010a5d2ef66148baf8b120c7259dc7c524dd2a5e3158a9695af1c6457d4a97952e00fa564c31117fd2a5e31a8a5387120922332c6cd0cc918d60548a970c6a294a349c47905121a4a428c003071d202e2de880a8a63100c2984635952e34b438f86348def16548ac46358c6a2a5c64f46358e3e214436e86f7152e2b2411d834d0f561ebc40e88550c6a1be41fd840329ce4bac2c14ac9952e2e52428ca9715711bde38f8a9715b51ae637b8b1916c21ae46bf448f8bba123c4284ac598fe24d471985c0952f317c1d54a41922230d44c9930691f314e454a95830a6d20fe093883e91d333846cb4899883a352a1a6c33f06990ade28c82b6908b147456b481f94824d521d5c38b07551f2637a836887570e241d5462f847647ec74988988b0b161418e452d83022e2a1d5c62f0a5a1f24a4988db0dea08ec40f839107561c745338d1d18fe0afc90783fb08060604a0793611ad1207e11d871d163247ec1878ce113a21a7c6bf47c987060894564852d0d6e1aac37780a90dea189c2ec89770ced1af61b483de8d7308f43e4462f815221cc0548bdb0c5e0e0c57f8c8516c6362c68f8a97187e210ca2a828d01264a1a317c0a90a5a0e0c37a822515921aac35b83230d3e176448e88450ced14b61c4852c8b1f163c6a6452d98ae1c5c296930728a2473c3ba884d0c5e20843d7921b07063242317c6350c5e0fec35c92eb1cea1be2296c757103e514437a852d11d220843d7831f0d7a39da296cb51080614b431a48e98c6a23a42018aec91d323e42018b3a903f2b145de8b1f175e100c47c852d903e1ff42c484030a5a23a262cc5911355315e0549234979b08ec58d4bc184761f225d9c58528192c9eabd8a76959302a437a867093635544120860690d7038443548a7996a1832429c50b2aad199644a868c8a67265c7158e1882732e849aa936107d604e2253cbd7026d0ad637a929f281a0c0415a43fd871629a2054c0a906c30e2c01f40a981522f341b080a88643096c69c431d82520ad649393fd0df102a605482b5184a2dfc52381291736316437c884d238a1fdc19042b581520c7401f83fd15d22ee468a838914fa34ec5a69455012608dc3d58799056a0a341c18c7287fb1b7405484a71756199464a8ba50df20ff442687f7060214ca332c4a715820c745f2803f0cca1b7438b8be90b121be442688530fee20a43348be10c2a08a434b925d178e142c9db83830f0a396a253c03f094e1b748fc87af10aa229a3f3c6151ff9129e51c8a0b071228842c484a68ccb0c7401f8a67292647e438e87ab15f634746c1879907122d84049823713620ad22b8c5db29210c7662f803f0712199401a80a916fe309418e8717189a291c38e8c3902523084566846f07f600fc3428b2b046e024c97a8ed70ae2315c6164665806a0c7423383fb01521bd438e8665281e361c5338bd51d1e1f9c2ba850d1c7635a2332c03f071219923f3c129299247e2332c31d0cca1c5c01a866908de0fec6b580a9007e1a143f38ac91416288454e8aa3094e08dc12d8571210a315c5444ac9861e16245d947e79a6e2ba468a8b4d14fa096c11b80931da91996054803f07122eac51c86851636196e0498e90863b00d437a8675063a1c5c58c84a518990c7637a8675006a02a48cc948d1ad6186401f86dd0cb61994191883b063a563232dc6f5281a2b2494f85851d15129635b86a10dde20ec2028f06815302a471980a91632196c252841926c219a401a80a90dea1c746708d7f1a3a35a412d847b0c7e547c36686c71f520da486444a5807e0e24252465d8e3a2c9a2b5c71d16c1129e36e89ab28a912960548e330cb602a401f86f50e3a) (ReplayFast.packedGroup 6 0x144444944858fe224621dcca0702462aea181c48507720c0a414ca8908662a723a8c8a90c621d4226ccf7d1e563d3c79e8f6f09b23d923bac12311da07d43ba477d851233bc2d0473190420c3c19f877c8d7f12a48a980ad230a108cab689f126a9192e3258a2d024a2e72325ca65024629b2312c63d0845178e5248129184d167634d89188b3716a47e64161828213147fb878913da4f24733907902c23e22262c44b10d253c42228dd70056052446f43a1986209fe13f8e02868b006496d431d863a0d1470384531c110d1622a845720f90c7683b8e0508be41e217ec3cf0c11060e85190f9055e3be20b8c2fd02e2060ca798b1c82e32c040c18b64828707a4454406580ca22040a1838b14dd050e5d2831d02e20d140328d110e2e344c4a481430f5e215474494fc828701941a28d11028618d41198123064d05c603289151a21050e18e81431a0e05c41c8819b068a019468887171a2624d4440871d07420e0c681801318ce252408f8e892a990e86032869f0ce905c60a18d07068a066c03283a10c320c7420e934902d208cc67d8881070605c218ec34500ca0c7468843a1868a019468883a1063b339c73d831c8743019468681431a0e0d140cd8013023e22041c483831686319c1ccc28d066f4abc9104171a42e319a0a1c0650c562782032c0651a2629342628a6f174a306c18783990452341c1a288ed0f4a1ec48dc8cf10ce62b8c8fd8d0d028636449a581df2321050e0b88c99174a306c1cc8345061e131453788ed0f4a1ec48dc8cf10dda019468986e1066e04ec2ce8cfb0f5a1ff4673886702b2050c1d044c580ca0e2ca72439980ca344c60d8399074632641d0c38318cd08a61148ba4868b0d0460d42298452319c032838329c908a611480651a260c449488c1b19e20d041d191b90f66471486b88b719ce0c4e08f862482e301940b84229845233c4189800316850c4e5638ba507420cec60d822919e20d143d287b10f5620a43c686671a12019468986e1061e04cc571825b046e0c4c19a83911a12306c571825b00ca344c64b82831a1a35ac67643a1845233c433385150dda4bac29c84111af21f5a1a2d4a5116e530c67342298cce34240328d1318361b845d2833b028208a45a18ae306270c3c12d88cd28a908a660d81410cce34240328d130dc22e94187833b04520ce412d8ae28453306c5d287b3238a23b45ab406580ca319c1148383193108a65718229068a2d0a114c065070a319a032cc1b06ee199c6848ae3174a1ba4372825b067e0c441bb898b130e2d843d587a5105246bc3d88313067201941c883a102821c3c3888cf10d2e16d42ed85e30c964b041148cfb0d7e34342cd8e5f1376131406c873096c30d045b0434598362e941bb9455046e0bec3d586670f1a0d146844b61aa3248845a1812316af0e345374465824611925a7c3a3062505fe17d817e8a9752dc113854a82ff08dc0bf4b418cce0dda59accc12152117c2298e1895cf1b24a3e4a4b83720e3a0c7c5cd0a2e4d54525818f2682321a555cb23168228546688aaa95c3526c2d64835844620d256fd0e10a8e3efa56bc6d30c723bfa563c38b06c5265e1368e3e83f707ec0fa8c8d198509be1378e1292fb1c8456d469396922b9c5da45e98d2625f22e2c9970bd23562067d0c31c96443477780cf222910b622186592306154c2e241c5838a10b2562c41900692ace27b8bf6887b10f437987d695532aa4a6d8dee8993030405f83b481bf037c2644aa9897a127442f489f913e45fa4cbc5e91add1e260a4814b002e56aa2a2d1090f123f642a28fd28d371a6c4cb8aa904da38ac2a48ddc955338642a48dda932f265c13d8275252d29ae0ed81dd24d1295e0b393c302ba3c3251fcda71e1228fc6718dd4947f3c24ac58dbc924324847e98fd51d3e379c7e84a29a162442413690e492430564514469b924215247d88a3f1bc1055634d815494534184764905d1bce417a31dc63b12312896934875f0bb23912508caf1191632ba4f4c6a10a95274603d807901823fa24dacac7161925de06a925892b315ec1de41fd97da07f40b381531bc9084e10980d12451254e1138fc5059510a600b8428924338ac849413597624d743af401f826a30445708a6b19b2337400f8cda9217096c0a08f0c90d3111c22280c310d1241626b86b49207254c0544901ab3a2a8245cc04f283105960b28b0a833b0674808819d1d763ca2210c42126bd224630e82430c7d216e3668f790f75009ea35802687930f2423b4841955232ea416c4190a6d206e30c80b6858b0b141ef47b7809e514a13ec5b5031217aa13cc27904f91e1631586708eeb46a40d5475982f222e236dc12915d51ae65a7812914451a4e11d823916250d6e349835506b62e62349d51115bd17562ea8bcd155d175611c823d15811566a008fec84ff00142ac82af1ec509f67a1827f1b7d09e613c827d1b8909be13785d512b23832137c27904de09f471143f3a8d60fca346c905120519f6a358c6a8cbb4d9464182d88c5f161c8254623809e0542281cd850a063442309d3f317c9183e56b8b0c8bbb27bc3a7857981f612e220bc0a1082e0a6a16cd1cd05b24d922bac511007d15ae6cf868c8a5f1444a4545238bba5502289c2d7120114461c5837a89c300b4a0243ab84920eaa243c48d17410dee62f8234857f)) (q (ReplayFast.packedGroup 6 0x156c6a4403191de432c01884c3097e262c8684031a19a00c40258e2502da35240b3905700e34a2c7a9404b800e1b2c368819111de432c05d80f901ee012c85d90570bfe01c42b383e908d20c6488091d70c821bfc385869d21a101c600386cb0da204542ad94fe8063030c06080bb21861d4c76f800d20ae03dc45990bb05a600c4020c1cd03a240748838fba806338940198081000e064406c874d04de088c057400da19a02fc0b181591ea6478c7dd4007800e38948668d4902ce3d4c05f91e2800f4334006819111de432c06c80bf01de03dc76f90570bfe010486284a3000e066c0d1819f1ea640743a281932192165425e8b3b1bdd001e0778edf11de432c02090c50946001c86390cd01ee415c07c90bb001a06448d587470fe634cc868815908da00c42ad8fba8083001c863800d01860fa4234842c800f03bc76f80f720ae433400688ef219602ec02090c50096001c24d849f21920fac43b955b2b1a166c2ca901d033e070c0388185020604242fc8fbb0aba0902038c76b0fe63542003c8ef219612fc07b905701de3b7c866800d032202fc07587ed0fd61f4c3ef873f13063d4c02e8007086a15042a4891480bb03bc76f80f720ae260c7a980d9017e025c02e819b033e1654036c1932039010607b905701de3b7c0c888ef21960364251803d01d61fb43f587d30f961cfc4f580cd0082025c7dd85291ea6066c10a405d81b202fc4c180971a4e0efa006c8ef2196433c00680378be64332006c8ef2196433c2608191006e431c3a98edf001a415c07b80fd1c4a42ec019800f2192127c23f886b05ee3c8a007c0f71c4a00cc07e90bb00da23bc86584c10322036400784e91e461fac137873f107a0a9c1558986801f03f485d808100c223bc86584c10322036406180bf0936128c04f90c5216e0fac78382cf092619e4007920b0f2a1d2c74b81cf00e1003e15582cf07d601841489373042e003c842894f0a4a017406f81cf03a640740898fba80bb1f4c21a85410a9e48e4aa88fba801b01b4040806111de432c260819101b2030c0e4800d01721d2c3f48893241613a4712849b093e128c07c90c9218a42ec0258473084d003603688ef219613040c888931c4a03e485d82d3059e430c85b805d0fda1fac3e987df0e7e003486483e7093e26ec263847d0a9e40742ca8fbb06fe0662006c8ef219603640608689013e1d6c842822126520034153837f04ae026a04fc49b0946198c1f590c480bb064447790cb01b213a424d849f00ba4322036d0d1013e01b2076c5951e0d027e040806111de432c260819101b202fc16a80ed0fd21f741be81d300e340747dd81130289017633187270ca629da01bc8ef2196433c26088cd006e43241f883e51dbe03bc0798e2521760b54167805d21a242dc3f686630e76027c2568c5b218a09bc03843e5a19e233401b90c911de432c26083e50e8e1fcc02e806c87cb433c466803721920fc405d83e51c4a03e407b90bb20ae0b5416790d1216e198c344849b231e1d6c4c190851ea63ac41108bbe87cb00dc86488ef219613041f290bb01fa237a1f2c3f103220b54167805d21a242dc3f686630e76126c4fe82f71079095e0cf901c806f23bc86584c10f8a1fb43f5873b0f961f7c39f803700db42ec07e80f90ca900de47790cb05a60b5416790c321a242dc01b8edf09da37bc8d585950b2e066c12b901c806f03bc71290d1032223bc865806d218a00dc24e807107ca33fc203827b10551f160c888ef21960364274849f093a3b7c86280f321760b543e248cd8012205676f875381de03c432ac8df1c4901760c888ef21960364274849b22b2064447790cb01da434432a89c72ac238a45f8400991de432c86784c10322036404080091f7601740e987dd0ea61fa440a84e90936127c86491590b2a16fc305c5472199002647790cb219e130406c80c3018202ec004905701ee479c71290bb00b6182c1be910720391f1603690d08c17064447790cb01b21fa427480ed09464344276c06d218911fe712803300b642ec04088ef219613040c880d90182127c43584e91e460a9c15587e904de42dc1be80e5272640741bf90c28013020447790cb219e13040c880c109da150430587c50172016c00080091c4a03e485d88cd2192127c435847f054e0abc1558679210a4ca485b48cd80b63894236917c8c17064447790cb01b21fa427484a3093e4314864917d219a11a446644eda19e072404088ef219613040c880d909da1f74a6287e90b2a13a424d849f13c113b60f5819111de016c712846d0c1626020c8c8ef2196030c22590cd08be11642298e25218a431c07c80ef01ee0fa403690bb1dbe415c22090d10bfe150416a89f1219e06440e4918309da155c02e8fba93e323bc86590cd08be389422990c708b2431422580f720ae4c0432cc1591f750efe7a987452191064647790cb219a1164862845f1c4a012c22990c707d202ec18c80f720ae17fc22580c308824b8c32c806d01f2182c1df83df21864c8c0c844ed91de432c260808101b213b4a62849b093e16544f0d15921910efe05f80c101760c641df442787d6198c2498427216e19e431e93732109262e03690c68e8b066c0cf901d021a1d124c3cc5b216d245695c8fba91df03ec71280ff11bf224c82b48cd82da3892449c16d21992206477921a90cf) (ReplayFast.packedGroup 6 0x2b720e3d16907a649a20e1c2c90716107431c853f0373276400741a38d5603ac3c8860d0bb2231a0cfc1b32aa5065e20c934d00a6003a0c9ca85146229447328a86832310cc0b0418f80a656820c2c5e3170105ee888910d08ae392a0b8c6df0dc635920b5c61b0c7d05a66318e4a8263055c55a8aa7047a2b2a088c5a716062d9c11b8bde82130a4c7bb40eb8416080c35586b701ad03961c191d681bf139c61040db92462e42066cc5f02c9031e092812316f102460488a68817320243dc8e48812302e4066930701b60e2405a809116fd02d635086ab06461bbc05a409195820e2406d80b917c235ac12d80bb0716024205dc6f51c5a02a2048c0cd1716031c5e78a390302317c05c80db0c324c1c0488bb915624c743f28479032e4c9478f88090c7a213c80f852b0175036e62f8be5019a2e2c0638bcf14d22dfc1fe8a390302036c3dc8c6107122c6a06dc0911772213c2c480ba81b305ec05440c7818e0e2453440c794d202e406380a916362eac048838b147250ec32d40c7a92629a406386f5071605ac94f40c7818e03361c18a68818f00fc1c58b8b16fe0c5c36e803f260e2e2c5f28091177224441c48b1b051a1c745ea85cd136e230c5f086b1132218545e3891b0a1611e434140bba9fa4c1a05ccbdb0a2229a2048d493148202445e78717031e2fa2048c6f5253e29a404883fd0c6a28e44a48bc70a1e2a5c5ed80b91012213c62f94fc81732eac05c8be5229a0e0c296409187fa02441bd8bda812302440ea8c351506317c37c884b0f622f1c1c58387172a2e2c1a38b7e812307545e3841d012205a45e7850f006a28e45418c5f186a1be4426880714d202e61c18909171611e4316409183aa02e461a80908173317c05c409183aa2a0c62f85b9179e004c08f841d147219f4a0c8091035606a40f98181172a0e0c5c540b9817208d45ed40b98a2e402a05ac6171cd222bc79b90872b1e4e4c70d855305fd017692f805c815f395c13a90f8814f555472b409f8692000204dd1072ae62b8204cc46729e1025e55e8239162d023601f830510de09240b88add21cd01c6100806d8b9a1014179871080bb0c1c48f92e880b719ac242404b84d21bbc752404184f23d147b4827b1b8d00ee2f0929280732bb41908c28806f165424c403389a6488a018c66b25c9002631b8bd6800f07741074001800e415c0008e251a9243340b380708003000403d800908ea432a007c133025e044429b400980124794004800720ae003c7a991f300620e2450440319a923892004c00720ae00c40008009218a457c71290cd02ce06e47a9403180020024862915f1c4a43346a481671e4a3d4a006c06f00c9002600080090896116c03d8e2480133b7c25183fb09ca001c82b8031001a002406392c7006648a2004c00720ae002471284a3006e0a9c97f87470fe6217c2f883db042500de0039057258e430c0048e2500b603840408001006e066c8d5873d060e0b3402087dc806f001c82b92c721860024712805b094603840408001006e1fac3f487df060e0b3417082e70fba039485b90d103a20734867867b1f7640744b390c8806f217c2f88cbc8067430c045808d011e0e0c80e90b709660dc44a2400d8062389476f90bb00661f2c0188e2521763b7c006803389461d043f087ed107a1d6c69982a70556421486890b70442316c176829f219219e4275400da176389402d84a3007a0fec040800720ae1f4c39d89fd04de09ec0068f5300a600cc01b90c71a9255442ab8f30806f3d4c003905707c612fc21b80cd19f2101c37185290a821844098955126d206b47dd8825203a072c2bf8dde80673d4c0858d4880633b7c000807b08da43346f390c68013130c26090d111e6433a003c001112638940038fbb029a49247a94007800e3d4c0b190cc800f224c71288370003205401890cf000e415c47790cb0bf613040c880d9010200dc27487eb0fd21fbc39f87790012029c04b8001007600cc05c90851c4a464c85d82f90135002601c8f53000e415c00480bf0336067c036403791de432c2518037218900e647790cb0062433c00390570bf613040c880d90072068c02590c5006e533c04b4037801223bc86580c30936127c78390c8800f001c7a980f7001f3894006c1672199001e05f80c1018621c476f80f71c4a00cc0048031219e001c36586d1032223bc86580bb021e120480e81cf001a003c111895d07c20934123862b0c7a0a9c86284a325fe0ba4203400f817e030406188711dbe020407b8e25006603f485d88ef219600c486784c103220364137908513fa036c157873905aa0b3c39f90d1216e22b404c809f2191003607e90bb017e030406188711dbe03dc712819111de432c029805504de421486289fd055e48cc97f40098b2a23bc8658031219e00dc006905701fa03dc3a98edf0062433c02e80b5001211fc863800f2191017606c88ef2196064401890cf0982003482b80af000e16fc2a0805d1f76045488f40af90221fbc277405d8062182c867404b8946533c8d54031a19a012c82b8031000e1b3c36580bf02b2071c7dd404b817e03dc7128031000e1b3c36581c71a9100c602580f720ae00c4863855b0cb24332018c031218a03bc76f803d11de432c251854119f21f443ef873f00b9012e01890c511de432c712804b218e43346f388148097))) (q (q (ReplayFast.packedGroup 6 0xe140d780211176382c2e788b310e20b2c9aa82a50052321a010c2bb00420f9c1c683890b8608441c288e3001e03f400c8df8857700841f3838d0712170c10883850c06003c0fc8019054a490c165402187ce0e341c485c30422008430181f903b20c0a0bdc17b05760ef45ec83eb2a9105ee0bd80ce87d7256415d4303a2aa0e141c6838925ce0b2c1528019005204bc29c8ae707d5095e1cb8bf880430f9c1c2838d07120e6c2e182110be2000c18184950762095c20d860511c603f416592ad054a00a4120812f00420fae1b681168043112c31a85290cd64a7401081d484af0e241c683b107ce0e141cd85c3035e084424a83030c6a000c058825707770e341c48303070a000c1f88add077621241f543f1a2d2326a1d8c3b104210fae6638c6919fa060481b43e7871a0e242e1839b042221c40ee83eb01420f9c257860487d703c421c931b0a7d0f9e1c6800e835f222c0d780fd1b990f960c986f529fa21348e2832705a9072611b8b5283273a240e481930afa35520e4cc51060e0f940cb41938afa064c2c88e870b1e31441fb83e517ca1bd40e48635150e08cc5fa8123001e0c9c1fd89ce8327297c7448c5107ee0f940c9809087cb0e2c2c141938c56314437a81c90c6a08cc5fa800f07f64e2c12483850afa048c0c943e18cfa0fe21eac5b7151d0efe338916904ae24b21d9d38514b62582010c9190a6616742c988030f9e26ec010437f9232018c52b837f02a62342031c0631afa09ec13a8f3e876303dc471437f94ae4d5a1becc45086630b21bdc5150fad0dc6490906310b23f5a1b3c07312ae4d3a1a7c0c301921a9401d434d861e50ba1a0c025002a091a191c41d00260b24029800e833f4d5428b819f090d0c86308834d047623d2007c00f0a7d0c6668784d4860f0b2405442ff8b1a161c69842f991ee0ffc2008a7102462ea217bc9190a66115c71389971c290bce164867284af0f641b1400980aa51ac097800928c106e636681b883ab2b341798aaf05fe282c12b8ac1012a2bec099879311da1dd457887ab0126145440e8ae503aa14dc4c28afe85e70e2417b427985e62c2a12bc25707060bda12bc27904ae4d5457b4257812a2bec569825705f2282a12bc09515f62b0412b846484f3025413c88db161509e604a860f012a2bec4be8ae904f20e2c505427984f22b040cd86e906de0c1c5789291067605e46ff8af6860f2b04094809515f615b43ff87af11da2b3217fc09515f60be6390838b15b5095e12b8acc85ef2b6c04a8e5885e7025446d417f869e05fa176ce6d12a50ba6039898885c32df4647424d81a6093216dc115029105c636c817085ab02445f342d380d636a2167c04d19390b3608589b0853f011c60142778d8e37f2062c0c511f5093606a8c14848b015c13b41f1912209120bcc1290a1a0604500893b1955025602c8adb012a035e02c8adb01ae45a402c836281af1c7c58540958e362c3202cc38b1582016406b8179023e2b341a088b70f4a1ec4187809515e246e40368b0d074609e202cc0d702f2047c5058acd068222dc3d287b1061e025457891b90dce050419c82db0dea0f042f888c515ee143c13c8341116e1e948d781812a8a28041d185a103e2016439140959416035c0bc811f02662b341a088b70f5a1dc4a3588c90dda14540ef92eb049a1f8c3eb812f0ba22bdc73f8029126202540c08ad28523048ca3640d781ae2ba4585871f0ed2236c56d89490521035e5058ac102462c2c62f871d0e3e162457d8adb0ed20a44a7180d715a632a457b429194162c2c578857d1506317c56081232a9a09e61c18ad282f32b34505817915822bc40a0834111da048c3d687fd127e2ba462e853f1e261f340d2c3d9147d05e6505934b2522095c5748301158222dc18787ab0f4a1eb440e87710ffa0a440f583d3034a4b640bc8b0d21d21b8457b850d23761cac2c38ae30cd609e2148d08f15ee46ec2c38ae30cd619b44968b0515fe0ecc5724279960a18443368afe84af0d04560424d8a2a4d2c0ef91e1231a159211acd811875085e2c28d30816b1a843778fc901690856a2a8b0a84270e0ca05420f8f862c32106c9772591075e2c38d34835b27bc03d95270af1027e12d809e831b34c4200862e831723041a641378b822df2036cc4f00d901c668b8a8a80db0f5444785cd031604dc10381ad290a16bc364806d0a2601c209bc18b180e062c2fa85cd1d62223c0c6840d0d921b1c2d594850c0a2ca448683b10e26391453a81370ce1074e38f8be68317074c2e69269031619c20e9c5cd1652076c06b888f0b9a074c07182f309ba0ed4811820c83a7076c0c580d7041a0e342e680d7287e02320c5c0d70b9a074c2d785ab03ae1b24388851f00da1014186818b256a27920e9c5cd03a6035c38984050d9252140ed820f01ee22f2107c0d70b9a074c20286c9290a50fc1b3925d26e2045a0e9c5cd09ba074c594888f0b9a222c071927b2909074e060806d0d92521406888bd01af173430281d30b9a0f5410483830406246c447891d0e26082c06b86a70e221b24a4291310056124c00b930312b6026c27b8db100ee045a0e9c5cd0706034c0e9953b09a2241a0e9c0d30b9a0e0c1049435123503ae0758c1d0c1907461c5940a839f35845f3940b18961e4c1c58aa0839b355c9c38af283974d2405441c98a22) (ReplayFast.packedGroup 6 0xd361a6837d80f601e40618cb0869b4d6c1a692ef08864404069837d0266478caaf437d9eae37047af8f5d1eb63d840ae85f31e1a2aa488385971e3d0d36015946b1b823d7c0b6815d1e5e1e84786428599e2356c1c5806f050a0d3412d837d2a4e01ec43487890faa030407b82691a52058c0a98fa086fb047c020837d04ce00a40a481a486fb38c40b181531bf627b46ee434d96f6048c522428599e201bc6ad838b00820cec142834d06fa51ac222834504ce0ec412d8b7b148a30ac2c681f5069238243ae83dd238a51c448c43b1868a04cc678819f1c621bec94d858d001238345ea82c915dd0df60378dd30b1a1bec615825b1b8209a4ab4835f997e28fa1a6ccf12b3e549c4f7807b12ae01f443487890faa030407b826906e20c0c12d826d185616347a743039eba3d7c22c8f56850b2f1c678806f1ab60e2c020833b050a291412d830f27c608dc1c48a18850b3954678806f1ab60e2c020833b050a04cc6e9858718461b9412d834d1b8204d46758383074631c2142ccf100de356c020833b050a0e241818b24850b010462e8cf100de356c19d825b061e23b49f187ab0f4a08cc11b878d0f620a1417a83d900820cec31d8383026a0e245988b4f16b50d260fa835e867f549c4ab853e867324640b1806286571e8418cc1151dd50c4e6228d891a6e08ec09387311a41025e0e480971785072611d81c8860708dc19387ab0f1a0a0c12d8c2c85e7059c6d242bb82c60e9a152c30f0dca1ec4411944b06721924284813b085d062e1278c2d03163552127cb2517822d4a0becf5d000a3d6432f8f56820f08ec61286e5061e096c9b5881910421ec43c787af06720a0c0a780bc81cb042c0be8bd6819f4bac28a853908ce0dea020c041020e033c8b1929101ca0a945bf8bdb028219b41278064854b0394020810722c61bf45bf814103aa027c1a48e6d2ace3ecc1c485d4849f10cc2bd84c51fee4f247c440e580824a445e3404181ca041c06786fd0d924a440ea824f0082096c61683551eee14dc612813321aa0e1c5fc404181ca1bf4364853722c6033c0ea824f2b4a01047af424f83aa039408380cf0dfa1b248b19291071614dc0998041045230b42b98c248083099c73682691f8a0064060916d0081090e7a48f4f08b23d32114c25b067e0002072c0e5071208a2072c107019e458c8b480e503aa096c19f800104ce39b47e2838b003200a409780408453090c8b19291187e2cac336863d045253c40ea837d046e0d5484f424387f6041c06781d50c0208ec41087af03f30d5419340e5a6163dfc072915e833f0cac6a2845d08ae43620bdc445088e00b461e40e581ca0f7a083c17b22c645a40838d94817b0cfc05e417b87121bf4364817b0a6e14e41c58055025e00a41279163053e099c0ea826f07b6566c30682f3196505ee8b18d3702f6458c9488d5b298e31120c1cd5d188e34e46858b070a1615bc19f88fc82f7458c5f04139880652a42984125953e04a469c40cf8626033c8b1838b0b31041e38c8d7e819f049409c819b06260ee40838349019d041e37e811f0d9214e409c819b024a033c8b1916902f62bb412d80010cae09ac5d88e6d04ce3f141c1801900520f7c1c481071dba14145a88ee3051a34f20bdc13903360494067916302f6000412d83b882f7195c1358bb11cda099c7e28383003200a41ef83891dba14140bd8699222a060c1d18b2e82f72f945c48b4b0746549209cc125019e1bf408f86c922c604e41c5819f0cae09ac5d882671f8a006401483df07123b742828539142e29ec0bd869910b9067e1c58125019e1bf408f86c9033e000412d8539140d067e09280cf0dfa047c364853902f728bc19f8a0682730e2c09286fd023e1b248b485391501049606786fd0272049c09285730282027c1a495671fc104961c58125140504e6093838b2522049451840cf87162dfc0678129148d033e1898c2480eb2f6c4008c3e80430844001839b03da033c1c28075174207e401085c3250204e40bd841d135905ee1c68003027201540978389070a2e8464d86b302f64c4c339417b920a1a1c3758bd682730e241c68385000614dc00781390d9a3de418c4075871a000c1c48211073607b4067807503ba1a8c40f915315ce14da03ac1f900ea0e241c6821100060e6c0f680cf0042170c1c2922710e203fc07e824307e245a437e819f0a2e37dc9b08d0f190e1bac31e802917e22374137948102f5090e1c4836283f30e24001838d073607b4067838915ce14e20f6c3f30881033e01080cf03da20ec1c281f9121219ba0fcc0cf03da008441d866f004220ec71741f1975a34645e88c6c8273003c05084b6819f0e241c682110cee023c56e80210b860e6c1c2920906da48a433a81f1006a29e40548ccb1e0e35ac25282cb0a2e37dc87e813904de1a2406741f1871a0af4121863d0fb2216c0f8928f0c9906be45184cc827318d493e90fd1d0500861c683890422008429f81af0762000c29c851b0c0a09041c48138835f0e24108860322aa07e40ec813986c6045a010c021071a0e2410881390c0607e40d78847064655f20d7c38d054904e61c6802107120e6c09c926b04220ec40d782a5832e211a0d7c38d28d612641c28a8d0712000c2208363007e0eea09cc021071a0e1409c935526c210744234021871a0e242e1839b0422)) (q (ReplayFast.packedGroup 6 0x3dac22c8f6c80231bac0088e6f00c61454055934a80c7062c333866b1a0e04cc03781d71ba500460c586670cd6341c02091071e4e04cc00883890492018c306860725ae005c18c81510ca2068403786af1b7d018e1ee832b0ca2018a008c0410dd6062c79381330cce19ac19d801107ba1e8465f85211dfe3a9403140118266341c0ce801125ae3bfc21483190d1a19440f28062802304cc8838d0726ce500c0c68521028a004418e925b0bee17fc7c8419d8266441c683864f0ab60c649b3814500220fc40c6cd31186e359c17f94a68317199c08f934b11ed032602780550716062c37586670cd6063428a934b01920dea0c6c0410676019418081330476063449c8a7c831b010419d823b24c61d741a483270f5a1ff40c68e55071255da0c5c66b001905b6099837b0a2a032632780ab97ae2a540974055809e19ac678806f178e02ac02a804f0cd6199c1c58389049208ec67880c91b7e048c54440c9aa4e0c243ea833f1caa1fc485590a5089a42ba055c04f0cce355202ac04f0cce3554020833b009e1bac3338bc7023e02ac1fd866b19e20e2c02a812f00de043c29a884712ae4f2411d92631b46376c4e9878b07122f5c8c083d307ba0a0c592865106620bda055c38b009e199c423866b12ae51ac67880c900de02aa064c04f178e199c1c481c88157387c70b844f08b238649548e1c80a3526c16d86d2809f013c3368a530192010419d805100d60e24055818b1ab50456099804705b102ae5bd8bc5162e3ccc5e1405180820f5c020833b019201440558115279227b4115411580820cec064805101560f6431d40ab84d6099c73682691f8a0bb400c8029018205248b68a3516aa093c58b4051809e0e2c336805104ce09a400c80c11345014652991e50192013c1c58051015604549b2804d05b104561c580410266033e0b68a3e815705240a58017017e268a028c0c9071601440a48017071202aa028d1e50716033c665805123de18ea067c04123ca0324027838b019e04540b6c3dd06fd045651f80cfa8d6120a064c04f0dda033c06440e582ba3eb413a8fb080bf017cac040c98192013c336838b02660eec0729107022a4794039847508da000c0ce8004822b0104072910707760e0c1c581330192013c33686ed2ad2000c124806307a249346e481450052005c01581030a420454a9586d302da18a40cf8679043a09c43b39469034109c66dd82711e3905b66e08f5f02da3cba072c3bb071604cc0728a3e833f370c1388f4081cb0eec1c581330192013c33686ed23ca01cc23a846d000a0394001819d84920674357819e833b1dec08287871bce0672072d10701c9067e7a78f4d1e92379c7a540e595ea15a2064c38b29860c02027c38b050a013c08f80c901ca01f4074934f0b32192c063825b065a067c977838923a903a631e8672818f031c5218127144d039600180e523ca032408f80e912320dfc15d9453002e1e82074c04123ca0f7407980a3002e03a4926814481d3047c51f40e580820f5c00180c9023e0394074837f00f601e406080192b2503a637680c901ca0e0c08f80e904fe00a400b802b0a420a9414e82a300f2569c32580d51232110c36985330c32115c22788f71df6335a072c0c9023e039413f811f002e01e448c82a505e6569a152c5210a7109fe3d08145017e01ec115c339074d03a636881152af603a4a7f40e5823e1bb407295a71db2054c2e340e58a2a4d3c2b382c70ac9032608f826b04ce39b41348fc5003200a406080d100f203240a282ed26960e84ad3404f850a1bb41c580410676013c129813526ba09ac1338bb11cda09a47e28019005200b411583450706030406880d500f2051422185670ad24d2c284851d0b6a1a3c06482ed04fe07f41be80e5069a488450f8a1d14261e9430a82a486fb2c3c58883a3163d0d36072831114022cfc9e88b4681cb2c8459694dd165d032600180a2809f0a14376838b01ca03241dc834d06fa0fac02794ff0ace04541d9404f809e010437683b90a420f641c480a3017e0f9a1f5c6ed07720d341f5806286fb01041eb837c87e30bfc92d43eb87ae01021f3c145147d0df637683b9069a018c1dd83e70ad21584368837c87cf1bb41dc8003263a4b5c51f43bb87b201021bec6ed07720ecc28a837d0a4200148838555028a1e846ec80d101a60e0c1c48607232e092400886b5103608646518aab1ee20aac7b343b395ae53fa1bec63d256d0d36acf952713de01ec03c807d0faa02fc07b8017028a05f61b8826d1e5a3d3c0ac8f0a81930a14376838b02fa0df4064417da8d604cc22191010a2a350a064c2850dda0324001817d028a034c221838307e905f6015931d0886497c03140e9aa260512064c285071603240728041147e0f4c1ee81fd00c60ecc13a8dd31b720cc4074804f24f103a69ad8dcf1b960014250838923aa4bbc2598dd108b23042064c6ed00824b8c1f480c901a6137c0be834d028a159428a80e900c60ec61ee8a3e869b14842b281150bfa3bea0bec34500aa12ea072c2850dda0e2c0be83b107d20d340728cce869b0104a93834c87630104a9386ed07720d366e08f5f02da05747978f0d07ba1e84031863d1df505f614286ed07160d340be83b107730dec09943b1808237047af816d07b23cba0bed59f13de255c03e87d51ea200140be82af1e7d) (ReplayFast.packedGroup 6 0xcc0ea801102e639543068219019e0f4c1ee8227070604d417681fd074204541be4173808204cc0ea801100fa39b410c8a3f0146242c1ee8c130ae6067208acb3d298e2c8a051c0c70b32096c0a08fc31f7e3ef474d8de71f8100ce3368a53014600cc1dd80110a820104098866b03aa05cc0ab811482e70f5c2ce415787160d1413340a38776391a031c06302ae072405186ae822b00442a08131147d00ce1dd860d09fa001c019410584d2035473840ab9e2209b47864063934e031c2cc88f704b63c0a00ac1570282068c00280631e2215cc1578b14800f001c00a91e50f9a0a6c72a40a38aa22a6a00ac015008200442a080070262069200ac041002215040038131071205cc00a81d5053e0e2c09982cf05920f6455989c502ae4fd44dc8b12800f001c051838b0229028e00391e5002215040519573002a2f542bb838903aa0e2c0c3818b017e078c900916d00f6041400c866b0cda289c1338a370156472a0c5c0a3000e0e2c0c391e500221504ab9801517aa15dc1c4818b0dd201cc174828f09b604142f38a2711ce16940a08be50706265411f8fca83172e1455285ed22be136c258418783ba41c2003c0110a8201040519573034a0044020801517aa15dc2a080a32ae60e240ea8187063645e42f281ad0492001c1c3886500ba246409a866b03fe2d0405591b2800f09242a09573000e062a0d6c38b038604ca0c3c18707160e0c09984870645061e1c58389049200442a080a32ae600545ea81d5026651ac1a2818b26c60542051c38b014600442a0809b002a2f5440f8133030d068ead3823911ed061e00880410aee0f2c1ec926902da16ec0c393d51479028e1c580a2833f00440208bd50aee07542a083dd038e17ac55640a38022010400a8bd50aee0e240ea854101464f24099834510720b2408a818b07ba32fc1318918831715dc4e286af02ae07d44ba4115822a255a051c011002a2f542bb8541014647943c480bd02da17ac2db86e928ee28cc42b810482db3e4c7ff814d20fd02f6008804117aa15dc0ea854107ba32fc0e3927522de17ac7f48a2881470044020801517aa15dc1c481d50a8202f40518a3f056e4d9429f83dd230e071c220841d0bd615141248e7304f642c205ed2f30292052c9348029263a03442f5826300d1028e099801117aa15dc2a08a3f038e17ac3bb819e802b0e2402080bd002a0f6449640158716062c05e8173008200442a0813103aa06b400a80d5018613cc453807b07ba1674113826300320d140518a3502da269c59a81231429005605e80411b6202f40eb87d5071600442a0813122ce00540998a3e802b075c05e91670faa06b41c5818b02e600442a0813103aa090c9b0853f001e0d1400a8673034617bc068924d04c61672121c0110082150405e8131071605cc0ea84a907060f5c4328ba10b3a090c0d18134848717bc0688263068a28fa0ebc0bd00820f6430641c984761abc0ab85510d2506b61c580bd002215048be81ad0c0a183426f92b3041602c45dd41ad808200442a08309071602f40b9813103aa4aa4a35924f019d062e0088541017a04c41c5818a826327b4098418b808205cc16481330cda06b40d2417384924c741c58041248e00442a081490cda01f40d240bd8712072405e866d049102f60e48389071605cc05e8011031a075400880410676079411b95a70cda0e0c0c541c987120e2c0b980bd03aa00442a087f103ae072411582431e9e031c2cc864b0866096c855817b2115090e11b95a71ede09ec1368dd318fa3d7a115c66703ca087635781570f262be20f2c3011e9d07260b983890022150402083dd2b3e49340e441d780221504020931d00fa05241d880110a8201048ea82490cce111473687f100fa4c740a481d5033a09146628dd31bda0f6467141c9829628fa0cfcdd31bda0504063419d8c9625846e9418d8ae615dc698418b846e08ec57c8b3313522d220b9c0bd2b49053e0999379071a4c7205ec38b029e0d1405e889900a60b2205ec38b029e0d140088541279202f419f82b703aa211c0a88389138a05b611b815727ea2d0a0a8c1d50022150402083dd197e461c13184410b39053e9aa838b0a7214fc20e8389049200442a0949b017a0cfc0ea816d02a2055c7a78fb5029e387a0b6d3f50492150468383770ac617a40a08a3f04ba3eda0a8c57b0aee305a05ec38b0179039618786e70f8102f633691cd0712092436886c9002215049b293c9023e19ac0ea8115068a099c05e815101ca055c2bb901a81cb00442a093c9068a099c2bb80e482a30754008854100820f748c394ab0b390396020824903aa004448c83dd02820b4c6f640bd808219b412481d500220cec4438c39017a1eb43998737028205d40ea801100820cec39b81411f3e05cc1ee80e482771e4ca638d30826355cc30340c99d4e3f5c119924516be0b2a055c141027604c480d905324920534031c2491e323d3c0a0813080ab05e463f404f870a31fa008c1d50716013c375866b00aa004403189ef00f6255c03c8367241202fc00c8017028a39bc72a83c301560e0ca8540ab8a3a45240828a3880c7018c9a58301015601bc031934b1ba6161c5dc40ab8cd62e92031c6eb02d9004602a804f0cce19ac1c580c91a0e062c008959f2a4e01ec4ab807900fa1f5406080190486098c181826d1ede)))) (q (q (q (ReplayFast.packedGroup 6 0x540f240078062009c00885410082007c00480230cd61fc4375800703aa016c1ee804729364dc416d8149029655cc65281bf0342193401580d300d202cc2a585b2808f01040ea8027019d00c601380110a8201040ea91e50062052406740318012075400f80110a82008c8f2805b000e005c1c591ee804f0024ad240238012569400885410046009c05e921100e604d400f8009031a1e248f2800703aa0e2c05180051e323e3c7af8f851f120ae4040813f028204f407084a3007a12fc1f18c1f04aa096439440278716008c908801103aa007c0048023031a011c2368041067600440ea8007003e0024011806b23ca15043c4818d004e0f448c98feb243a03e48af80470cda45b400d803107ba01e2018c5410b6a00c48ff936d00c6028c7ca82a7000a3c647c78f851f123df416f8962804f004400f8009031a1504011878923ca001c0ea806f249245b48af92010032006c1338027006247fc1c58187014605f47af4027804600440ea801f00120634023846d008200440ea8007003e008c2a0878900120634023806f22be45b400c8267240228a4924866d00ea066c8f2833b078202c401385bb022203240a08c4c80eb48442a0878923ca11b451480b101463e242a780aa80df00440ea801f004600240c680470a82030406180fb01ee2a94134806f00ea0e2c33680410022007c004818d0a82008c3c491e5000e075419d84e10856112403cc0a324b6009a03ad5630cda3bfa037c0c104d2007c0088541154a030c0ea8023001206340238789145201bca0381332ac611240c4827d016208ec33685c480df008c03980c104d2004400f8009031a150455281d5004603dc07d804708da19b40208011003e00240c681d514521504011878923ca001c19d80b106e209b401390590bf6438a023c5410f124794a93807912ae01ec03e959f0faa48241848019154a0dc40b68267016209b44fc8ade8047002400f800703aa0044020833b004619b403a80df1a623fb409387f50f62011c60b80e51a01011e2a0806f280e109402340df808200440ea8007003e002437d80230cda01d42a087f109fe037c032813b27ea05849b882db13da3014414953725e1037e011866d188a001c004801100ca309461080df01e901d62a087f117c22dfc2a0819100c9008e004802317722f6c0118be10022008c00f8009031a001c30889bd1755008e00881d501d201d4011804100120cec0ea80e9020e01d60048d3500820cec00881d5000e007c00480270df601d486a85b50b763214a3b8d8e81d3075400380090625009e5ea8d310a16009c6bb8d1b0476049c09c40278dc6008c61b8fed061e050412d8c9280471564a14400987160024011804900e6003a011c009004618f452940238012010437d81150c72008c5eb924680470454004863900221504003801f01d2009c02386670046207c29d949b147e32fc8c381c70922209c35a8ca30ac6092a08ac009108e14fa074c0270cd619b44238eff029228fc8c384490791011e3338445194d002600480470a7d02f62368308808f00240238023103e03a40088541279202f4a358009003e001c0ea8115138a08ec0a8815702e619b401a844509fe1ab410c8563194636bc60d4173822a00442a093c903aa008c40f80e9017a271411d801f2995055e2a086670cd61714683857b00d1054600f81d50022055c1c4866704390456020834528d600442a093c9003e07541ee8cbf230e0544131866b0892167205ec01f002215045ea85eb0aee3ffc0a08a2703ea41fc05e819e8167150444d85bb07a9002602083d700e6010400f8007022a02cc37d81730cce19ac004918506be098a0b9c01f1f5209a429a835e81670454039801f03aa0044059863a822b00442a08c5c816715044f6918701661672023c047001d03a60208023079649a2058ca291f6a153c855402380820f5c0088541003e008c28b8b870bca1464058821f04c603a41a2853e816300442a0801f0046145c2f2831b0a32146c08a8389016104560088541006255cc0ea80e90b3a492429f403180624aca074c0110a8255cc00381d500e601742ce81350cce19ac355918504c502c612492470c7a14fa02ec4672565008e020803300221504ab9800703aa14dc54a853928d604bc1a28023152216c41c484db263a0f5c02e833f11f202c46b5859c80bb1504335803104ce37cc2ce4023952a14e40978023068a14dc00885412ae6007c00381d522f2179418d915f25360024335846704ce0e2402e859c806742f454a94150a71007e0208db100820f641c4801f0c1a00cc45380070a020304008854118ba0cfc1c581ed1b56075408a866704d2167498e924701d214fa08ac01f0c1a00cc45380070a020104008854118ba0cfc1c581ed1b56075447c82490a2e1674a6c865707961d7a00fc38b0066001c008854113e600cc0038011003e199c21181150c96031c17c857b12e10456019813300ca00cc0ea818b0021007e019800703aa00442a08115061245f4223817b29e211146eb80c3003602940998541003e01bc9fa80c6822b04cc01981d5002204542cc817303173954037417397463394a638c1880df01bc2bd8dd2822b010401981150faa04cc0d24115808204cc08a91e5034904560998033000e0454a4682670082549c00381d50c4a033a08ac0410266) (ReplayFast.packedGroup 6 0x5e00b805e81bf005c39240ad97e21ab448284d7015a048206ccc7f0e3a323a067c5d70ea103260378d92817b1ed48d781810efa4caa059c2372a4502c609483c70649027e04f92908157028c6b940959ae602546b880a3a2d2027e003836280471c740114095810e01941c18bcf013a272c2888d6d0e3a35a404a8026813b0d0c6194095812a264c6a3409598f62f3c119921b0f5e21542be832e810f1c7c65c402781b2009c05486cf0d8e186c5db84f9170502060408a0c810b38dc338404b8dde1ba46c986f10daa1b1c36481d506aa312c6b0825b061e0e241b282291762089c025935d04ce0e1434780d101aa1c4c014802d0eaa323c6cb9575028e112419a903521d618547ed910d0f6615341b9408395e628345758129135215b45fd93a90ffd008e5ea8b930045020636d8ac280632b24018407f9b2631045678b8117f608ec440942880f7027c0a08ac3141a0c3c2189445196e2bac4168ae280f325b419340758e3a35fa037cc2f179208a45794027a75e02a200ac19b03d6009c2af80150126036a035d21b13824f4a034c06d05260e7c8838e3880c72eb451d80931639016e65f886280af0f641b5405185aa2a0c3cf4017802e1c7c00b897300a214444f14051802e015c4b980511392243c1c5889700d60c1c4cf405780ae25cc04180850466243c1c193e112a9014600b805100da1c744eb4057802e015c1a583431149015e455801706ae23aa028c0170e2e27ea00bc01700d1013e11b9286802f005c02788e0802f005c0f98017010602040d3876f0f520144455801711da2292028c081010a0bec02b80510565015e0f9801680a3005c3cd8771010602040d34017802e225a027c01700c6014402d8051009e018c037806300a2000c041808100ae25bc4b485b70a1e07d44cd405780a2000c041808701021c8402b89ae80df01bc4e1406b8106021c040880480b701e443e405193ea01ac374804f002e01fc041808722d20e14313833b0b6a0144407859f111223fc4a6812300b501461c2801700c6020c04087730f7e014403d901500ea21b203dc083010221e403ac1f3034d01ae03a8017113a018c4bd804f139a020c0438081000626fc02bc50f03e6141a028c8f1202a2502027c04f00a201d41c2895e809f0144036804f00a2018c1c2806a80a301d400b805100ae227403680798e42223202bc07500a2015c03c807b26aa047c48b8083072a24f203dc08300da2f5403d8395125501ee036812317a901e602b8083010201e40368bd5284634c203cc05700ea27d400b806313ba26940b789bf00f21ee43fc893e80f301d480a891680af01d439080518b2a005c031808300a221f402b88f080eb1c6c034c06312e5005e4fa8063002e01a2039c1271a6101a61c38073284a01a2039c38d00fe020c04286e900e6520c03a807924d250fc03d902f0992038c8038cf701060214255902b0bf6275a03dc68904a101e6039838d00ea01e467b8083010a06ec80381bd1e42058c8164079a9061ba40418081210e094434586890ebe07a4ac388a910ee169404e85e71d5a3b042a9941b21be3ada03ac0730dd20e3403a82510d1250fc3af83812b0d01d603981b50102021403c85a90332097c74e810d00e901e6934954b03c20ed203ac1b1000a05347634073871a01cc0da8075071a1ba40418087010a40a412882eb0542021c041808520520e3403a91a10442405c117908720421ba412880730e16411c0dd8661201e40c413690450bee22fa03ac38d00e61ba40418087010a1d7c03a9029207a421c1288691212a408411081bb0cc2405c807903104da0f144584075871a06d4039c6e9010e02040428ee510f6094403992690ebe046c84a88ce80e7020404380851dca0c3443d406f8e4225aa035c721128101a64b7871b13b9005e1c68063002d01160db898c802f01ac034866b00de01cc30380170366078c0228475147d01161c3811303324fbc0a340178c0e0e1c3358075037a01141f79359002e006c51f807903ce051c9f784ce80f3020c0438df480eb279c0418081010a3abc43d90870e4e3ab4760864508d63ada039c4f500fe020c04080850c0606ec0d882010f223afc757887b05d6232c7598ec10e0627ea037c38713ce020c04080850c1a18143518207037606c4757887b0c62421c7608ead0c8a3adcab093ef22b101ae4878069125a02041c381bb14962acc0028127133d01a64878387008201a4093805b1286161c0354069870e0104041808500d201cc46a806f128d01ce9f7838726964bac52581bd036618348a9887a80d30e1c020806900e601fc041808711ae234c80a805b0f7a047c40693550a72236436493330b4616d431388e480e70e1c4aa8083010a01be9f08237012901ae4878041024e4cfc02d894d128201b438d895e80d3020c042896511aa251c1a893e1046e22d2031c00713e9016e9a3901480af5084148405192d625ec036896e808f0e0c5fd4041867603340208e60807714444394031863e0b52013c1f114e5008e18f8bd4803f17545b14015966e288c58e86b92a8a2d72008c057009211da004c34f0de224bc01d86a713a9001e011866b000e274401186eb000e194402080270022150402881a4800f008c3338a530716008c33580072b3e00442a087890062009c00f80090fe2199c0ea83890456)) (q (ReplayFast.packedGroup 6 0x1ba46c686e9002a033418786e90dde364c30886f100462bf45798aeb0062020c56a81150f4a0c7c1c694f280631ba457586f115e62bf41c3808112f1008e37486ef0642364a00ac6e90dde1bc45678c3b185e010411d8015070e01fa00acc27030a01e2004c0090dde1a841e7870e8013001c33880070cea0e241e7866d00460024102803b002201046b583690706000455080310bb6400c00a40319b26044c55082351ad600c4037403b8022364c02087111ad60da4378806f000208d40898aa100631e4c6254009804650dc00880090062397c53580cd1ad60da400081cf046900c61c4802300620e2c247872d0e26177c8d14031a68a1f6467482d7079e1c4a011d43703d6004437f806d0716080c1058e5f001219946b58023089619b404a8d9306d20334037800100f6044c52481232a8a011a011c20b286e00241e78a25010900461c4805b007601441c5801100460e0c112802700aa00c403440558026063c02f403180a2008c1c18225004e016c1c5809d0dfe112c95f809500821bd438e8a67281e0154a494027971e174c96c83cf15a1008e02d803b00a20e2c008803100be0e0c01393af032601cc62f94fd109a4714032809100b22b24a398022804f00ec30b805b00a20e2c008803100be1bd403980270ce9017e0e58903083a0f82018c011007601441c5931d0062491c0094031a3aa004401d8051013a016c44f8247083e22e2008c3830076004405a80ba80472d342c28a20802300ec05a839318be027401187110722014401d94370022016c02f889f06f202d411994930dea09e40188ac90f5e1e9c42a94fd157e03ec2c0402380a200eca1b801100b6027402f889f06f2186405a917f0a122ac423c82330dea1bfc2da80410046477404a405f8076004430c8051013a00641c5841d2b3214fa011c73500450046028803b286e017c008841d17d61eea008c03b0c32027402d80b100761864028838b013a129c02f80b5075250dc37a80090a42030405f802f009219d427880110aae1bd41b4811680bf00ec30c809d263e1b4a028c09d0076016c054838300a218645588895164e45648bf86d316ee3f3441a84630e29014602f80511292064c01d8383015208cc62f809a80a3017c1c1809d00a2175c071824d05f901461c1803b00be02a4119805b00ea302c1c5805080eb01d402f8383044a264a03ac03b0c2e0e0c054809d00b602c2028c93500a1017e02d805f070600ec0548da123aa2ddc11986ff1c66038422580950cd201d4286871d1a61017e02d8383007602a46d091d516ee08cc04e80e91c66017a074d31d0682064c28a917f01d224a429d40b1a63a02c2070c6bb00bd01d605482330dea524c4748b190fce01d2058c89f01c2542a04ec38b01d501460c9809115920144084809d068602c461240518122064c37a80510b823972075c03b01e602a48ea803b01e602a411986f10d92016c075838302322ddc31e853d023e317c1f24119807603cc054805b023503ae090803b01e602a407586f100b61bd41b4812507064e540668118824b0f7c3848606824303ac378803b01e602a410486ef00b61bd48ea80cd070639e40cb811902374e4c6f482210d220eb40634119815208cc37a8b7703260c0402840f3807603ac37786c70dea0e2c07983530dea18fc3db829b0ce903ce075803b1d8a0e2c37786c70dea03cc08c863f0cea0a6c1b482c480631bd401841198dde00ec20a8e78821302441a18a4681e70eb41d7870918c903ae01d86ef01d602ec084805b070636843ec8e5f23aa2ddc38386f502320da41ef810101e618f425c411980761bbc07580bb263a1bc4084814700b60e0c6d091d516ee01041c586c920e20f6408c410980761bbc075805b017647541c18da116ee01041c586c9021207641ec92750233402c3f28ad9290d0426075803b00b60e0c37780bb1b421f649268707023103ae719805b0de21bbc0c986d50df2212c37a871d292623a458c80751b3a38d46b440e3a8f61c42063c2770e2500ee1c4803b0706089443394f7075603ac1df409b8dea53f442691c50061016e02d806d007500c6018809080e7064c62f94fd109a01cc53340859ad619d437789e880e71fdc37a8d9d281e310ca49406996321c74a498a670686085c032405f926a038a02dc06d0236017c08d86f500d2016c119806d0e3a524c6988359064e249c4d5405f8e3a01cca49405b81520e2c03680c7083e0e2404286c91d8a017ca2983cf0e22169402d84b480bf046c05486f5071604cc0638415083e01b402f80850a4a026c08c83cb0602042204dc06d0dea0f6c8b08e00810b1bd405480c70c6e021404d41198dea1af2042c6ef0109026e054838b023601b437a80c7026601a4369809b079e04642d884ad09c5026e054838b023601b437a80c7082a017c20f809b0e220da409083db22c20372090c13307be061c08b40c78152046c37a8069071601b431f86cd0d8e148c02f81210e2255cc3e4863f0d8e185c30e838b02661bd41328329018e0426020810882430e241e783cb0e5a4bcc06e80ef0af1046e183945b071218f41c595a126a10456371885282272e0412d8ac2820f04940c140fb808246da064c365019103d6208816a81d3014ca3740e593b25662071d4930b823902070d1d5263a149a03ec07d2a4e18fa02fc5711bfd) (ReplayFast.packedGroup 6 0x1bbca4c86b7064a0e443d587a510621ed49e9837501220a240dd894a832f074c5ca408f811e01520c5c607114e064a09cc015013a015429b818b28e9011e8ea804680c713fc09c81c7224d016e1c4867107161864413805b03c22b1471680350d0a102c51581cf00c5016e338861907160e240cb84150706016c14d80c11cc5065e338838b07121a1406dc19700d301a406d41e188de00d20ecc0090e1d075e94f83a3062e266467a80cd1d865152034c0691201073e0c4860480e3175c39640699332024c084406381b65034031806900e10736020813310263dda0e5c23719e90726003838b0269071e89585972071071638d8cae8387005429c41bd8c0603fc16e809c83772c9c51541b9830e053c01d41b7889613a20dac44b081106c6225843480cb114c03241ad88a201920d3c45500c9069622b80648347116c03241a188ba01920cfc44f00c9067622f8064833315ec0324195886601920c9c5950bdd06462ca819480ab16c402a418f891a01520c6c48900a9062e2e580548313172402a41878a3a01520c2c0411339060e020951a80db174c036417d80820a020bdc041050d01761f4805c82e70104a8c416f908201920b4c04102d105b637f8b0882d701041ae416580823a520b0c041156d055e020826082a337c402a414f8bb601520a6c387019a43541704141a81621d44c9938c802300446c640638022018a038c01100e1036e00880da827f00446c9413d8022538209dc011274504e60088502826f0044437413580220b42098c01108c104a600890fc824b00444fb4123802227fa090c0111a55046e0088d608233004463b41158022334a089c011168904260088d2281f7004454940f380222a82075c01116dd03a60088b7281c700446c240e18022366a067c011191d03260088c4a817700445ac40b980222a2a048c0111b2d01a600894c71895011e207816a807716b402a4023808e362200ac51700a900461b080e3012207540088249002a008c11b8c5f0aea1bd409988f706d23d12011c0150022317c2ba8a1b175e2d2200ac0110492032431a4011819e008c05d8011032e01a2008c0cf004602ec00a81d5002208dc62f803b0fca03843d48ac901721c5ca1d8aa31a822e3469240b98076008c30c80cf0dea071402a8717281a32445cb80b881c3486c72e8326802b0e0c0ea8023019e1bd41b28d6b0e3e005455c4011a9d200448e740c780ea19d2059cb6905f63332054cc85074630fa01fc0750ced008e0118361007e02a403a80688153038c01f87170076075462f86f5239e36649c6838319224a7c15a80b303260afc49b403f81c2031c01f8389015208cc38b803b18be47540488845032653ec37c884d238a512462640e181c2038e1c4803e81c30d8401d871700aa031c054943b03aa1bd48e787571b322a8c626847b0126033c9c88e6d04b63b848ea8496819f031c3348068819301d4a7b40c7807615d491a40b78f020152058d35100a902ae6298054814316ac02a409d9c16015204dca0f147902562b78064810f04a465540859a7e00eca064083847a0c9a040c21908ee0192036c06d0bb2033a03fc26f03a901ee5e9889880f301b402a407580ea001c57391cc80eb01e4041807500fe020c03a852f114101d603a80798102104c29b81b926c901d695f8083010201e49b180751b0e1e0c3c24075a57e4d8c02a807b0102020c5f3807500f2010455094f316de323c5cf88e881074d94559804d05b202060e89365082606f414d407f802214bca2c407b870e1974109407997ba31046bd8d570f262a6203ac67d08265064050800e80471bd40118d8680e71f6c33a406f8682091c33a82230c4101a60328c5f00d200ec11986f50e2e4a7ca7c8c4d18b250e2034c03f071653dc183803b18be019437a8bb30569016e8cb80b680ab015402d8cb880bf1634032405ba9ae016c37f80aa80b735c438f8055197101661b18e5280af100c319853080ab001c6b880110e2e35ca002c4a70009014622c80648097184419940479b161a646c74031860a4242011c011281500561148ccc80131ba416a80310046005403686e90daa0024008804b008e0e1c2c48051046600d41fd8055109a1fdc4ed808680ab277c37c405195720d0c09b404b801200443788575195a002401185750e3e00448f48c08808f002400a8011004601b437486f114ba1c7c6508ab902522b74a538cb880131ba437786750062011c025801500da002401a840b08de09dc3024009802a012c0188047004608cc03680090fb20af42c591d5018d00263778d6b286e1ba46c986f10d921c1435286a70082181c10081eb0012015c064807b107e303a025c04700620054363804b082a4ebc14d926b247a181c382868e8097005402380310dd21bc437786c7026238b403e8369029e045a023c6e91896008ca6386e90de200540368d2f0dde364c0e68c2e806300c401dc011007d00c637486ef1b26365c30a86e9002a01b437882d50dde364c6978c4b28961e94018821516dd00c637482d5071a012a011c0230dd234fa011c01129cd005600a80110dd2502a00ac6e905aa1ba469f80150dd21bbc6c986f10daa07546258d61061e142c011836f0062365c30a86c50f5e51548bb40318dd2312c0ea86ef1b2635ac114838306c9008e37481650de2358486a8c8e802b))) (q (q (ReplayFast.packedGroup 6 0x11601e803f800a00fc0044043807a0014004838900ea009c05a8676807b0e0c1c480090006038408d80cf03ae032201ace53223a06b48904027871200243388675083201d401380350d2e04c430c8ac50fb24d148ea923b044227640588a2b01aa0e0c6d940358cea009c01a86ad007a337c02d40358cea00240138671006a361c03a934d009a011201ac0090cea19c40138043006a11ac6c38003105a293c3024043801219d403a80270ce20e2c06d403d804e361a01ac0090cea01d40138671027e000c71780910c2a00d407480bb0226202c0a84035827e00243388e2f0122185433a8003004e05c401a867f105e20cc40b879d0c8e00f4021929f03960ac2021c0090ce238bc048813f0c2a19fc41787a9004e0abc94f8cf5039207e201ec0910cfe20cc3ce8edb007a3bb41368cf4807b0bd41594035883218ac001852905120a2c01e8edb1dfa3c0402182a900c20f8c0da8eed0f8e493492f87cf01be040c01a8f05099606c42a781471d5100d60018034807b106431580030a520ab415590a7215a426c01e83e3249a497c0da87c70f9e42cc21d90b5006b064c0a840278012031c002401d81a2470a008ca7f0315002600880e30e320022008c04f006a00741c5803505aa021407980cd0706033c1c480eb0392049491087a50f6a435408d802700ae00440c3818901222dc401d40578f6a14340c080bd03c100760278035010a00740e9811b05aa033486a401d806a0e2c037867100ae02ac0c4801c80af03cc01a808500de033c33886f305aa0494286818100ae16d44db81cf019a0384380808680af03cc16a81c9019a2802027c035071200d40028d870716390c034400981c2002416a4035a71a00240cb401d830e00ec0509311087d004630c818f016e4ad40af856b045a01ca004c005003a013c1c48383001208940134009806a0074027838300f200440668009023204840bc80b8809f0044027806f0235013e01a801110a2046a01ac01d07160044031811a803b0744109940f0022002406c8127019a48843d287b50236007409380cd24421eb43fe887f02f203ea00ec14f003a06e2008c011281e004406690d504260362008c05706020014027806b09ee18242da8035010a001427b8079019a3fb45f994450ff611e4360881d176e12c499c801080d7013c2a0803500ae0c040e6836b060204cc00480050c0e183427d806d0bb2229c03c838900e239540ec8383147e374c0c882411342003498e82e709b1015e1c58056809f00d42a08009009e01ac104808310ea189a041c541006a01ac1048005071a033400485d722ce263c0d78083026e43da041c20906d901ae00483010266073403591671f1e020c9048dd28107069c0d18f8900ba3e12035c7111652076c8f6404f809e082402bc14d0109013e00284f70c0a16d40f58079006a0c040998f8f010a17c4066849b21aa3fb45f987f50ffe11e425e91af0ec21dcc3d78bb7234e05d40bb801101ce020c0db87eb0ec61cfc9bb883d035500d62a08c54803b1d64388400580d60e2416a808d033600741888035021204ec07580850126013c048800500ae0042027c109011a03ac049801d051a07540278172811b01ac1c580f2806b000c08d82d5011a00d40798793019102361c5806b81ea00d609280e3132604240718079003a0b54188811b0a1e04a4075803501e6043c04981810f46071c0e481a901221a843b680bd0ce100d608d812901d6038c03c82d5003a01ac0e4811515ba023404880d7051203241a387b3238a52bca1e8011046600d43ec92b50d4a03b206bc115003a03247078346811b072408a817f03a901ae1c5811b025203ac0718079003a0b54188810915ba48843d587a5106246bc3da806b012211ec14688852a522964340406b80d6046c094801d06de1864637808d2ac235d45588e1a811b0b5400e8add24421e9407180790a1e04fc371955702521eac3c680eb01ae08dc09f8add01ae0c1409b817d0c860db4879406b823604a407580e300f2143c00e82d50622042400880cd027a020c03587af01221b5c09f810b011904a61c4838d021f2b7408a80e300f2007416a80f3026a0c52085c1c900f20dbc37786a10d6e1a7c30f8391066e0a240dd869481eb17c4a054005801218643428004803b03d406781090216010407582d503aa08dc1c380f3003a1e5c3d48135064d042e1c1813681eb0e141c482e0818b0e2404fc36322c501ce0c387da80af08f4201832528661eb43fe805680df0e0c0a0406390ea264a001c09f0006079433b4003a696018c001928f013e079428a80728007027c031805303ca1454001812b00dd018e0f28063013e14540ef812f021e01ca031c09f03a20e2c04f81e500c625241c383b706d604a44ab815a80c7042c28a92df000603d4031841d025a00d488391e325ae47640698765096d018e04f8369021607a437981e5013e07b40d991e325ae03341bd80c5013a1bdc03141ed83da07a496f810b0de624ccacc41ed83ca027c21041e983ca027c33a41e5813e400c338934b0a2a10f20f1d097033a38420f0d56b0121074e1c180ce839f1c34354892e838f071c03c925d0392046c064850f0dce073c09f897f01220e2c0798181012602f43b681a8839f0724a4c80b5072202440668398838f126c18881c900f20dbc0088671047a) (ReplayFast.packedGroup 6 0x2a49c38c488047011c038911500463f92018c00900e205b40469114805b0b8c048401580fe0bb2009c01500690026004801300e2013c0378b0d1f8a000401e8d948013011c038806f005a004c002805300c23f14045808f008601cc04d8447071a44440658be300ea0024083402d802601c40378b0d00fe011c0298fc50d8e0004016800d00c6040404e80430ce60b947bd8385058601ec03b803902c20254042402d808e01fc009807100de0144032802501f2568c03b8d05222d004e03f8012803301940cf81a5001a43c48aa8e3c802701c46ca809301320bbc06a807100de099c0168013003219cc2218047008a43ca00cc07100de43bc87b8267005a00740188047070a1124ab287490109004e04c82ef01aa099c0168e6d05e201c40378b0d013e0a641c282ed008e1124ab28013003a006489291151fca44bc011c549010900660118be9007e086c648401380320354060807100de2c34339807711220e340b28013095e003204cc269012701c4586806f0002096c0388c4c8103000405780a70c8a409a018c07104920444018407f80c2014a036c2731cda0592035c01d0045011600e81951ac500a60ca9120804b00a4012809900da4482014c02900a206747264029a23a068c729402580ca069c7294015802a393c0d09116802b067c0d28e4c802701440ce80651c9a4a64727400398f2000a002c07100d5000e0148003017e051402a80dc800700b40618003088201540234003800a030407f80f70102000ca99863d01fa09a402a807e800703fc00980c3017e000c00a8605040e02c200ac01300d5001607f80f7010203c407e802d0052009400c8061008a54cc002853907da005404940b183260d140e140ab8006112494e85190a6d00f612d8c4c800f001c01e40a5800e02ca051c0071d0902860038a10813f001c107409d800e083204dc00729dd0016002800715cd024e0038a4a8123001c96e408f800e25da046c0071369022e00392428113001c0444087800e122a042c0070779020e003833c8017001c0054079800e249203ac00717b101ce003915a80e345a4002406f800e0d6a034c00717dd018e00392e680c31bac002405f800e298a02ec0071801016e00383b680b3001c664404d800e2e52025c0071819010e0038304807f001c66a401d8cda0012009c0a30009003e003805a801b00149488041225200347ba93c91fbe05640ae8e51245641a2006c16302ce054c8348e5123a63f7a004c007001e19cc001800d06c6014c364900b00120e1c009400f800e027c002400d801a003c01f4015a7622574165400f802a2a5429b81c30006003c00e8471245645b4912860d154a00ec0868860803b012c0078b0d003a001400380150a6e01d40e180430422332c1cd85c3009a19ac4598847068a07041b1826e803b001c00a8537001e0074acd955c803b003c00a85372b360054025800f152a070c5868007000a01d40018847025e043404e8aa5003a029418582cb074e19ac135400f800e00540218003161a01a400782112aba017c031404b800a001c025866d002a010c001804100aa003c02f83cc809700143368068807f001c002804b0cda0c141078b0d008201a401f8055800e0d8a025c00d0096001c0e18015152a0444124918d0a6e0154107830527ba01ba02ac00708e248ac306921d2aba083c8284031800e01041078030809700340e18015152a0cfc47c812f021a01540c7941f000e0924088820f060a078c037400d83860e34003811f002a000c586806b009a14dc14f82cd00ba0fec006806117321f0c038400d800a005429b83fb161a010458f800d0cd619b45b5804b16cd0036003800316b62c340208199001a0162030c3fb161a0bec0308071800a001c0018b0d0082368c11b83270f561e340bd8183001a094c33682491ab20c1434d806f800e0924088820f060a4262036c19d1c9d017e0cc805f1aa501ae00392f880d3549c4ab80b080c700347044061800e4c3a02dc71b16e9015e00381c480a71bf4002404f8cd60012026c0070c0a06f43034007800e0012023d291000901163338004807b095c60640379bc6393c05380338a92356a013ce4b222206940d0910d29e2442a010c0411c96427413d90ee80230014003821103f607da007c0050146001c1c280210c1a181c2da8033004e00dc0c5801103ce00f429f800f0a6e047c1a280530a121b2442d86fd067627140aa930f008a28040ea823b1909011604d8045072e2952022ca050476298201ec027000a10740628672806f005402a900b0d7e14da013c0050146001c010860700661834004957d002a070c95c813911f22a54097861917ae1bec06e4013873649f44d686a30325002600280a30c1a55f40c54005800a1bfc0134005802600f40049285000a048a009c03d0012004c013800517a6216c8054013802600dc08a40438116023a01fc00d1c7900de009940b006e01e40134037806e0014013403781d600fc1c380430f3201140048003007a107403a801314f204dc02385dd060a08cc0b782b10c460a2425b84d1006e4a949c64045818e0022021c7ab070e0b5407988ed019100fe009938d007a002400282d50026033c0018add02360e3c63a823324361e943d88347019100f601f8027a71a004e0048027007a001402180450dde185c1c580e50025)) (q (ReplayFast.packedGroup 5 0x752006c041003243da004c009008e015a003c0010006010c020807f008e375c00380a121e5001e020800300fe011c6eb91232242014c36480090a8e16f47ee93710075000e03f81d5000a0034003804100020084007874f0682475498e8049000600ba007c0070002010c0208047001e43dc0ab80a1014a0414014400f801a001c020804700ca0144007911726de1812007c007001a0104a938020800f00040048043003a092402081d5000e175484880a50e36012c190804c801700041248043008e025c0509090800f1c6c02c40018082011c003800101a6052a000c00f008e001c005801500fe002403895730292052c9e4802b01a2022c22483850d6a00048218f73011a2ff2000c00102d2020403a400f808e4bcc003c00b002601fc00a8071000e021c9518011001e0752008c08b0135003e000804704e600442248081006e356c13a8748800f001c009807100fe01cc0058015071a00741c28071022e056c423826f0119001e005807f008e001c00780ab089200ac00d8066802309bc00e84e0801f001c0f78004800f005403f8006801701fc00a8071001e022c039809b00160044003c385000d00462368012800f00040048071000e011c7ed8913221a00cc888400ba3ca003c047808b00e2026c03f8073002a000402380090d864dc48e98147037e1d0c015838500161124489871b00bd003e0098015008e01c4008808908ea11cc00280530d961b1c00793b3125a105c25c91d32456077425882c11672136c118811d03260634017400f800a17c40098475001a11cc236801d00220a9c03891e511060b2c30686a30c0a03dc3188025001e474c011400f80e200940068013002a0004004800f05ae1cbc4d981b7002e1fa2007c015000201fc0048071052e0a540188075001e01e411d8950804b021c0a14017802e0e741d2805c80230124008916c800f01d4046825b000d008e888910d1dde442c3bf8fda8023004c239801d1dfe11d423682a7008e01c405f80c301de03dc0a3838d0c1a17b4008401380fe004c02986730d8e01f2009c07f008e00840068dd70026005400480710ce618dc31e8053015a1b24011808b013a020c04d83852016009c0188069010a02540b5402380fe008400680471bae004c339863d002a01c4137838500b602340134021808e009200ac07f002a00b4023800900e2099c5d88e6d020a4d74ab28299070a01040188023004244bc03690a12222184c4f7823b003a01e2011c031001201c489290f3213e4434309827b0476393c03c801d13dd00860188047001201c40118613006a4274010823b00d627ba01ac075010a028c34c8543003a) (q (ReplayFast.packedGroup 1 0x2c137909f2aca15240c240079086007a002c007000900260008042800f000c00386031caa011cab980dc800f0004021807f000e00340048195014a) (ReplayFast.packedGroup 0 0x2a8001000a0074124800308ea11ac004807f008e0754003804100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30342 : (runProg 6 (evenMask 217) (s30342,get4 s30342 0) p30342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h56 h64 h76 h84 h90 h91 h94 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7291,(R u1 Z3 1)⟩,⟨Z788,(R Z4904 u84 84),Z788,Z788⟩,⟨Z1726,(R Z5432 u91 91),Z1726,Z1726⟩,⟨(R u64 Z2473 64),Z6784,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R Z7485 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u52 52),Z5020,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1895,Z5570,Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),Z6889,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4284 u90 90),Z7713,(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R Z5181 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2079 u120 120),Z5688,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z3221 64),Z7021,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z609,Z4485,Z609,Z609⟩,⟨(R Z1499 u125 125),(R (R Z5325 u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z5845,Z2254,Z2254⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7326,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4934 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6806,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,(R Z4122 u84 84),(R Z7527 u108 108),Z292⟩,⟨Z1073,(R (R Z5054 u56 56) u120 120),Z1073,Z1073⟩,⟨Z1931,Z5608,Z1931,Z1931⟩,⟨Z2862,Z6909,Z2862,Z2862⟩⟩,⟨⟨(R u12 Z441 12),(R Z4332 u91 91),(R Z7750 u108 108),(R u12 Z441 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5208 u91 91),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R Z5744 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7056,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z657,(R (R Z4580 u56 56) u120 120),Z657,Z657⟩,⟨Z1565,(R Z5357 u90 90),Z1565,Z1565⟩,⟨(R (R Z2320 u46 46) u61 61),Z6715,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z7189,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R Z7379 u108 108),(R u1 Z44 1)⟩,⟨Z885,(R Z4953 u91 91),Z885,Z885⟩,⟨Z1813,(R Z5497 u91 91),Z1813,Z1813⟩,⟨Z2613,Z6831,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),(R Z7584 u108 108),(R u71 Z321 71)⟩,⟨(R u94 Z1110 94),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4371,(R Z7827 u108 108),(R u12 Z503 12)⟩,⟨(R u12 Z1397 12),Z5253,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2189,(R (R Z5787 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨Z705,Z4620,Z705,Z705⟩,⟨Z1606,(R Z5383 u90 90),Z1606,Z1606⟩,⟨Z2424,Z6735,Z2424,Z2424⟩,⟨Z3610,Z7222,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,Z7439,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4985,Z943,Z943⟩,⟨(R Z1839 u52 52),(R (R Z5518 u56 56) u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2656,Z6858,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4243 u56 56) u120 120),(R Z7614 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5127 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6965,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4420,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1414 12),(R (R Z5295 u56 56) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2236 u108 108),(R (R Z5814 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3439,Z7104,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z4674,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1659,Z1659⟩,⟨Z2444,Z6753,Z2444,Z2444⟩,⟨Z3665,(R Z7253 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z7297,(R u1 Z11 1)⟩,⟨Z800,(R Z4915 u84 84),Z800,Z800⟩,⟨Z1736,(R Z5437 u91 91),Z1736,Z1736⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6789 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4091,Z7495,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5026 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1902,(R (R Z5578 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2761,Z6893,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),(R Z4296 u90 90),(R Z7727 u108 108),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R (R Z5699 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3256,Z7038,Z3256,Z3256⟩⟩,⟨⟨Z632,(R (R Z4502 u56 56) u120 120),Z632,Z632⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5336 u90 90),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u12 Z2258 12),(R (R Z5854 u56 56) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3506,(R Z7154 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7337,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4938 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5472 u91 91),Z1762,Z1762⟩,⟨Z2556,Z6810,Z2556,Z2556⟩⟩,⟨⟨Z297,(R (R Z4130 u84 84) u91 91),Z7547,Z297⟩,⟨Z1077,(R Z5059 u84 84),Z1077,Z1077⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨Z2868,Z6916,Z2868,Z2868⟩⟩,⟨⟨Z459,(R Z4342 u91 91),(R Z7759 u108 108),Z459⟩,⟨Z1346,(R Z5216 u91 91),Z1346,Z1346⟩,⟨Z2136,(R (R Z5758 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4590,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,(R Z5363 u90 90),Z1579,Z1579⟩,⟨Z2336,Z6719,Z2336,Z2336⟩,⟨Z3566,Z7197,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7388 u108 108),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4964 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1817,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1817,Z1817⟩,⟨(R Z2637 u52 52),(R Z6835 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7591,(R u71 Z326 71)⟩,⟨(R u94 Z1119 94),(R (R Z5089 u84 84) u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1993 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6935,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4384,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u12 Z1402 12),Z5271,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4639 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1616 64),(R Z5388 u90 90),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2428,Z6739,Z2428,Z2428⟩,⟨Z3633,Z7229,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,Z7448,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4990,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨(R u116 Z2695 116),Z6866,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4254 u90 90) u91 91),(R Z7639 u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z5670,Z2052,Z2052⟩,⟨(R u121 Z3045 121),Z6982,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z562 12),Z4435,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5304 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2240 u108 108),(R (R Z5820 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3447,Z7118,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),Z4702,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,Z6757,Z2450,Z2450⟩,⟨Z3689,Z7262,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7302,(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z4921 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1746,(R Z5443 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z4104,Z7512,Z247⟩,⟨Z1046,(R (R Z5039 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1919,(R (R Z5585 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6897 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7737 u108 108),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5194 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7042,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4552,Z646,Z646⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨(R u12 Z2262 12),Z5862,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7347,Z35⟩,⟨Z859,(R Z4943 u90 90),Z859,Z859⟩,⟨Z1771,(R Z5480 u91 91),Z1771,Z1771⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6814 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4139 u84 84),(R Z7561 u108 108),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5071 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5624,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2874 u120 120),Z6922,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4350 u91 91),(R Z7778 u108 108),(R Z488 u76 76)⟩,⟨Z1358,Z5226,Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5771 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩,⟨⟨(R u94 Z681 94),Z4596,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1594,(R Z5374 u90 90),Z1594,Z1594⟩,⟨(R (R Z2346 u110 110) u125 125),Z6724,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7400,(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4970,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,Z5509,Z1822,Z1822⟩,⟨(R u116 Z2643 116),Z6843,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4198,Z7596,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z5647 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6941,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z549 12),Z4396,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1406 12),Z5276,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨Z3388,Z7096,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5396 u90 90),Z1637,Z1637⟩,⟨Z2432,Z6743,Z2432,Z2432⟩,⟨Z3644,Z7240,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,(R Z4062 u91 91),Z7461,Z164⟩,⟨Z973,Z5002,Z973,Z973⟩,⟨Z1857,Z5542,Z1857,Z1857⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6875,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4263 u90 90),Z7689,(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5162 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R (R Z5677 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z3056 121),Z6993,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4458 u56 56) u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1461,(R (R Z5311 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2245,(R (R Z5835 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3456,Z7127,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z769 12),Z4720,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1698 65),(R Z5422 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6764,Z2454,Z2454⟩,⟨Z3694,Z7267,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R Z7316 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4928,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5449 u91 91),Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z6799,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,(R (R Z4112 u56 56) u120 120),(R Z7518 u108 108),Z270⟩,⟨Z1056,Z5045,Z1056,Z1056⟩,⟨Z1923,(R (R Z5595 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2836,Z6903,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R Z4312 u90 90),Z7742,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5201 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z5730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7049 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z651,Z4570,Z651,Z651⟩,⟨Z1560,(R Z5351 u90 90),Z1560,Z1560⟩,⟨Z2313,(R (R Z5870 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3531,Z7175,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7357,(R u1 Z40 1)⟩,⟨Z877,(R (R (R Z4949 u56 56) u90 90) u120 120),Z877,Z877⟩,⟨Z1790,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1790,Z1790⟩,⟨(R u116 Z2590 116),Z6820,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4154 u84 84),Z7569,(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5076 u84 84) u90 90),Z1103,Z1103⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5629 u56 56) u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4364 u91 91),(R Z7812 u108 108),(R (R Z492 u76 76) u90 90)⟩,⟨Z1365,(R (R Z5244 u56 56) u120 120),Z1365,Z1365⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5782,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3352,Z7075,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4610 u56 56) u120 120),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1602 u91 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2404,Z6731,Z2404,Z2404⟩,⟨Z3593,Z7216,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7419 u108 108),Z88⟩,⟨Z924,Z4979,Z924,Z924⟩,⟨Z1829,Z5514,Z1829,Z1829⟩,⟨(R u116 Z2647 116),(R Z6852 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z334,Z4223,Z7605,Z334⟩,⟨(R u7 Z1143 7),(R Z5120 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5653,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6955 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4416,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1410 12),Z5283,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2232,Z5806,Z2232,Z2232⟩,⟨Z3427,Z7100,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4664 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1644 94),(R Z5402 u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2437,Z6749,Z2437,Z2437⟩,⟨Z3653,Z7245,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4067,(R Z7470 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z981,Z5016,Z981,Z981⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨Z2719,Z6885,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),(R Z4276 u90 90),Z7696,(R u71 Z366 71)⟩,⟨Z1184,(R Z5172 u84 84),Z1184,Z1184⟩,⟨Z2069,Z5682,Z2069,Z2069⟩,⟨(R (R Z3095 u52 52) u58 58),Z7000,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z599,Z4466,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5317 u90 90) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,(R (R Z5840 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3472,Z7134,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4726 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2462 64),Z6779,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3710,Z7278,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7293,(R u1 Z5 1)⟩,⟨Z794,(R (R Z4905 u84 84) u90 90),Z794,Z794⟩,⟨Z1729,(R Z5433 u91 91),Z1729,Z1729⟩,⟨Z2489,Z6785,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,Z7490,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z994 u52 52),Z5022,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1897,Z5571,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z6890,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4286 u90 90),(R Z7714 u108 108),Z387⟩,⟨(R Z1229 u84 84),(R Z5182 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),(R (R Z5690 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3231,(R Z7027 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z620,Z4486,Z620,Z620⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5326 u90 90) u91 91),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u12 Z2255 12),(R (R Z5847 u56 56) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7329,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R Z5464 u91 91),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6807,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,(R (R Z4126 u84 84) u90 90),Z7530,Z294⟩,⟨Z1074,(R (R Z5055 u56 56) u120 120),Z1074,Z1074⟩,⟨Z1937,Z5609,Z1937,Z1937⟩,⟨Z2864,Z6911,Z2864,Z2864⟩⟩,⟨⟨(R u12 Z452 12),(R Z4334 u91 91),Z7751,(R u12 Z452 12)⟩,⟨(R Z1312 u58 58),(R Z5210 u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7058,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨Z1566,(R Z5358 u90 90),Z1566,Z1566⟩,⟨(R Z2321 u61 61),Z6716,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3550,Z7192,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,Z7380,(R u1 Z45 1)⟩,⟨Z897,(R Z4956 u91 91),Z897,Z897⟩,⟨Z1814,(R Z5498 u91 91),Z1814,Z1814⟩,⟨Z2629,Z6832,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),(R Z4170 u84 84),Z7588,(R u71 Z322 71)⟩,⟨(R u94 Z1113 94),(R (R Z5086 u84 84) u90 90),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1987 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6932,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,Z4375,(R Z7843 u108 108),Z519⟩,⟨Z1398,(R (R Z5255 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2191,Z5788,Z2191,Z2191⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),Z4623,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,(R Z5384 u90 90),Z1611,Z1611⟩,⟨Z2425,Z6736,Z2425,Z2425⟩,⟨Z3613,(R Z7223 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R Z7440 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z4986,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1844 u52 52),Z5519,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2658,(R Z6859 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4244 u56 56) u120 120),(R Z7623 u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6972,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4422,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5300 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2237 u108 108),(R (R Z5815 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3443,Z7107,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4683 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5411 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z6754,Z2446,Z2446⟩,⟨Z3666,Z7254,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7299,(R u1 Z13 1)⟩,⟨Z804,(R (R (R Z4918 u56 56) u84 84) u120 120),Z804,Z804⟩,⟨Z1741,(R Z5438 u91 91),Z1741,Z1741⟩,⟨(R (R Z2505 u108 108) u128 128),Z6790,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4092,(R Z7497 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z5027,Z1030,Z1030⟩,⟨Z1903,Z5580,Z1903,Z1903⟩,⟨Z2764,Z6894,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4301 u56 56) u90 90) u120 120),Z7733,(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z5701,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3257,Z7039,Z3257,Z3257⟩⟩,⟨⟨Z635,(R (R Z4503 u56 56) u120 120),Z635,Z635⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2259,(R (R Z5857 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3509,Z7158,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7338,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4939 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5474 u91 91),Z1763,Z1763⟩,⟨Z2560,Z6811,Z2560,Z2560⟩⟩,⟨⟨Z298,(R (R Z4131 u84 84) u91 91),(R Z7548 u108 108),Z298⟩,⟨Z1079,(R Z5061 u84 84),Z1079,Z1079⟩,⟨Z1954,Z5616,Z1954,Z1954⟩,⟨Z2869,Z6918,Z2869,Z2869⟩⟩,⟨⟨Z473,(R Z4343 u91 91),Z7760,Z473⟩,⟨Z1347,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1347,Z1347⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨Z3321,(R Z7064 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4592,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1583,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1583,Z1583⟩,⟨(R (R Z2342 u110 110) u125 125),Z6720,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3568,(R Z7198 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7392 u108 108),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R Z4965 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨(R Z2638 u52 52),Z6839,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),Z7592,(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R (R Z5096 u84 84) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z5642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6936,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4388,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1403,Z5273,Z1403,Z1403⟩,⟨Z2200,Z5796,Z2200,Z2200⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4640 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1633 94),(R Z5389 u90 90),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2429,Z6740,Z2429,Z2429⟩,⟨Z3635,(R Z7234 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R Z4058 u90 90),(R Z7449 u108 108),Z141⟩,⟨(R Z969 u91 91),Z4991,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u116 Z1850 116),Z5531,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2700 116),Z6869,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4255 u90 90) u91 91),Z7643,(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),Z5671,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),(R Z6988 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4439,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5306,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2241,Z5821,Z2241,Z2241⟩,⟨Z3449,Z7120,Z3449,Z3449⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5417 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,Z6759,Z2451,Z2451⟩,⟨Z3690,Z7264,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7303 u108 108),(R u65 Z19 65)⟩,⟨(R Z809 u76 76),(R Z4922 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1749,(R Z5444 u91 91),Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z6796,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z4108,Z7515,Z267⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨Z1920,Z5586,Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),Z6898,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4306 u90 90),Z7738,(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z5196 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R (R Z5706 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7043,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4554,Z647,Z647⟩,⟨Z1554,(R Z5345 u90 90),Z1554,Z1554⟩,⟨Z2263,(R (R Z5866 u56 56) u120 120),Z2263,Z2263⟩,⟨Z3522,(R Z7167 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R Z7349 u108 108),(R u1 Z36 1)⟩,⟨Z864,(R Z4944 u90 90),Z864,Z864⟩,⟨Z1773,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z6815,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4150 u84 84),(R Z7563 u108 108),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5072 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),Z5625,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2875 u120 120),Z6923,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7798,(R (R Z489 u76 76) u90 90)⟩,⟨Z1359,Z5229,Z1359,Z1359⟩,⟨(R (R Z2162 u46 46) u58 58),Z5772,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3337,Z7072,Z3337,Z3337⟩⟩,⟨⟨(R u94 Z684 94),Z4598,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1595,(R Z5375 u90 90),Z1595,Z1595⟩,⟨(R Z2347 u125 125),Z6725,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,Z7205,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R Z7407 u108 108),(R u65 Z69 65)⟩,⟨Z917,Z4971,Z917,Z917⟩,⟨Z1823,Z5511,Z1823,Z1823⟩,⟨(R u116 Z2644 116),(R Z6844 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4199,(R Z7601 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6942 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4410 u56 56) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨Z2226,Z5801,Z2226,Z2226⟩,⟨Z3390,Z7097,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z5397 u90 90),Z1638,Z1638⟩,⟨Z2433,(R Z6744 u108 108),Z2433,Z2433⟩,⟨Z3645,Z7241,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4064 u91 91),(R Z7464 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z975,Z5010,Z975,Z975⟩,⟨(R u116 Z1860 116),(R (R Z5548 u56 56) u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6878 u108 108),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u90 90),Z7690,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5163 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5678,Z2058,Z2058⟩,⟨(R u121 Z3058 121),Z6995,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4459 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1464,Z5312,Z1464,Z1464⟩,⟨(R u12 Z2246 12),(R (R Z5836 u56 56) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3458,Z7128,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4722 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1700 65),(R Z5424 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6768,Z2459,Z2459⟩,⟨Z3696,(R Z7268 u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7320,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6800,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,Z4114,Z7521,Z271⟩,⟨Z1058,Z5046,Z1058,Z1058⟩,⟨Z1924,Z5597,Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6904,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u91 91),Z7743,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z5733,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7053,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z652,Z4576,Z652,Z652⟩,⟨Z1562,(R Z5352 u90 90),Z1562,Z1562⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5872 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3533,(R Z7184 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,Z7359,(R u1 Z41 1)⟩,⟨Z879,(R Z4950 u90 90),Z879,Z879⟩,⟨Z1791,(R Z5492 u91 91),Z1791,Z1791⟩,⟨Z2596,(R Z6825 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),(R Z4160 u84 84),Z7578,(R u71 Z318 71)⟩,⟨(R u94 Z1104 94),(R (R Z5078 u84 84) u90 90),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6927,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R Z4366 u91 91),Z7822,Z493⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5783 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3353,Z7077,Z3353,Z3353⟩⟩,⟨⟨(R u94 Z692 94),Z4614,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1603,(R Z5380 u90 90),Z1603,Z1603⟩,⟨Z2407,Z6732,Z2407,Z2407⟩,⟨Z3594,Z7217,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7430 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4981,Z926,Z926⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨(R u116 Z2648 116),Z6853,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,Z7607,(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6958,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4417,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1411 12),Z5284,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2233,(R (R Z5808 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3430,Z7101,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1646 94),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2439,Z6750,Z2439,Z2439⟩,⟨Z3656,Z7248,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4068,(R Z7475 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z982,Z5017,Z982,Z982⟩,⟨Z1879,(R (R Z5563 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2735,Z6886,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z367 71),(R Z4278 u90 90),Z7705,(R u71 Z367 71)⟩,⟨Z1193,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2071,(R (R Z5684 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u116 Z3106 116),(R Z7005 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z602,Z4467,Z602,Z602⟩,⟨(R u94 Z1475 94),(R (R Z5318 u90 90) u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u12 Z2251 12),Z5841,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3473,Z7136,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4727 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1712,(R Z5429 u91 91),Z1712,Z1712⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,⟨Z3712,(R Z7283 u108 108),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7294,(R u1 Z6 1)⟩,⟨Z798,(R Z4908 u84 84),Z798,Z798⟩,⟨Z1734,(R Z5434 u91 91),Z1734,Z1734⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6786,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,Z7491,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z995 u52 52),Z5023,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1898,(R (R Z5574 u56 56) u120 120),Z1898,Z1898⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R Z4290 u90 90),Z7715,(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5692,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3254,Z7035,Z3254,Z3254⟩⟩,⟨⟨Z621,Z4494,Z621,Z621⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5327 u90 90),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2256,(R (R Z5850 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3503,(R Z7148 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7333,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4936,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1760,Z1760⟩,⟨(R u121 Z2550 121),Z6808,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z295,(R (R Z4127 u84 84) u90 90),(R Z7542 u108 108),Z295⟩,⟨Z1075,Z5056,Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z5610,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2865,Z6912,Z2865,Z2865⟩⟩,⟨⟨(R u12 Z453 12),(R Z4336 u91 91),Z7753,(R u12 Z453 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5213 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4587,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1572,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1572,Z1572⟩,⟨Z2332,Z6717,Z2332,Z2332⟩,⟨Z3563,Z7193,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R Z7384 u108 108),(R u65 Z62 65)⟩,⟨Z909,(R Z4957 u91 91),Z909,Z909⟩,⟨Z1815,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1815,Z1815⟩,⟨Z2632,Z6833,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7589,(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5087 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6933,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4380,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1399,Z5266,Z1399,Z1399⟩,⟨Z2194,Z5790,Z2194,Z2194⟩,⟨Z3378,Z7085,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),Z4624,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5385 u90 90),Z1614,Z1614⟩,⟨Z2426,Z6737,Z2426,Z2426⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4052 u84 84),Z7445,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4988 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,Z5520,Z1845,Z1845⟩,⟨Z2665,Z6864,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z4251,(R Z7627 u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z560 12),Z4431,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5301,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2238 u108 108),Z5816,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,(R Z7114 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4698 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,Z6755,Z2448,Z2448⟩,⟨Z3670,Z7256,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7300,(R u1 Z14 1)⟩,⟨(R Z805 u76 76),(R Z4919 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1743,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6793,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,Z7502,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5029,Z1032,Z1032⟩,⟨Z1905,Z5583,Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),Z6895,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7734,(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5702 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7040,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z641,(R (R Z4504 u56 56) u120 120),Z641,Z641⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5339 u90 90),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u12 Z2260 12),(R (R Z5860 u56 56) u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3512,(R Z7159 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7339 u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4940 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R (R (R Z5478 u56 56) u91 91) u120 120),Z1764,Z1764⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6812,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),Z7551,(R u7 Z304 7)⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨(R Z2872 u120 120),Z6919,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z484,(R Z4344 u91 91),(R Z7763 u108 108),Z484⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨(R (R Z2157 u46 46) u58 58),Z5760,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨Z679,Z4594,Z679,Z679⟩,⟨Z1588,(R Z5371 u90 90),Z1588,Z1588⟩,⟨(R (R Z2344 u110 110) u125 125),Z6721,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3569,Z7202,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R Z7394 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4966,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6840,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4186 u84 84),(R Z7593 u108 108),(R u71 Z328 71)⟩,⟨Z1129,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4391,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1404 12),(R (R Z5274 u56 56) u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2204,Z5798,Z2204,Z2204⟩,⟨Z3385,Z7090,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4647,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1634 94),(R Z5390 u90 90),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2430,Z6741,Z2430,Z2430⟩,⟨Z3641,Z7237,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4059 u90 90),Z7450,(R u12 Z158 12)⟩,⟨Z971,Z4992,Z971,Z971⟩,⟨(R u116 Z1854 116),Z5540,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2706 116),(R Z6870 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4256 u90 90) u91 91),Z7651,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5156 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),Z5672,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3047 121),Z6991,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4442,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5307 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2243,(R (R Z5825 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4710 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1694 65),(R Z5419 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,(R Z6760 u108 108),Z2452,Z2452⟩,⟨Z3691,Z7265,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7310,(R u65 Z20 65)⟩,⟨(R Z810 u76 76),Z4925,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1750,(R Z5445 u91 91),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z6797,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,(R (R Z4110 u56 56) u120 120),Z7516,Z268⟩,⟨Z1051,Z5041,Z1051,Z1051⟩,⟨Z1921,Z5590,Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z6900,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4310 u90 90),Z7740,(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5198 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3263 u125 125),Z7044,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z649,Z4556,Z649,Z649⟩,⟨Z1556,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1556,Z1556⟩,⟨Z2295,(R (R Z5867 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3524,(R Z7169 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,Z7353,(R u1 Z38 1)⟩,⟨Z871,(R Z4946 u90 90),Z871,Z871⟩,⟨Z1787,(R Z5487 u91 91),Z1787,Z1787⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6818,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u84 84),Z7565,(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5626,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2876 u120 120),Z6924,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7799 u108 108),(R (R Z490 u76 76) u90 90)⟩,⟨Z1363,(R (R Z5232 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2171,(R (R Z5776 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩,⟨⟨(R u94 Z686 94),Z4602,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1600 u91 91),(R Z5376 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3589,(R Z7211 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7412,(R u65 Z70 65)⟩,⟨Z921,(R (R Z4976 u56 56) u120 120),Z921,Z921⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R u116 Z2645 116),Z6845,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4215,Z7602,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5113 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z5651 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6946,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4411 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1408 12),Z5280,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2228,(R (R Z5804 u56 56) u120 120),Z2228,Z2228⟩,⟨Z3422,Z7098,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4662 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1640,Z1640⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4065,Z7465,(R Z189 u76 76)⟩,⟨Z976,Z5013,Z976,Z976⟩,⟨(R u116 Z1863 116),Z5550,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6882,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4268 u90 90),Z7692,(R u71 Z364 71)⟩,⟨Z1182,(R Z5168 u84 84),Z1182,Z1182⟩,⟨Z2061,Z5679,Z2061,Z2061⟩,⟨Z3071,Z6996,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4460 u56 56) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5314 u90 90) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,Z5837,Z2248,Z2248⟩,⟨Z3469,Z7132,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4723 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),(R Z5425 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2460 64),Z6773,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3707,Z7273,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,Z7322,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4932,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5453 u91 91),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6801,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z4119,Z7522,Z288⟩,⟨Z1070,(R (R Z5048 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨(R Z2850 u56 56),Z6905,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z436,(R Z4322 u91 91),(R Z7744 u108 108),Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5206 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2121 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7054,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z653,(R (R Z4578 u56 56) u120 120),Z653,Z653⟩,⟨Z1563,(R Z5353 u90 90),Z1563,Z1563⟩,⟨(R (R Z2318 u46 46) u61 61),Z6713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3534,Z7185,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7364,(R u1 Z42 1)⟩,⟨Z882,(R Z4951 u90 90),Z882,Z882⟩,⟨Z1799,(R Z5493 u91 91),Z1799,Z1799⟩,⟨(R u116 Z2602 116),Z6829,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),Z7581,(R u71 Z319 71)⟩,⟨(R u94 Z1107 94),(R (R Z5079 u84 84) u90 90),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1981 7),Z5631,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6928 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4367 u91 91),(R Z7823 u108 108),(R u12 Z497 12)⟩,⟨Z1395,Z5248,Z1395,Z1395⟩,⟨(R (R Z2187 u110 110) u122 122),Z5785,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3372,(R Z7078 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z695 94),Z4618,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1604 u91 91),(R Z5381 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2413,Z6733,Z2413,Z2413⟩,⟨Z3595,Z7219,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,Z7436,(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z4983,Z938,Z938⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨(R u116 Z2649 116),Z6856,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4240,(R Z7608 u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5125 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5658,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6959,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4418,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1412,Z5290,Z1412,Z1412⟩,⟨Z2234,Z5810,Z2234,Z2234⟩,⟨Z3433,Z7102,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),Z4671,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5406 u90 90),Z1649,Z1649⟩,⟨Z2441,Z6751,Z2441,Z2441⟩,⟨Z3661,Z7250,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4071,(R Z7479 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z984,(R (R Z5018 u56 56) u120 120),Z984,Z984⟩,⟨Z1893,Z5565,Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6887,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4280 u90 90),Z7707,(R u71 Z368 71)⟩,⟨Z1203,(R Z5176 u84 84),Z1203,Z1203⟩,⟨Z2074,Z5685,Z2074,Z2074⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7015,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z603,Z4474,Z603,Z603⟩,⟨Z1485,(R (R Z5321 u90 90) u91 91),Z1485,Z1485⟩,⟨(R u12 Z2252 12),Z5842,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3489,(R Z7141 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z782,Z4730,Z782,Z782⟩,⟨Z1723,(R Z5430 u91 91),Z1723,Z1723⟩,⟨(R u64 Z2464 64),Z6782,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3713,Z7284,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7295,(R u1 Z7 1)⟩,⟨Z799,(R Z4911 u84 84),Z799,Z799⟩,⟨Z1735,(R Z5436 u91 91),Z1735,Z1735⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6788,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4090,Z7494,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z996 u52 52),Z5025,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1899,Z5576,Z1899,Z1899⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4294 u90 90),(R Z7723 u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5186 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z5695 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3255,Z7037,Z3255,Z3255⟩⟩,⟨⟨Z625,(R (R Z4501 u56 56) u120 120),Z625,Z625⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5330 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u12 Z2257 12),(R (R Z5851 u56 56) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3505,Z7153,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7334,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4937 u90 90) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5471 u91 91),Z1761,Z1761⟩,⟨(R u121 Z2551 121),Z6809,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z296,(R (R Z4128 u84 84) u90 90),Z7545,Z296⟩,⟨Z1076,(R (R Z5058 u84 84) u91 91),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5614 u56 56) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2866,(R Z6913 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u12 Z456 12),(R Z4340 u91 91),Z7754,(R u12 Z456 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5215 u91 91),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z5754,Z2131,Z2131⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4588,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1577,(R Z5362 u90 90),Z1577,Z1577⟩,⟨Z2334,Z6718,Z2334,Z2334⟩,⟨Z3564,Z7195,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,Z7385,(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4963 u56 56) u91 91) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1816,(R Z5502 u91 91),Z1816,Z1816⟩,⟨(R Z2635 u52 52),Z6834,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7590,(R u71 Z325 71)⟩,⟨(R u94 Z1116 94),(R (R Z5088 u84 84) u91 91),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1992 7),Z5637,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6934,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4383,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1400 12),Z5269,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2196,(R (R Z5793 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3380,Z7086,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4636,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1615 64),(R (R (R Z5387 u56 56) u90 90) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2427,Z6738,Z2427,Z2427⟩,⟨Z3632,Z7227,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,Z7446,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4989,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u116 Z1847 116),(R (R Z5529 u56 56) u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2694 116),(R Z6865 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4252,Z7633,(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R (R Z5669 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R Z6978 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4434,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5302,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2239 u108 108),Z5817,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3446,Z7117,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4699 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z6756,Z2449,Z2449⟩,⟨Z3675,(R Z7261 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z7301,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4920 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1744,(R Z5441 u91 91),Z1744,Z1744⟩,⟨Z2507,Z6794,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4100,(R Z7508 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5035,Z1044,Z1044⟩,⟨Z1911,(R (R Z5584 u56 56) u120 120),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z6896,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7736,(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5193 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5703,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7041,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z644,(R (R Z4544 u56 56) u120 120),Z644,Z644⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5342 u90 90),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u12 Z2261 12),(R (R Z5861 u56 56) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3515,(R Z7163 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,Z7340,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4942 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5479 u91 91),Z1765,Z1765⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6813,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4138 u84 84),(R Z7557 u108 108),(R u7 Z306 7)⟩,⟨Z1088,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨Z1963,(R (R Z5622 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2873 u120 120),Z6920,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4346 u91 91),(R Z7765 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨Z1352,Z5225,Z1352,Z1352⟩,⟨(R (R Z2159 u46 46) u58 58),Z5766,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z680,Z4595,Z680,Z680⟩,⟨Z1589,(R Z5372 u90 90),Z1589,Z1589⟩,⟨(R (R Z2345 u110 110) u125 125),Z6723,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,Z7203,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7398,(R u65 Z67 65)⟩,⟨(R Z915 u90 90),Z4969,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,(R Z5508 u91 91),Z1820,Z1820⟩,⟨(R u116 Z2642 116),Z6841,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4190 u90 90),Z7594,(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5646,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4392,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1405,Z5275,Z1405,Z1405⟩,⟨Z2207,(R (R Z5799 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3386,(R Z7091 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4648,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1635 94),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2431,Z6742,Z2431,Z2431⟩,⟨Z3642,Z7238,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4060 u90 90),(R Z7457 u108 108),(R u12 Z161 12)⟩,⟨Z972,(R (R Z4999 u56 56) u120 120),Z972,Z972⟩,⟨(R u116 Z1856 116),Z5541,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6874 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u90 90),Z7688,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5158 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z5673,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),Z6992,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z565 12),Z4443,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1447,(R (R Z5310 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2244,Z5827,Z2244,Z2244⟩,⟨Z3454,(R Z7124 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4712 u56 56) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1695 65),(R Z5421 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,Z6761,Z2453,Z2453⟩,⟨Z3692,Z7266,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7314,(R u65 Z21 65)⟩,⟨Z811,Z4927,Z811,Z811⟩,⟨Z1751,(R Z5447 u91 91),Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6798,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,(R (R Z4111 u56 56) u120 120),Z7517,Z269⟩,⟨Z1053,(R (R Z5044 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1922,Z5591,Z1922,Z1922⟩,⟨Z2825,Z6901,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4311 u90 90),Z7741,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5199 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7046,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z650,Z4562,Z650,Z650⟩,⟨Z1557,(R Z5350 u90 90),Z1557,Z1557⟩,⟨Z2310,(R (R Z5869 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3530,Z7171,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7356,(R u1 Z39 1)⟩,⟨Z875,(R Z4947 u90 90),Z875,Z875⟩,⟨Z1788,(R Z5488 u91 91),Z1788,Z1788⟩,⟨(R u116 Z2589 116),Z6819,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4152 u84 84),Z7568,(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5075 u84 84) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5627,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2877,Z6925,Z2877,Z2877⟩⟩,⟨⟨(R Z491 u90 90),(R Z4362 u91 91),(R Z7808 u108 108),(R Z491 u90 90)⟩,⟨Z1364,Z5233,Z1364,Z1364⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5780 u56 56) u120 120),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3351,Z7074,Z3351,Z3351⟩⟩,⟨⟨Z689,Z4608,Z689,Z689⟩,⟨(R Z1601 u91 91),(R Z5377 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2402,(R Z6727 u108 108),Z2402,Z2402⟩,⟨Z3591,Z7212,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7413,(R u65 Z71 65)⟩,⟨Z922,Z4978,Z922,Z922⟩,⟨Z1827,Z5513,Z1827,Z1827⟩,⟨(R u116 Z2646 116),Z6847,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4219,Z7604,(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5119 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5652,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6949,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4412 u56 56) u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1409,(R (R Z5282 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2230,Z5805,Z2230,Z2230⟩,⟨Z3425,Z7099,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4663 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1643 94),(R Z5401 u90 90),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,⟨Z3651,(R Z7244 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4066,Z7469,(R Z190 u84 84)⟩,⟨Z978,Z5015,Z978,Z978⟩,⟨(R Z1866 u108 108),Z5557,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6884,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R Z7693 u108 108),(R u71 Z365 71)⟩,⟨Z1183,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1183,Z1183⟩,⟨Z2067,Z5680,Z2067,Z2067⟩,⟨(R u64 Z3090 64),(R Z6997 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 Z572 12),Z4462,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5315 u90 90) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2249 12),Z5838,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3470,(R Z7133 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z773,(R (R Z4724 u56 56) u120 120),Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z5426 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R Z6775 u108 108),Z2461,Z2461⟩,⟨Z3708,(R Z7274 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,Z7324,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4933,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5459 u91 91),Z1757,Z1757⟩,⟨(R u121 Z2544 121),(R Z6802 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z4120,Z7524,Z289⟩,⟨Z1072,Z5050,Z1072,Z1072⟩,⟨Z1928,(R (R Z5605 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2851,Z6906,Z2851,Z2851⟩⟩,⟨⟨Z440,(R Z4330 u91 91),Z7749,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5207 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7055,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z654,(R (R Z4579 u56 56) u120 120),Z654,Z654⟩,⟨Z1564,(R Z5356 u90 90),Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),Z6714,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,Z7188,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R Z7366 u108 108),(R u1 Z43 1)⟩,⟨Z883,(R Z4952 u91 91),Z883,Z883⟩,⟨Z1805,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1805,Z1805⟩,⟨(R (R Z2611 u118 118) u122 122),Z6830,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u84 84),Z7582,(R u71 Z320 71)⟩,⟨Z1108,(R (R Z5081 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6929,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4368 u91 91),Z7824,(R u12 Z500 12)⟩,⟨Z1396,Z5250,Z1396,Z1396⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5786 u56 56) u120 120),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨(R Z700 u110 110),Z4619,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1605 u91 91),(R Z5382 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2423,Z6734,Z2423,Z2423⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3887,Z7437,(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z4984,Z940,Z940⟩,⟨Z1836,Z5517,Z1836,Z1836⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4242 u56 56) u120 120),Z7613,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5126 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5661,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6961,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4419,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1413 12),Z5292,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2235,(R (R Z5811 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3437,(R Z7103 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),Z4672,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),(R Z5407 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2443,Z6752,Z2443,Z2443⟩,⟨Z3663,Z7252,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z4076,(R Z7483 u108 108),Z194⟩,⟨Z987,Z5019,Z987,Z987⟩,⟨Z1894,(R (R Z5569 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z6888,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4283 u90 90),(R Z7708 u108 108),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2077 u120 120),Z5686,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3211,(R Z7018 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨Z1487,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1487,Z1487⟩,⟨Z2253,(R (R Z5844 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨Z787,Z4732,Z787,Z787⟩,⟨Z1724,(R Z5431 u91 91),Z1724,Z1724⟩,⟨Z2472,Z6783,Z2472,Z2472⟩,⟨Z3715,(R Z7287 u108 108),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30342 ok30342)
