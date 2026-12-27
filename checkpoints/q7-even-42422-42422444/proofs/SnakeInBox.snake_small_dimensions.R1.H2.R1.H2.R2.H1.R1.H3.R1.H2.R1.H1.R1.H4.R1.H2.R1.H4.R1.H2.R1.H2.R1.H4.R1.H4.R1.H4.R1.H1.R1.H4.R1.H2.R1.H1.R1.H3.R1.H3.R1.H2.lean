import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s25503 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8486529178191163850776) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8412526040113556504708) (lf 1117021358502314090) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 891806190613872682) (lf 44535388921925) (lf 44535388921925)) (lf 2007251)) (node (node (lf 918828892453707908) (lf 9150593961442522431532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 134700912672800) (lf 1450033) (lf 1450033)) (lf 14430134419) (lf 3195149)) (node (node (lf 118209782145171) (lf 1116994970222854202) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 5903624711100845686792) (lf 105015911276699) (lf 105015911276699)) (lf 14832738461) (lf 3408215)) (node (node (lf 8117288054694580748428) (lf 8486529204579442917448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172895966150788) (lf 7305631306099873546252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108012517094375590) (lf 1117002667811340360))) (node (node (node (lf 1409392645) (lf 954848888547180572) (lf 1409392645) (lf 1409392645)) (node (lf 1450121) (lf 134699302060040) (lf 1450121) (lf 1450121)) (node (lf 130306155323533) (lf 107759119564868) (lf 130306155323533) (lf 130306155323533)) (lf 8121147447)) (node (node (lf 14027202705) (lf 7822320306140008218676) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 134701315194918) (lf 12550856883) (lf 12550856883)) (lf 1098995421161226388) (lf 3440925)) (node (node (lf 48930482233353) (lf 1117002666804314176) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592315) (lf 7305658325498614562824) (lf 4362592315) (lf 4362592315)) (lf 15101305041) (lf 3539301)) (node (node (lf 35736342732825) (lf 9150611993433217990732) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466157489772093574) (lf 7305604288900155785236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1925227) (lf 7822194189957278826520))) (node (node (node (lf 1122439) (lf 8265105201110486532124) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1103469879568367636) (lf 24741897609229) (lf 24741897609229)) (lf 1695943) (lf 16712122612)) (node (node (lf 1220629) (lf 1026919678603984948) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1103489673596534846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66526963769431) (lf 3359031)) (node (node (lf 87421711769747) (lf 1117010363385823296) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 882780299661443080) (lf 15235326147) (lf 15235326147)) (lf 15772442787) (lf 3539315)) (node (node (lf 1008894837821472912) (lf 9150611997831264501844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745221) (lf 720658409657204758) (lf 57730333745221) (lf 57730333745221)) (lf 15906726093) (lf 963853888912883736))) (node (node (node (lf 1207006483456303108) (lf 954857684640202796) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 6936768500368374268044) (lf 1103486372377247766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123709085524113) (lf 925793)) (node (node (lf 117108525670533) (lf 9150539923744552026166) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405017) (lf 1103496271471706186) (lf 12282405017) (lf 12282405017)) (lf 190221619183690) (lf 3408201)) (node (node (lf 1279039888305635348) (lf 136347495825472) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 6493920523659648335884) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616135) (lf 963853892201398296)) (node (node (lf 10773348923200854310916) (lf 1117010363386036310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362699792520) (lf 7305793443383040573466) (lf 114362699792520) (lf 114362699792520)) (lf 62129856913457) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597573) (lf 9150620972045170425880) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 1103466580228128776) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 891809489148756016) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023603)) (node (node (lf 1302663) (lf 1116987273641852972) (lf 1302663) (lf 1302663)) (node (lf 1369155863667154988) (lf 1103489671851704356) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1744981) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 963872582355566650) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855787295844155546) (lf 5903633718300100444168) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101288607) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 1035937872975020104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687883331) (lf 7010528436916257636364) (lf 56630687883331) (lf 56630687883331)) (lf 66527500755045) (lf 1117009264881107028))) (node (node (node (lf 4630683653) (lf 1116978477548437532) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 1103469879031496716) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 108858631192646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2040055)) (node (node (lf 1812111379) (lf 9150503893848021368884) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1103486373719425066) (lf 12550824083) (lf 12550824083)) (lf 48934106488855) (lf 3277089)) (node (node (lf 84122774184073) (lf 1117004865827602496) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844192414) (lf 7305676339897124077576) (lf 105015844192414) (lf 105015844192414)) (lf 1859683) (lf 3359083)) (node (node (lf 1297071879269613592) (lf 8412679184486756958292) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 48933166964805) (lf 738671708655091732) (lf 48933166964805) (lf 48933166964805)) (lf 1630363545428901930) (lf 810731500105793560))) (node (node (node (lf 1122313) (lf 9150566931048665137180) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1103478675661520916) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53331750395977) (lf 1941725)) (node (node (lf 46732801187861) (lf 1053941276368257076) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 134702925938750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526426882073) (lf 3359035)) (node (node (lf 120409073885339) (lf 119854284357696) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 891787499989942280) (lf 14161633475) (lf 14161633475)) (lf 57731139018789) (lf 3449251)) (node (node (lf 11208532131) (lf 1117009263874408532) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 765694405930991638) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301) (lf 1116976278525181976))) (node (node (node (lf 95117487743109) (lf 1116987273641459756) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1103469879971020826) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008921229322190992) (lf 3227907)) (node (node (lf 7822122132367603810436) (lf 981884781841825846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2039989) (lf 134704133767248) (lf 2039989) (lf 2039989)) (lf 14698569931) (lf 3457357)) (node (node (lf 88521223397525) (lf 8265096218100487585864) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 7453151215494289850380) (lf 125907840344261) (lf 125907840344261)) (lf 61029808136231) (lf 810733703893778460)) (node (node (lf 99517413499043) (lf 9150639022727563657306) (lf 99517413499043) (lf 99517413499043)) (node (lf 1486246156249423938) (lf 84669375381530) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 7584161873) (lf 8265105198911463276568)))) (node (node (node (node (lf 1335443) (lf 9150359765465805717532) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1103475376321282056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 882809986475393086) (lf 114912724082885) (lf 114912724082885)) (lf 1108019663920054450)) (node (node (lf 9731940489) (lf 954862082686713908) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 134701180977188) (lf 3691421747) (lf 3691421747)) (lf 12544182333624451366932) (lf 3227927)) (node (node (lf 13745439023113) (lf 9150611983537613340730) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 5903651732698609958920) (lf 12685107373) (lf 12685107373)) (lf 1843407) (lf 3539291)) (node (node (lf 1319071) (lf 1117002666804641864) (lf 1319071) (lf 1319071)) (node (lf 118210990497987) (lf 891789697939456012) (lf 118210990497987) (lf 118210990497987)) (lf 66527500755017) (lf 123154362925152))) (node (node (node (lf 13221568645) (lf 9150485866255372320796) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 1103486371706159116) (lf 129205167022243) (lf 129205167022243)) (lf 8707854109071898083468) (lf 2023607)) (node (node (lf 12013707411) (lf 9150539922645040398388) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1103486374122078256) (lf 169328347856916) (lf 169328347856916)) (lf 12618104419557713690646) (lf 3457325)) (node (node (lf 88520954912905) (lf 1026937269984591936) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362477601) (lf 7674638242969750470664) (lf 4362477601) (lf 4362477601)) (lf 15504023779) (lf 3162479)) (node (node (lf 123705863954589) (lf 9150548947436481200212) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 792714904183635988) (lf 57729796874311) (lf 57729796874311)) (lf 131407411962027) (lf 810731503327019032))) (node (node (node (lf 145140366901257) (lf 1035913683719208988) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318390292621) (lf 1103492969312894996) (lf 97318390292621) (lf 97318390292621)) (lf 1513271052884082760) (lf 2023663)) (node (node (lf 99516339626131) (lf 9150422830154240180278) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388647) (lf 134703328460868) (lf 12282388647) (lf 12282388647)) (lf 66526426865737) (lf 3506491)) (node (node (lf 981886983952629915) (lf 1117015860944044096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412161093) (lf 74773770731528) (lf 46734412161093) (lf 46734412161093)) (lf 1603338648727093284) (lf 3219847)) (node (node (lf 11476983971) (lf 1008923971792142422) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 891795195497594902) (lf 114912455614661) (lf 114912455614661)) (lf 1648379043718709350) (lf 8412616101106624823320))) (node (node (node (lf 95118293049477) (lf 9150503889449974857772) (lf 95118293049477) (lf 95118293049477)) (node (lf 516145) (lf 1103472079396962336) (lf 516145) (lf 516145)) (lf 5839167571) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 9150611981338590085174) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638576050203) (lf 134706147213400) (lf 34638576050203) (lf 34638576050203)) (lf 15101305051) (lf 3342673)) (node (node (lf 103914386186389) (lf 9150539933640156676168) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377247941) (lf 8781316788803793485836) (lf 125908377247941) (lf 125908377247941)) (lf 127008828350631) (lf 954862086109429812)) (node (node (lf 11611185285) (lf 1053965465624068192) (lf 11611185285) (lf 11611185285)) (node (lf 129207314800843) (lf 87967910264864) (lf 129207314800843) (lf 129207314800843)) (lf 974931) (lf 963853890657894424)))) (node (node (node (node (lf 872488965) (lf 819740901605031964) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1103490769484300296) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301381) (lf 891820485338775620) (lf 121510062301381) (lf 121510062301381)) (lf 2007221)) (node (node (lf 10805715081) (lf 1026919677798383668) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 1103478676869480486) (lf 3691405331) (lf 3691405331)) (lf 117112149942421) (lf 3522841)) (node (node (lf 48929945346057) (lf 954873077803057216) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 720650713075810312) (lf 12684992669) (lf 12684992669)) (lf 1761439) (lf 3391845)) (node (node (lf 12819095703) (lf 9150548943038434689100) (lf 12819095703) (lf 12819095703)) (node (lf 127008023060679) (lf 5903633724897170210836) (lf 127008023060679) (lf 127008023060679)) (lf 66528037642313) (lf 8412417942723020161048))) (node (node (node (lf 11074183301) (lf 8265096193911231774748) (lf 11074183301) (lf 11074183301)) (node (lf 128655344099490) (lf 134699570364428) (lf 128655344099490) (lf 128655344099490)) (lf 16040730831) (lf 2039929)) (node (node (lf 14161207443) (lf 9150566944242804670516) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 1103496269726875696) (lf 12148170917) (lf 12148170917)) (lf 48934106603593) (lf 3424565)) (node (node (lf 720660063086346376) (lf 981902372551442496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 855758701897170952) (lf 5033746499) (lf 5033746499)) (lf 15772475619) (lf 3391859)) (node (node (lf 123705863905425) (lf 1008922872280514644) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259986953) (lf 891794095985967124) (lf 57729259986953) (lf 57729259986953)) (lf 1071986469458690218) (lf 819738702581776408))) (node (node (node (lf 7379382255801213173892) (lf 1116978477548830748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 1103469879702585366) (lf 130303739125901) (lf 130303739125901)) (lf 123709085573321) (lf 16510730430)) (node (node (lf 99516339658901) (lf 100063074844726) (lf 99516339658901) (lf 99516339658901)) (node (lf 16577388711) (lf 1103496271203270726) (lf 16577388711) (lf 16577388711)) (lf 53332287234073) (lf 3195205)) (node (node (lf 18143888236565) (lf 126451354222656) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1099004218327990436) (lf 810731504870522904)) (node (node (lf 1351717) (lf 9150611998930776129622) (lf 1351717) (lf 1351717)) (node (lf 114362699792580) (lf 7305631313796454940698) (lf 114362699792580) (lf 114362699792580)) (lf 16040911055) (lf 918817894384107544))) (node (node (node (lf 774704907479523460) (lf 963864885774172204) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 909355) (lf 1103489671583268896) (lf 909355) (lf 909355)) (lf 14698586323) (lf 3260681)) (node (node (lf 1252047979033067543) (lf 9150639002936354357302) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1414162721943142426) (lf 5903588682303826657288) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101305037) (lf 3473749)) (node (node (lf 103914654638221) (lf 963880278936961096) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670172896167502018) (lf 675616916899020812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805189808295) (lf 109960223064128)) (node (node (lf 15369281669) (lf 1053967664647323748) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173398221003) (lf 882796793409601574) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 679987) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 1106053) (lf 1026904285441196056) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1103458883646619656) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 891806191687614506) (lf 44535388921869) (lf 44535388921869)) (lf 2007219)) (node (node (lf 1187975) (lf 9150611975841031946284) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1103475378200330276) (lf 4362477613) (lf 4362477613)) (lf 14698569923) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 918836586081779770) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 7305577260705321746440) (lf 105015911211163) (lf 105015911211163)) (lf 15101288663) (lf 3424599)) (node (node (lf 8117414157133615939732) (lf 8634103157169387765832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670172896167501956) (lf 720652913172807692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108016365720617126) (lf 963886877550231636))) (node (node (node (lf 2483134469) (lf 963856087936139292) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 1103512759717183496) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793800333) (lf 1071964470836527172) (lf 121509793800333) (lf 121509793800333)) (lf 7986798679)) (node (node (lf 7674638256168252833928) (lf 7896107282434980642868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 134701315325990) (lf 12282388643) (lf 12282388643)) (lf 9003002017000365523092) (lf 3490077)) (node (node (lf 10330573015638421454868) (lf 954875276826345536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911309471) (lf 747672310840082440) (lf 105015911309471) (lf 105015911309471)) (lf 15101206689) (lf 3408231)) (node (node (lf 53328528777241) (lf 9150639015030982262860) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 7305631310497920057364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 7895981166252251250712))) (node (node (node (lf 1237127) (lf 963856089681149980) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1103472078591655956) (lf 26941055082509) (lf 26941055082509)) (lf 16040714439) (lf 2007277)) (node (node (lf 29139004497941) (lf 9150611980239078457396) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1103490773108179006) (lf 1499191) (lf 1499191)) (lf 53332287348761) (lf 3408183)) (node (node (lf 102815008792731) (lf 1026940568519524416) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 882780300735184904) (lf 13624729795) (lf 13624729795)) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 1008894837687255184) (lf 1035944470044786772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933166948361) (lf 720658410730946582) (lf 48933166948361) (lf 48933166948361)) (lf 15906726061) (lf 1035911484024553496))) (node (node (node (lf 1207006484530044932) (lf 963864884029161516) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 8707709976289488486564) (lf 1103489670912180246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1008921229322191048) (lf 925761)) (node (node (lf 117110136348821) (lf 8486466144289054965814) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499289) (lf 134703731114058) (lf 1499289) (lf 1499289)) (lf 190221619183642) (lf 3162443)) (node (node (lf 1279039888305635340) (lf 918844282663174216) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 7010429357724455305228) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616103) (lf 1008889888475185176)) (node (node (lf 11611185315) (lf 9150593986731289870426) (lf 11611185315) (lf 11611185315)) (node (lf 114362699776136) (lf 7453376403172240179226) (lf 114362699776136) (lf 114362699776136)) (lf 7584211025) (lf 8486457120597125791768)))) (node (node (node (node (lf 1204359) (lf 1053925883205468184) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1103469878763061256) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 891809490222497840) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795)) (node (node (lf 1695879) (lf 819754095744565300) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 1103490771363348516) (lf 11879686289) (lf 11879686289)) (lf 48933972254741) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 9150548933142830039098) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846779546229620890) (lf 7305586267904576503816) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101255887) (lf 3440987)) (node (node (lf 10805829787) (lf 9150620998433449492552) (lf 10805829787) (lf 10805829787)) (node (lf 1468220762355195970) (lf 7305676342096147333132) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 57731273498697) (lf 981902375571374166))) (node (node (node (lf 4630814725) (lf 7822320292945868685340) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 1103472078054785036) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1071965570348154950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712130775)) (node (node (lf 1812127763) (lf 8265096207105371308084) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1103489672254357546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12618104419557713788998) (lf 3309861)) (node (node (lf 10268893333) (lf 963886874261880896) (lf 10268893333) (lf 10268893333)) (node (lf 35738356162593) (lf 765686709349597192) (lf 35738356162593) (lf 35738356162593)) (lf 6913040483) (lf 3391851)) (node (node (lf 1297089471455658008) (lf 8486466160781729382484) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 57729259987013) (lf 747678907909849108) (lf 57729259987013) (lf 57729259987013)) (lf 1630361895557480490) (lf 7379508360984463310872))) (node (node (node (lf 145137145552900) (lf 9150593952646429409308) (lf 145137145552900) (lf 145137145552900)) (node (lf 1351106279510409228) (lf 1103486372243030036) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 62127843418185) (lf 1941693)) (node (node (lf 83417800140907063963435012) (lf 9150639001836842729524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578646) (lf 1103490773510832196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332287332425) (lf 3391803)) (node (node (lf 120409073868947) (lf 1117012562409111616) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 909801897425715208) (lf 15235375299) (lf 15235375299)) (lf 1603338648727339076) (lf 3506553)) (node (node (lf 11476967587) (lf 981902374027870294) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 7674638250666331865110) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676) (lf 7822320290746845429784))) (node (node (node (lf 95118293082253) (lf 7822320301741961707564) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1103486372645683226) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1008921229322158224) (lf 3318163)) (node (node (lf 7822230220957885309074) (lf 9150566945342316298294) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2039961) (lf 134704133898320) (lf 2039961) (lf 2039961)) (lf 14698569883) (lf 3490125)) (node (node (lf 88521223397517) (lf 8412670170690432434248) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 7674512144379207122956) (lf 125908377215173) (lf 125908377215173)) (lf 108203214782563847118798918) (lf 954848891969896476)) (node (node (lf 125905692565667) (lf 1117012562409291866) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 882793493800976416) (lf 129206509478091) (lf 129206509478091)) (lf 7584161841) (lf 8412679151501408124952)))) (node (node (node (node (lf 1597587) (lf 8412526031313100505116) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1103478674856214536) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 891817186803892286) (lf 114912724082829) (lf 114912724082829)) (lf 2040053)) (node (node (lf 10805715085) (lf 963869282075672628) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 134701181108260) (lf 3959857203) (lf 3959857203)) (lf 1531270608053633044) (lf 3277079)) (node (node (lf 48929945346069) (lf 9150639005135377612858) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 7305604282303086018568) (lf 12685107357) (lf 12685107357)) (lf 1843359) (lf 3318163)) (node (node (lf 10671579287) (lf 954875278705459276) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 891789699013197836) (lf 127007083520195) (lf 127007083520195)) (lf 66528037642341) (lf 1117015861950873696))) (node (node (node (lf 10000375941) (lf 918820093407363100) (lf 10000375941) (lf 10000375941)) (node (lf 102266125508770) (lf 1103490769752735756) (lf 102266125508770) (lf 102266125508770)) (lf 14027448523) (lf 16577781975)) (node (node (lf 14161191059) (lf 963869283820683316) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1103489672657010736) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14430036119) (lf 3309873)) (node (node (lf 10805780629) (lf 1053958868151468096) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 792708307113869320) (lf 1597507) (lf 1597507)) (lf 15772459235) (lf 3285391)) (node (node (lf 88521223381137) (lf 9150566961834990714964) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535120453641) (lf 7305793440084505690132) (lf 44535120453641) (lf 44535120453641)) (lf 131407411765419) (lf 9150395792063801491480))) (node (node (node (lf 13490004101) (lf 9150620974244193681436) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059301) (lf 134700107235348) (lf 103915460059301) (lf 103915460059301)) (lf 1513271053890756680) (lf 16577847487)) (node (node (lf 117108525670547) (lf 963870381587300406) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292327) (lf 134703328591940) (lf 12819292327) (lf 12819292327)) (lf 48933972287513) (lf 3522875)) (node (node (lf 981886983818403986) (lf 1035953265466703936) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55530505183301) (lf 1071931485487693832) (lf 55530505183301) (lf 55530505183301)) (lf 125909316706469) (lf 3416479)) (node (node (lf 12013887651) (lf 9150593984532266614870) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 891795196571336726) (lf 110514274869385) (lf 110514274869385)) (lf 16040943847) (lf 8633977029991542095896))) (node (node (node (lf 112710479093893) (lf 7896161321232462676012) (lf 112710479093893) (lf 112710479093893)) (node (lf 909361) (lf 1103473178908606496) (lf 909361) (lf 909361)) (lf 6107603027) (lf 3178761)) (node (node (lf 47832447000599) (lf 1035927977370370102) (lf 47832447000599) (lf 47832447000599)) (node (lf 32439015923739) (lf 134706147213416) (lf 32439015923739) (lf 32439015923739)) (lf 14832853205) (lf 3375445)) (node (node (lf 121506572230797) (lf 8265105225299742343240) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289221) (lf 5903633720499123699724) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941383) (lf 1035927978913873974)) (node (node (lf 15369347237) (lf 1117015860944175200) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 7010555471708161441828) (lf 129207314768067) (lf 129207314768067)) (lf 974899) (lf 9150548914451132366872)))) (node (node (node (node (lf 1409359877) (lf 9150404801462079504412) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1103492968507588616) (lf 1368201) (lf 1368201)) (node (lf 130306155323589) (lf 909834882774548548) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 14026940553) (lf 1053941275965259828) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 1103486373450989606) (lf 12550840499) (lf 12550840499)) (lf 121510330671253) (lf 3195163)) (node (node (lf 18143619751945) (lf 963880277192015936) (lf 18143619751945) (lf 18143619751945)) (node (lf 851282596235411612) (lf 720650714149552136) (lf 851282596235411612) (lf 851282596235411612)) (lf 1008926177661403294) (lf 3424613)) (node (node (lf 1302679) (lf 9150566957436944203852) (lf 1302679) (lf 1302679)) (node (lf 7896134315035445444742) (lf 7305586274501646270484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13282160193960349040712) (lf 702645112269930520))) (node (node (node (lf 13221666949) (lf 8412670146501176623132) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 134699570495500) (lf 1417261) (lf 1417261)) (lf 13893198023) (lf 8121147497)) (node (node (lf 12013756563) (lf 1008905280094470196) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 134701986283568) (lf 12148170901) (lf 12148170901)) (lf 66526426882133) (lf 3473717)) (node (node (lf 1269787) (lf 1026938369496236096) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 855758702970912776) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 3424627)) (node (node (lf 725166411895472272) (lf 9150593983432754987092) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 48933703852101) (lf 936830092259754004) (lf 48933703852101) (lf 48933703852101)) (lf 1062978719843958954) (lf 9150404799263056248856))) (node (node (node (lf 1155085) (lf 9150395803058917769260) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1103472078725873686) (lf 103915728511117) (lf 103915728511117)) (lf 123709085556937) (lf 991345)) (node (node (lf 117108525703317) (lf 1116992771199598646) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 134703462678598) (lf 105015642742935) (lf 105015642742935)) (lf 66526963769369) (lf 3162439)) (node (node (lf 18143888236557) (lf 1117019159478976576) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 6051198665889813790732) (lf 112713432342723) (lf 112713432342723)) (lf 9003074083391570215076) (lf 819738704125280280)) (node (node (lf 55528894341157) (lf 1035945569556414550) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 7305649328194964455450) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407344877774) (lf 9150503878454858579992))) (node (node (node (lf 918820095555379332) (lf 9150548925446248644652) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 516135) (lf 1103490771094913056) (lf 516135) (lf 516135)) (lf 14295916739) (lf 3293449)) (node (node (lf 1252047979033059346) (lf 1116992771199991862) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105016045559979) (lf 7305541231908302716936) (lf 105016045559979) (lf 105016045559979)) (lf 15101304989) (lf 3490133)) (node (node (lf 121506840682637) (lf 9150548940839411433544) (lf 121506840682637) (lf 121506840682637)) (node (lf 7822338331541218279556) (lf 7305604284502109274124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1108016365720846534) (lf 9060614208)) (node (node (lf 99517413499013) (lf 9150639028225121796196) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173263995074) (lf 891803991590617126) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1666396739890462770) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 1204357) (lf 9150611964845915668504) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 1103463281693196296) (lf 3691307043) (lf 3691307043)) (node (lf 42336231399437) (lf 93465468403754) (lf 42336231399437) (lf 42336231399437)) (lf 2023651)) (node (node (lf 1302673) (lf 9150620983040286703660) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 1103478676735262756) (lf 7583703085) (lf 7583703085)) (lf 14698569875) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 954865383100809274) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221098) (lf 666607517547266056) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101288655) (lf 3490135)) (node (node (lf 8117414157133615939724) (lf 1026930673720262728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 7010501415318493364236) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 981901276059746388))) (node (node (node (lf 4630618117) (lf 1026906483658850332) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1103463281961631756) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 936857580050448454) (lf 130305886822541) (lf 130305886822541)) (lf 7986798647)) (node (node (lf 1204243) (lf 8265042163909842763828) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1103512761730449446) (lf 12282388627) (lf 12282388627)) (lf 1098999269653250196) (lf 3522845)) (node (node (lf 10330573011789929414664) (lf 1026932871938015296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325111) (lf 747672311913824264) (lf 12819325111) (lf 12819325111)) (lf 123709890896033) (lf 3309929)) (node (node (lf 53330676293661) (lf 1117004865827897420) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 720657310145576980) (lf 1646665) (lf 1646665)) (lf 1630363545429098570) (lf 774702706307989528))) (node (node (node (lf 1368199) (lf 9150548916650155622428) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 1103473178103300116) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1958095) (lf 2007261)) (node (node (lf 46731190542357) (lf 1035926877858742324) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 1103496270666399806) (lf 34638307581975) (lf 34638307581975)) (lf 66526426882121) (lf 3506487)) (node (node (lf 102814874558611) (lf 1035947767908483136) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 7674737322161552801800) (lf 14161600707) (lf 14161600707)) (lf 1876069) (lf 3375481)) (node (node (lf 2617548835) (lf 9150621005030519259220) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 7453223278585886048278) (lf 57729259970569) (lf 57729259970569)) (lf 15906676941) (lf 1053925882802470936))) (node (node (node (lf 9887797121271134789636) (lf 1053936877918748716) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707655931444491223180) (lf 134700241453078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8265082710607389065360) (lf 794689)) (node (node (lf 117110136283269) (lf 963870383332311094) (lf 117110136283269) (lf 117110136283269)) (node (lf 2039991) (lf 134703731245130) (lf 2039991) (lf 2039991)) (lf 190221619118106) (lf 3375437)) (node (node (lf 1279038238836817932) (lf 9150503904843137646664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 7231790286609372577804) (lf 125908377182403) (lf 125908377182403)) (lf 57731273252903) (lf 83571944325144)) (node (node (lf 12148056227) (lf 1026940569324912730) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 891797395594592282) (lf 1663051) (lf 1663051)) (lf 7584210993) (lf 954846691403137048)))) (node (node (node (node (lf 1335431) (lf 9150638986443679940632) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1103472077786349576) (lf 15503646887) (lf 15503646887)) (node (lf 1495237412451287052) (lf 909823888732012592) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763)) (node (node (lf 1695903) (lf 9150404814656219037748) (lf 1695903) (lf 1695903)) (node (lf 11879678096) (lf 1103492970386636836) (lf 11879678096) (lf 11879678096)) (lf 1531272257522516036) (lf 3162391)) (node (node (lf 1253401) (lf 1008908578629353530) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 675614716802023432) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843415) (lf 3473755)) (node (node (lf 10805829783) (lf 1053952271484534856) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558448218178) (lf 7010555458514021908492) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 66528037642343) (lf 1008923973335646294))) (node (node (node (lf 9463472261) (lf 7896107269240841109532) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 1103475376589717516) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 114356189331536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023655)) (node (node (lf 10134659219) (lf 8412670159695316156468) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 134701583630378) (lf 1482805) (lf 1482805)) (lf 12618104419557713788950) (lf 3162407)) (node (node (lf 10805780631) (lf 981901273039798336) (lf 10805780631) (lf 10805780631)) (node (lf 4362592305) (lf 7010555456314998652936) (lf 4362592305) (lf 4362592305)) (lf 7181475939) (lf 3441003)) (node (node (lf 10625756967207516209176) (lf 8634040113371674230868) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 40136939708425) (lf 7674611227969055965204) (lf 40136939708425) (lf 40136939708425)) (lf 131407546245291) (lf 7896017195049270280216))) (node (node (node (lf 1188989885655097348) (lf 1026906484464451612) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 97318390292645) (lf 1103489670777962516) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192777) (lf 1810621)) (node (node (lf 83418980732527781374738436) (lf 1116991671688364084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512780695877238806) (lf 1103492972534120516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66526963769429) (lf 3440955)) (node (node (lf 837756402579759250) (lf 1053965465221333056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8338874188302428700867) (lf 936823495189987336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603338648727339044) (lf 3539321)) (node (node (lf 12013838499) (lf 9150566962934502342742) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 792716003695263766) (lf 57730333745161) (lf 57730333745161)) (lf 1957999) (lf 7896107267041817853976))) (node (node (node (lf 112710479126669) (lf 7896107278036934131756) (lf 112710479126669) (lf 112710479126669)) (node (lf 401451) (lf 134700509888538) (lf 401451) (lf 401451)) (lf 1008921229187940496) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 8486529194683838267446) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136351657132184) (lf 1103512764549021776) (lf 136351657132184) (lf 136351657132184)) (lf 14698504347) (lf 3211601)) (node (node (lf 103914654638235) (lf 8634031099575349706824) (lf 103914654638235) (lf 103914654638235)) (node (lf 117111478853765) (lf 666609716570521612) (lf 117111478853765) (lf 117111478853765)) (lf 131407143526599) (lf 963856091224653852)) (node (node (lf 125906229436579) (lf 9150612004428334268512) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 891800693055733792) (lf 129206375243971) (lf 129206375243971)) (lf 62129454063665) (lf 8486466127796380549144)))) (node (node (node (node (lf 1597603) (lf 810733702350274588) (lf 1597603) (lf 1597603)) (node (lf 1368229) (lf 1103486371437723656) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 7674737355146901635140) (lf 112713566560397) (lf 112713566560397)) (lf 2007269)) (node (node (lf 11879456909) (lf 981883680853590068) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1103512761596231716) (lf 3959873587) (lf 3959873587)) (lf 1531272257522401300) (lf 3326231)) (node (node (lf 18143619768329) (lf 1116994970223247418) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058221) (lf 693629115311538184) (lf 12685058221) (lf 12685058221)) (lf 1794263) (lf 3514795)) (node (node (lf 12819095707) (lf 9150539935839179931724) (lf 12819095707) (lf 12819095707)) (node (lf 118211393167559) (lf 909804096448970764) (lf 118211393167559) (lf 118211393167559)) (lf 62129454227529) (lf 136348502524016))) (node (node (node (lf 11074117765) (lf 9150503880653881835548) (lf 11074117765) (lf 11074117765)) (node (lf 128654404575394) (lf 1103492968776024076) (lf 128654404575394) (lf 128654404575394)) (lf 14027448519) (lf 16577781943)) (node (node (lf 10403111059) (lf 9150548929844295155764) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 1103490772168654896) (lf 169328347742228) (lf 169328347742228)) (lf 1108003719927611542) (lf 3375413)) (node (node (lf 10268876937) (lf 116555749425216) (lf 10268876937) (lf 10268876937)) (node (lf 4765294659) (lf 792708308187611144) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3482023)) (node (node (lf 123705863938201) (lf 8412724220483030745172) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333745223) (lf 882786896731209748) (lf 57730333745223) (lf 57730333745223)) (lf 129207851638955) (lf 7379517368183718068248))) (node (node (node (lf 13490069641) (lf 1053928082228723740) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 134700107366420) (lf 95119232770189) (lf 95119232770189)) (lf 114912858317001) (lf 2023615)) (node (node (lf 117110136283283) (lf 1026920777310011446) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292311) (lf 1103512763743715396) (lf 12819292311) (lf 12819292311)) (lf 66526426865689) (lf 3350935)) (node (node (lf 981886983952621714) (lf 125351842578496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042054213) (lf 5534689831825006821388) (lf 55531042054213) (lf 55531042054213)) (lf 1099008066820260036) (lf 3383707)) (node (node (lf 15235113123) (lf 8486529212276024311894) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 82470352125974) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994831) (lf 900803495874592792))) (node (node (node (lf 112711552835717) (lf 954857686519414828) (lf 112711552835717) (lf 112711552835717)) (node (lf 352295) (lf 1103478676466827296) (lf 352295) (lf 352295)) (lf 6107619411) (lf 3211529)) (node (node (lf 1252030384833749010) (lf 9150620988537844842550) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1414164371814629418) (lf 5460866824533992112136) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14832853149) (lf 3391829)) (node (node (lf 88521223348365) (lf 8412679177889687191624) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 7453160222693544607756) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941351) (lf 954865384644313146)) (node (node (lf 12148056197) (lf 1035953266137808996) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300482) (lf 90166933520420) (lf 981897982156300482) (lf 981897982156300482)) (lf 811091) (lf 981868289167409176)))) (node (node (node (node (lf 2483101701) (lf 837755296893321244) (lf 2483101701) (lf 2483101701)) (node (lf 1450149) (lf 1103496267042521096) (lf 1450149) (lf 1450149)) (node (lf 114912724033677) (lf 936856480538820676) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495)) (node (node (lf 11879587985) (lf 98963563216948) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1103489671985922086) (lf 12148170915) (lf 12148170915)) (lf 1098999269653364932) (lf 3244315)) (node (node (lf 48930482233365) (lf 1026930672914726976) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 7305649318299359805448) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3457381)) (node (node (lf 1564831) (lf 9150593979034708475980) (lf 1564831) (lf 1564831)) (node (lf 8486430125394151096454) (lf 675621313871790100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196222757368004680) (lf 9150287705672744402968))) (node (node (node (lf 13221798021) (lf 954848890426392604) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1103512759985618956) (lf 26941055131685) (lf 26941055131685)) (lf 1695947) (lf 8121032793)) (node (node (lf 14161240211) (lf 9150593965840568942644) (lf 14161240211) (lf 14161240211)) (node (lf 12685058197) (lf 134701986414640) (lf 12685058197) (lf 12685058197)) (lf 48934106603545) (lf 3506485)) (node (node (lf 50031738724379) (lf 1053959967663112256) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 3473779)) (node (node (lf 1008894837821505688) (lf 8486529211176512684116) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57729796874309) (lf 81370840498196) (lf 57729796874309) (lf 57729796874309)) (lf 1071985919098699946) (lf 837753101091291160))) (node (node (node (lf 42334217805837) (lf 819749697698054188) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1103473178237517846) (lf 103915460010125) (lf 103915460010125)) (lf 114912724066449) (lf 991329)) (node (node (lf 117108257235077) (lf 918834387058524214) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 134703462809670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66526426767385) (lf 3227975)) (node (node (lf 15944730714125) (lf 128650377510976) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 6124985642184786214924) (lf 117111478853827) (lf 117111478853827)) (lf 1099008066820014244) (lf 837753102634795032)) (node (node (lf 55528357404677) (lf 9150621006130030886998) (lf 55528357404677) (lf 55528357404677)) (node (lf 936859236700815496) (lf 7305658335394219212826) (lf 936859236700815496) (lf 936859236700815496)) (lf 7584211049) (lf 7896161310237346398232))) (node (node (node (lf 918828891648401540) (lf 981879284283686956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 909351) (lf 1103492970118201376) (lf 909351) (lf 909351)) (lf 14295916691) (lf 3326217)) (node (node (lf 118207768879251) (lf 1008908577555349562) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 630578720528236552) (lf 105016045559963) (lf 105016045559963)) (lf 14832804045) (lf 3539285)) (node (node (lf 103914386137229) (lf 9150566955237920948296) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 693631314334793740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108016365720846502) (lf 136348502523968)) (node (node (lf 125906229502117) (lf 1117018059967430756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398212802) (lf 891803992664358950) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2023669) (lf 1008889886931681304))))) (node (node (node (node (node (lf 1335429) (lf 1035911484695953432) (lf 1335429) (lf 1335429)) (node (lf 1324114369164140578) (lf 1103464381204840456) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535388872717) (lf 882802289893998640) (lf 44535388872717) (lf 44535388872717)) (lf 2023635)) (node (node (lf 1695889) (lf 9150638997438796218412) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 1103486373316771876) (lf 62126769446957) (lf 62126769446957)) (lf 8043744303020015894674) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 9150539925943575281722) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855787295844221082) (lf 666607518621007880) (lf 855787295844221082) (lf 855787295844221082)) (lf 1843419) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 9150611991234194735176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 7305658327697637818380) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243941) (lf 1008922873824018516))) (node (node (node (lf 2483200005) (lf 85769423683612) (lf 2483200005) (lf 2483200005)) (node (lf 3959791659) (lf 1103466580496564236) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 936857581124190278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575)) (node (node (lf 1543675923) (lf 9150485879449511854132) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1103478677137915946) (lf 12550824099) (lf 12550824099)) (lf 1761367) (lf 3244321)) (node (node (lf 10330573015638421438472) (lf 112157702848576) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819325087) (lf 6494019600652427411464) (lf 12819325087) (lf 12819325087)) (lf 123709823778976) (lf 3342697)) (node (node (lf 53330676293657) (lf 8265105231896812109908) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 720657311219318804) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098538) (lf 9150359763266782461976))) (node (node (node (lf 1630343) (lf 981870488190664732) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 1103475377126588436) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1712209) (lf 2007229)) (node (node (lf 46732801155093) (lf 9150620987438333214772) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579116744491030) (lf 134702925807678) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 48934106505241) (lf 3522871)) (node (node (lf 120407060603027) (lf 1053962166686400576) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 891787498916200456) (lf 15235342531) (lf 15235342531)) (lf 57731139264581) (lf 3408249)) (node (node (lf 2886000675) (lf 9150639019429028773972) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 7674611229068567592982) (lf 57730333810761) (lf 57730333810761)) (lf 15906676909) (lf 83570400428056))) (node (node (node (lf 86321394720901) (lf 94565516705836) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 134700241584150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 941365585509941392) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 9150548930943806783542) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482905) (lf 1103512764146368586) (lf 1482905) (lf 1482905)) (lf 1558295504352788506) (lf 3391821)) (node (node (lf 1279039888305586188) (lf 7896161336625625464904) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747322053) (lf 7305577262904345001996) (lf 117111747322053) (lf 117111747322053)) (lf 61029808365607) (lf 1116976279532273688)) (node (node (lf 15369281699) (lf 9150612001129799385178) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 909811793030365210) (lf 58829979623499) (lf 58829979623499)) (lf 62129856716849) (lf 9150539907251877609496)))) (node (node (node (node (lf 1597575) (lf 1116976278525575192) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1103473177297993736) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 96764003287088) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691)) (node (node (lf 113260302041222) (lf 837768491032854580) (lf 113260302041222) (lf 113260302041222)) (node (lf 1466419) (lf 1103496268921569316) (lf 1466419) (lf 1466419)) (lf 1531272257522515988) (lf 3211543)) (node (node (lf 18143619768341) (lf 9150593969139103825978) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107381) (lf 675614717875765256) (lf 12685107381) (lf 12685107381)) (lf 15101255839) (lf 3490139)) (node (node (lf 12819112095) (lf 9150639012831959007304) (lf 12819112095) (lf 12819112095)) (node (lf 1468229559387750471) (lf 7305793435686459179020) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 62129454243913) (lf 1117010364392734806))) (node (node (node (lf 10000343173) (lf 8265042150715703230492) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 1103478675124649996) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 1071971067906293840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023639)) (node (node (lf 10403094675) (lf 954862084565925940) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 134701583761450) (lf 169328347856932) (lf 169328347856932)) (lf 103367511405016791359471638) (lf 3440941)) (node (node (lf 10268893321) (lf 1008922871206674496) (lf 10268893321) (lf 10268893321)) (node (lf 4362592289) (lf 7305703361494888349704) (lf 4362592289) (lf 4362592289)) (lf 7181492323) (lf 3457387)) (node (node (lf 88521357631641) (lf 963886876006727764) (lf 88521357631641) (lf 88521357631641)) (node (lf 48933703852103) (lf 7674638249566820237332) (lf 48933703852103) (lf 48933703852103)) (lf 131407411962059) (lf 8412526029114077249560))) (node (node (node (lf 145140366778372) (lf 9150611967044938924060) (lf 145140366778372) (lf 145140366778372)) (node (lf 103915728511147) (lf 1103490770289606676) (lf 103915728511147) (lf 103915728511147)) (lf 1513262256791060552) (lf 134156258083004)) (node (node (lf 117108257235091) (lf 837769593765707830) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503480342) (lf 1103496271069052996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 53332287332377) (lf 3473723)) (node (node (lf 981871590655615122) (lf 123152819290176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 936823496263729160) (lf 1613893) (lf 1613893)) (lf 1603336999258325028) (lf 3187075)) (node (node (lf 15235063971) (lf 8412724221582542372950) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877828) (lf 882787996242837526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856929895) (lf 8265042148516679974936))) (node (node (node (lf 112711552868493) (lf 9150485875051465343020) (lf 112711552868493) (lf 112711552868493)) (node (lf 401447) (lf 134700510019610) (lf 401447) (lf 401447)) (lf 1728595) (lf 3514795)) (node (node (lf 7822230220957683957892) (lf 1026920778115612726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 16442523736) (lf 1531963) (lf 1531963)) (lf 990912328639266970) (lf 3244369)) (node (node (lf 86322065875085) (lf 954873079682203720) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 666609717644263436) (lf 125907571875973) (lf 125907571875973)) (lf 131407143526567) (lf 1116987274648551468)) (node (node (lf 12148121765) (lf 9150621011627589025888) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 891800694129475616) (lf 129207314784459) (lf 129207314784459)) (lf 7583965233) (lf 8634040080386325397528)))) (node (node (node (node (lf 873787397950718084) (lf 9150395794262824747036) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450151) (lf 1103489669972656136) (lf 1450151) (lf 1450151)) (node (lf 130305886871693) (lf 891820484265033796) (lf 130305886871693) (lf 130305886871693)) (lf 2007253)) (node (node (lf 14026940557) (lf 1008905279020466228) (lf 14026940557) (lf 14026940557)) (node (lf 3691405347) (lf 1103475378334548006) (lf 3691405347) (lf 3691405347)) (lf 121510330785941) (lf 3490073)) (node (node (lf 48930482233367) (lf 918844280247222336) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058205) (lf 7305631303900850290696) (lf 12685058205) (lf 12685058205)) (lf 1794207) (lf 3375461)) (node (node (lf 1302683) (lf 963882477960216652) (lf 1302683) (lf 1302683)) (node (lf 127007486189767) (lf 76972793987084) (lf 127007486189767) (lf 127007486189767)) (lf 66527500738633) (lf 702645109048705048))) (node (node (node (lf 13221601413) (lf 7896161312436369653788) (lf 13221601413) (lf 13221601413)) (node (lf 128655344107691) (lf 1103496267310956556) (lf 128655344107691) (lf 128655344107691)) (lf 1712335) (lf 16577650871)) (node (node (lf 12013723795) (lf 981883682330198068) (lf 12013723795) (lf 12013723795)) (node (lf 12685058227) (lf 1103492971191943216) (lf 12685058227) (lf 12685058227)) (lf 53332287348821) (lf 3391797)) (node (node (lf 10805780617) (lf 1117009263874179136) (lf 10805780617) (lf 10805780617)) (node (lf 5033730115) (lf 7305766411889671651336) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3359091)) (node (node (lf 123705863938193) (lf 8486511196778003169364) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 7674737328758622568468) (lf 48933166964745) (lf 48933166964745)) (lf 1071986469458690250) (lf 7896026202248525037592))) (node (node (node (lf 13490135177) (lf 9150638988642703196188) (lf 13490135177) (lf 13490135177)) (node (lf 103915460059277) (lf 1103512760522489876) (lf 103915460059277) (lf 103915460059277)) (lf 123709085573325) (lf 1958079)) (node (node (lf 86321931657349) (lf 1053942375476887606) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282290327) (lf 1103492972668338246) (lf 12282290327) (lf 12282290327)) (lf 66526963769417) (lf 3547567)) (node (node (lf 1286173) (lf 1117018059967332416) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 5682263784414951669772) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820260004) (lf 702645113813434392)) (node (node (lf 8338730055520019054755) (lf 1026938370301657174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 1071939182068957206) (lf 114912455598217) (lf 114912455598217)) (lf 16040943823) (lf 9150485864056349065240))) (node (node (node (lf 112711552966797) (lf 9150539918246993887276) (lf 112711552966797) (lf 112711552966797)) (node (lf 516139) (lf 1103486373048336416) (lf 516139) (lf 516139)) (lf 14430150867) (lf 3227913)) (node (node (lf 1252047977019793426) (lf 1053942375879884854) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1414164371814629402) (lf 5682227753418909384712) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101305045) (lf 3424597)) (node (node (lf 103914654638229) (lf 8634040106774604464200) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377182341) (lf 7674521151578461880332) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191) (lf 963872583899070522)) (node (node (lf 15369412773) (lf 9150621013826612281444) (lf 15369412773) (lf 15369412773)) (node (lf 1053955576194228418) (lf 882796792335859750) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 811059) (lf 9150566928849641881624)))) (node (node (node (node (lf 4630585349) (lf 9150422815860589019164) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 134699301928968) (lf 1351817) (lf 1351817)) (node (lf 121510062301325) (lf 936856481612562500) (lf 121510062301325) (lf 121510062301325)) (lf 8121147479)) (node (node (lf 14027071633) (lf 1116991671687970868) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1103490771497566246) (lf 12148170899) (lf 12148170899)) (lf 1098999269653364884) (lf 3375389)) (node (node (lf 48929945329673) (lf 109958679560256) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 6494001586253917896712) (lf 35738356244535) (lf 35738356244535)) (lf 53332287299617) (lf 3506533)) (node (node (lf 1318945) (lf 1026932872743518284) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 675621314945531924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282196226605860044872) (lf 7379472332187444281368))) (node (node (node (lf 7231862348606289805445) (lf 9150539909450900865052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1103464382010146836) (lf 26941055131661) (lf 26941055131661)) (lf 16040714443) (lf 1693419988264484952)) (node (node (lf 7748434236364146507923) (lf 8486529193584326639668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 1103512762401538096) (lf 12148056213) (lf 12148056213)) (lf 53332287348809) (lf 3522869)) (node (node (lf 1270046982634954770) (lf 117655261069376) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14161584323) (lf 7674728314962298044424) (lf 14161584323) (lf 14161584323)) (lf 15772442819) (lf 3506547)) (node (node (lf 1008894837821505680) (lf 1026937270790029396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 7305604289999667413014) (lf 44535120437257) (lf 44535120437257)) (lf 15906726117) (lf 954846689523925016))) (node (node (node (lf 1206988891270258692) (lf 9150404810258172526636) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 1103478675795738646) (lf 130303739076749) (lf 130303739076749)) (lf 123709085556881) (lf 991297)) (node (node (lf 99516339626117) (lf 9150503894947532996662) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499317) (lf 1103512763877933126) (lf 1499317) (lf 1499317)) (lf 1794139) (lf 3342663)) (node (node (lf 18143888187405) (lf 1117021358502264896) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 6272559594774731063308) (lf 125907571876035) (lf 125907571876035)) (lf 1892455) (lf 954846692946640920)) (node (node (lf 10773132750418740527108) (lf 9150639020528540401750) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 110514207752328) (lf 7305676349792728727578) (lf 110514207752328) (lf 110514207752328)) (lf 62129856913489) (lf 8265096191712208519192))) (node (node (node (lf 918828892453732493) (lf 9150566939844758159404) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 909375) (lf 134700912541728) (lf 909375) (lf 909375)) (lf 14430134467) (lf 3178765)) (node (node (lf 118208171548823) (lf 102262098100282) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399583387) (lf 5534689829625983565832) (lf 103916399583387) (lf 103916399583387)) (lf 14832803997) (lf 3359063)) (node (node (lf 6936696433977169445004) (lf 9150593976835685220424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670170696942895236) (lf 693631315408535564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622) (lf 963880280480464968)) (node (node (lf 125906229436549) (lf 1117019159479058534) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 91266445148198) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 9150593950447406153752))))))
set_option maxRecDepth 524288 in
private def p25503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce41dc838d1a9f1c8c0274d4d8a7216da6a5c4fb0311352600f83ad071a1c8c0264d47805a01ea6a2c5c9085d350e2758c3c99eb0cac67a4d4185c6042a69fc2c501e9347619d84b31a3933ae2df8cea99e7007402745738a8233ca2b6c56d0ae6184266ec47519ba12ba69ec4ff0c9d0d1e1a383450c2134ee1a0837a9a731c6c38584e09a6f11cc2704d3588820e8a203c019077e101c699c04d198a0182698c5c10b7534be299855499c3010c6704d2d87fe0182695c019009506fe29181be9a5306741944cdb833a336a693c19d18c534960cc80431975348e1a0837e9a431a2c3414d1f997206aa68ec4410735346e14982f49a33101c0304d1789fa127a68ac4350735344e28f81aa9a230cec1bd4d0f8c26193a686c0f70d1a1a1a685c6d30bf5342600882009a0f122c0664d0586760e8a681c6290e95340627e864e8cef19dc0274cff88860cec1ce473f87921cfa67ec6190c260bb267dc6690d6933e621a83a284cb110c047426184ca192c1304ce381661b1a0bcc035012609740bc807899bb1c1439e4cc38d1a330a636c677009519c633885fa8eab025c20e807c8ea70cec1bf47518b86099a3a7ccb3009505ee0bc817b0c9d1d2627c81be86830d0419f861084bf00d412f842500f91d0e12f8cf88e83012c6598cc28e7f179c228473b8d821ad239ac47306a21232399c535002d19060ba86408e63011c66e472f879231b2315c6130c551ca60968ce28e371d2439d47038e921c0a38ac7490e351b9e3a986e680031d0c000468b8e861a2a371c74f0e611b5e3a786e28da71b5c36946bf8dae1afa352c6d70d491a6636b86988e1f1c5438747058e2a1c1237dc7150df51bae38a86ea8d471c5435147278e6a1cba374c7350dd11c7639a871c8cd31d5433447258eaa1ca236ac6d50e4d1bc636a86f08e271c4c39246ab8e261aaa354c7330d51199e3a886668db31d4436c45fb8e8217ea39ec73f0bf51cde39e85fa8cd31cdc2fd40018cd20002333c6670001316e04f8c5a8aaf18542ab42c18c320b02620c045188108460228210893f185c24f439d808e0e72081c0430205042602181088217010c085405980820162083c043020d041602181048aab18542aa455d8c2a15722acc6150ab1156e30a855a894b185c25244a18c2e128224ec6170939128e30b84a2873f011c1cf43a1808e0e821cdc047073531a61a18c68986b011461a4cf984ba193a67bc121035533d6664804a99e714fc00b4ce9808633a2678c41d08cd33be2e0864e99db1aec358c7350d6133ae29985ba8c83024c0dd41818b8a193a0bfc1810c9a05fa315c62b0c8133a60cd810298bb148c62e43a3808e0e8a673c2430046017a672c0130701338e022818d05ae040a670c18d011d337e00a838087af00c41eb4cdd814210d40474cdb8142336621b808e99af0cac0d44cd5812e0622391c6db0ce515ae2b587390e45334e022808e99a300640314ccf86720ecc1c647398ea61ce42fd4ccd803a012a178c0ab05e20b1409f8cc30d3b1a4434e46df8daa1b7a665cca51979332665c81a8998f017c0268cc58cee1a0a661c0ab01e91ade3a986b68d971d4c365466f8cde1bea384c7530e111bd63a986f499830a4c1584cbf85260bda65ec293055d32ae0498caa8d131a243a88674997710e40474cb5812232d265cc6a70cef1d0c33b46c98eaa1b22635c02f18d532de00d804a8d6f1adc15746818ea21a02656c5fb195a1c5a65ac02d00f132c6016802f030d1b763a186dc8d6710cc04746918e861a42335c66b0d6532ae0ba8caa8d1b1d3c34646ad99621ab234dc7510d351b6e3a786da99671a34658c74f0ce532be3a88688995b1d5439b472b8ea61caa655c03300f11b1e30b836709fa1272338c6710d8d1d2e30986408cdf19bc3a54ca980da10c2653c13d02c132963a38ca38ea61ada650c623070e12aa64fc1cd002d1b063aa86c0993b11cc2474c9b81e60b2a39dc73b0bf51a8635086f78e921bda383c7070eaa1a7a34bc66f0d2d326627182f70da31c3c38a86d0992f1bcc64ac7550e0d324e09e82f88cdb12ac1f3870309c219b43854c9189c6323e2fd870b0e921cea646c6f30dff1d5437f4c8b85621a8435cc7490d71322623a84e2990f00440098542990b140403681b70309320e0ea82349903189c261846d81e612b2231c463010e11b263fc6150aaa192424e4c7d897231ee238848c98f30014009837a98ef0c2c63ac1cb0469315e1a18c5698e710ec1a183fc98e331c45a683b1168d31c66368b4f076a2d12637c311061531b61e383af169131ae020809902620162349c7330d2507360e681cf0c2131a6023843b0735319e21e83fc98cb2224188891498c711140474c618166121a62fc4f90859317621b851b8322146a0e1c4f9086106f60e180850379316e291843708d5316604e828c98af10ec1fa45258a4a193a62ac5210c9d314e30c81f70ab9314619e8c5087af010404d83d700b13146208843307e907b60ff81ed002d313e28083190c9d3136280864e9897074411945a987ce16a2624c7470e331d4c38c4c478c021724622c4f90c9d310e1f384e6988315dc61a4c3f88b211840474c3d817a053a61dcc3b137212ec4e84c3b898213344d74c3988f611f400b4c37852a0c7c17a4c3583a20842619c287048930c6225844d1339) (q (ReplayFast.packedGroup 6 0x2c2c5908b1715f62c4c5948b3705e3056c1784b25808a01041da8b2504f62cea596c04700822cb258fc08306220a3458f4769808a01043b44b33808a01041da826f16492cb659a8b2f076a2cca58fc04500822c7c13d8b2d05f62c9e13a8b2699e3174c32c4bb7801e000c30b861506fd2ece20d8466974718c47274ba1801e000c1bf85c506f51c1630a85c50e091e465888d030f221e4a5cdcb9b07920f2c6144b9b984a0f3461347918cb61e42581ce6f008e01045818b9b176e0f245dc4b9b8082011c7378b0300862e6c1d2808b010639242918bb9027204641e18bb31cea1d8425c875f1b1239cc6788047174239c45d14e758082011c581804317362ee408c852302722e8c007800317e6140c1bd8e73083a2e84738c17f1ce22d9a724c3a51c9139be73783b9076e2ef2739c08b0112020c0058155029e0c4c6788d4a9ce3056c3ab4e6f808239bc1da8b069cdf01045824ddb8c7e19a43a24b118a3a2c42690c3191bb52c4669083a50116020c2358b109cdb14c42ab4e6b8c16181425a4e698016000c07680e91ccf18643824b11889a340c0208b111699348622683a5008e348473383cd1c923092733cd031622011c6144d21876e0ee422683a51c9230b22c1cca3056915fe2c186050afd2f6627e8d829623135c26584bf0f122c443c74b8182be34825bdcb7b17b205745c04b7b82be05645bd4e65882a05fa5cec115173939862e48077086111362268d031cc1395e044800b029e38dc0aa4b118c5e395a57bcaf715f205745884af782be056457b4e6383b61542730c65d0f2934860308d210199124631384711c1a124272fc3590db219d272ec52b0a9532862388ca09cb7171c3274d49866a352272cccfb055d362e6c58d9c9caf011c02184770969395604480830381367e18c8d9e989b328c15847698502088a382c31718991b1638286c48eb31da43ac4e53818e330435e86fb1bd539466ef8cc09c9f0114021832505420b72726c047008a392e29885809c93022c041846a8b6b16cc2da857a9c8f182c30781d69c8b08e411a82a11c870c4418346ef889e19de33b86ee9c8300b404880589c7f175429c857a9c7b105471dc33d07e938e6318865889d713ac0aa4e378626313271ac34b0c2138ce01d83e106f938c61288e2f83a208d2716c17101e138ae18c81851a9632460578154915b25642e9895c8b5316a441dc7270e19204e30f87af8cba196c32f894f0f33143449f45478d6a1afc334874d0a8e18fa3b8c7710f5e1e64063883a8f5f030c06487e08ee31ebc40980c511591d663ab875f01921d623b4c7710ed2031c3b54771818a030c3b84707852a04f4648416389c61c1c0b14e1580ba3852714c4770c6e184267cc3df19f20f8a713c47b06f938961aa85f38a5a152a2f8c5f10be6378a711c3530b2e152a710c3550be9387e29885549b1b155c2aa803d1b19387614f80d50581386e2e7852f0b49386618c85c900ee099a70bc35f06de005a70ac1670d42124a672c00519c9384e01b80809c2314b42a68d8b9b161c82707c1ef04c138363798e0b8dfe12b2704c0c51bd5381e29c85d30b79381618e86589c07116c2934e0186ae37fe39e8dfd8df612326fdc6fb0e7937e6280842c9bef1c7435d4df58522030c1584df385220ac25f9c4f71b052e36120823d17192e165c2823f17e537c6296854c9bdf14b411485a69bdb0f9c2704c9b8c4e326a6f5c471097a123a6f4c62701e612f406284ad191b32342474de78a5a08a46f2c3e70b55378e2478de18562377e35f86fc8d9f1c9c3674ddd8e3a152a636c6cb0d851a9e63686a69bb70dc410041d5998a33420e9c1d303aa18426eccd91063201ea6ebc569071d077e0e281de9bab0654181814c9ba702746d84dd1813a06440474dcf88860e826e6c1cb046526262cb8593131126162c685910b1226126d6c18f1b59357627d84771ab9372e296854e9b9330d41114dc78cb625726e2c6631401370e33189ea9b831bdc3964dbf8b7a17041fa42cf813e024c5b542c7858e17cc1674dbd8032100c0304dbb8c121d2a6dcc03901d936de2bb8210827f1d2c17640ab815604fa0dfc6750d0206fa696ccc500bd06fe00c81bf0a4611940ab8d2c9a0f00a46834db58b8216e2344c3c30916013434480cc9b67199c33a4db1831e023a34ec0a702ba04fc34e80f69b5f00f400b4dad8a1a07026d5c6350c2136a62b0838c9b4f064c05a810a9b4b11041d0438388760e0a6d1c19506060ca26d0c3030465367e280807703113676295854c9b3713dc3274d9989ee1272078c0af029903ae078800501d5365e23c86c69b2b11e424e4d93812e11a21c1c34307390de61bc80090705364604b807c9b1f00dc20a8d8d867a0dea6c5c6bf055d36262798479093d17d637a87190a9617d42464d8788f2128a250c477094136161b584a49b0711dc24f4d8186e2156a6bfc22f18dd1b3637b86cc9afb14cc2db4d7b80ae0f8a6bcc537002d35de38586f7091d35d61b484309ae7038425147338a6e1cca6b8c3110c9d35be0db81b1011d35b607182c09ad7036c24f469f8d921a7a6b4c22f0b71359e11783049acb1ba43864d6385260be26b0c655060d357e29685aa9abb038c24f4d5b88e6139a6acc093011d355e325864d084d355601b807a9aa70fe41fe833d038506fe04f81be9aa3) (ReplayFast.packedGroup 6 0xeac5a082fd00522d2c57e83390002057c1ff875708ca352c032817e849f01040b880c1008604e401383a5169a0e9c2268b410ec62c5429342058eb601045a8876505ca16643b341c7804e096c58141bf8c16127a0b9c027008205c4086810f16322c0c2918e5480030084053805f0d061a44000820501e900a65a4808b0106000c20e84651bb22c543274027874a071c5db802902e2009c0df8047074a022c041800302e62e6c12784651bb214920dfc25d074a011c5cd825f0222022c0448083037e32da17ec00f000610446288d8906f5097e5c983cd17210976023804317a20f345e941c78052009c02381c704b7148c724424f874a011c5cd8b490a41071e0e383c9078630520e3cc17077e30920b9cb9b083a14820b6c3c5159500a6013804700522fbc02383cd17d900a6014824e80cb022417e832880530e94045808308d6009c0b8811b00361a9c28e802702e2046c0448047008a002c0d5815702be00a45c38b7b029a019417f82751715019604481570016011c0b8802700522dec0a784f102be0e940328b49171e0f0c5c84065808e28cc327402982ae011c1d28083000601ec27c841d082600a40328acb1801019602383c315b6020c001807b09f20e9460040298106055c001807902b2046c00d8089008e0114021800b04ae0974188814d17c62f6c5ef8be117ba2efc19b8ccd014e00a433a4027808e01040b88b81004e2d1a02fc15f00c100a60e38666804f0104023804316160e940448083001e000c08980270912132c2458b3d06f6017c014874900c900a6020804700862c2c08980c10112002c09c80290ec21d8c5898503029d01965d08041008e28643278041008e01145908065162605b413d8b3680cb010402380431616029c07b868f195e1a04007800306f60ffc0228b210106019457d807904ae096c5934065814e008434e815d00ca032c177823b055a0c6a02fc3a5004e12240078003008e01042458b3d06f60ffc0218b0b0226029c0ab805f15f6008407b868f0d02018202fc3a5001e000c1bd8047008210743978b44804f010402380431616044c060808900161e0c02f8afb004e2c4c0a7817302d604e43af8d830ec1009e020804700862c2c08980c10f06017c57d8a190106000c013807b00f2172412f841f0d0e1e2c09e8d710eed1a1e2e48bd90f0a04f46b88774883f011c020841f08462d141dd8b3c84bf1db45ec876a8053010402380431616044c0608b17027205643ab40278082011c0218b0b0226029c07b868f195e017c57d80c102ae03340148027167a2c7412f81390ebe1d8427f8d8284bf020c12f8041008e28640bd405f8082011c0218b0b014e017c5898d0d1805017e0108041008e010c58580a7008a2c84044800b029e05540ab80cd0d0e1a2c34686831a7e2cdc181805f165e2ca23c1cd890f06140c68187878f0e135c3c44b818082011c5c08b450e5e2d1a601c02102ba03320b6c089001605b417e814c962b003c00184f716292e060b88041008e010c5858c030a462c5c08780a701820e94045808308ce0ffc27c8b47027212e43af84a5083a2bec0108b809813182c2514c038082011c5a384bf098a340c3c94c019802193a597c23f04822cbc10e8b1c9803022c041842108cd2ff602380450c661602593c26f164d2fa60ab8b3b822a347c0254b2d8486018a595c229186d2c96044800b02aa0c4c0a74b1f8dfa1afc15a466f8cde1232588c3b507822cf2581c04700822ecc59545218a42305c1e68c188a430f0c1e28c28851b0eb41dc83b71841093e0238041049e1cbc1468b2d16890a361da83b7169d093e1278b3b1659093e023804118e22d420b8cb1116061e440b8824f07660ee41db8bfd185a0e941d983ad076e14845fd83b918422d243278b250112020c021821d17ea2fc45ea801d022a012c33c86a903560a34188825b1c5a2e5c0ad8be88a432c7c2908c1c97fb05c412783b7077201145ff826f181d2fee5db8ad097670edc59dc3b9076630b2127c171008e2e6c3c88171074a011c022852116762fec56d8c29078a305c5a4864f049e09bc604424f808e01145fd8083051a093c13a8c00967705c41e683c30f222c0c29083a5008e306456e8b3b1692193c5fe8bb318252ff6023804504f62ff25d9c045008e2ff4044832905f609d46014b498116020c5d94b3b808e2b740228bfd0116020c005800304de302c17184670836193c15e80e706320a32599c5d31a992cb60238b9a82e3011c020817118e22d240238041165731c45a88047008231c41d78b4e964b04cc0058003057a05dc0734b1f801e000c24d8b1589f20dea0b8c3a50116020c0b8846684a72d241d48b4282e3011c020817104a61da65a38b4107562d42129c171008e01041298b3d07822d22129c04104a50bc650f83b51431094e1d483b5168505c63c88b030a460e94044800b0006003420e841b176e315415e8769043a2cb458a817101de0dc41008253062238b41784171801a0c640b8831304660bc258ac00b000600347348d2101cd0bc60208089008a010c08682e306522cec5998b0d16462c6457e8b1516560bc459c476996061e4420e841b074a2edc62a82bd0a460224041800b00061da458f8e2d165a0a34127831901ce02240228041021a0b8c1948b3b164a2c8c13d8b389677011c02280430082))) (q (ReplayFast.packedGroup 6 0x19a438d86b50dca1cb415785ab881a09042d54e9188121ba437c4e8f88e6138a746c183030e024c03e4e8b88e6310a744c007002a0dea6d5c6150a6236aa4b9c9730f193a1e26684d109aa1f3a5c9c53703ce156a58bc5010b8a00240398375172525ce26784d312fd22ae148862105912296189830706120a9c11a48a193c611cc4dd47858f0a229c45e84cb11611e16452878509ae2282452c8a509a222aa3c6c7ff0fae132c3f344bf92e61e3458b84be9d0b00442438e6092e73a1c4b98e849d0f269c4dd84c512d125ce25d84d112e53a164bf84b913a512fe4d884bf12e13a0e29785cf0b4d3a0673b83069cff0c4c73b80171cfb05146df4e7b862638d40a283131c6a37640a181049cf304b46ec4e77854e0aa400b4e758a6e075a469c6210c3e234a5c9cb93085d39ce681894e9ce307e42ac4dd985420c943188dd905b939be22286588eb30c143ac86109cd30cf41fb4e618c2a0a9c29b86109c5713fc7154e578c6a0834298857c841f083c72ac5810afa110c1cd4b278b8a2c9a727c6150b8a38da724c05b048d38d61508325060d320615083250609096e316825a8e071c2c3818c809c5b0cf41fd498d8e061c2a4c1c98d0b2616644c1498d93f2165c4c64e2b81b612926cac4f31b2938a61b8849c9bd321fc60188ea9bc314f43084dd99c5e0c126e0c4fd00e60dcc2184dbf846a0c2a645c3c707820ed460a41658522030c64581649893312431f4d7d8cca212a6bcc53703ce155a6b9c6330c21351e150830c9a7f17cc6fe871e9a5b11cc690c4711399347e4f6866512ad32a62808ca89a1b0d5c58545f586ae17d2663c05707c132de2fe85ff0af5325e1128d5e991b378424a4bd997b21c7a641c29119f637ca165c31d059531c62978c55852218943344c518aba155c1ba8d78986f37843974c0b8b2e3892601c29103b60aba600c03501012fee14882ae97df0d2471a49cf897613344e74bed83b601741244be98d7e0aca5f1c43f011d2f86237848e97bf37dc15945f98e3e1c8435f86fb0bf20aca5eec20d0b0117e62fc849297b7025c03d4bd98df612525e8c1d9055d2efe4f684b713b12ede1ab8c7a976718cc2bd4ba187b200c41f04841897621025cdc62f0c212e4e1fe843308612e462c98595131d2e3e27e83731ae52e3639687150be51b46000878085f31b4417c4b8b9716198432d89ba971726e432e89c8929f253c331865f170f19944f9494f970e197432d894e970f25843308950970b14bc57d4b819702197432f8896970322f4332889e9197232c32f889a96fb004c00480ec96f71c9c6af4b4b9bbe12325a4c0c105612ce632f895c88bb1174047447f88fe005a59bc1af011d2cbe1a583fc965b027c0c24b298df61c7a34ec5cd0d392c9e1b48e1e964b064c05a814e96471d1c65186f5056217e42474b219b82123a58ec1f30ab926063128980962f130426b8966962b31843084b13802e0aa4226c4810c21107e20f844c961711cc6ad8c9709191e5e06480c70f2d2c0e35c870a95fb14bc6854afb8e361cb42d54af78cc6199445d49f1912e198444e498b9316199433189f093172534330895c93130da42ad498590b203244e449818e361cb2464c89b0cc623223c9c4cb099a261a3c8cb1f092906960d281608f1b132c26684b712f51e2e26087dc8f130a2c13547878e4e386a3c2c4cb099a229a3c1c4cd099e1eca3bbc5871b151dd627d8e2a8987187c261476d971a2e12347c60d0d1d05c62e181708a43008c596428d851a14823b5c6171c51077e00e81de8ecf16244c4476588e237a2032c019198d017e0cb80648043008402f47638a0239823b0c5871b391d7e04b8dd88d230a6c348475d8b7e35f212fc19704bd1d6e0cb8d428eb316c4641475787f20fdc23c833d09451d262fb82ae8e5f031c6f546a7869e366234ec31d1c711a4618783048d1f0c1c186831119051a2e30685808d0f14cc2df85568cdf36fc2dc466785360c3c1834503887e16cc2ed44eb807203ba261c471098612ec64644c3897611c425744a189ee127a235c8030fb20d5c3f244658b2a163c2cc89f6883f107c638444d883e2d3c3978b50883f2ecc5cd42ff8b0e16542c9898a85fb261c4c28980838f00640e3425f817a13aa12ec0911a8d096e3088341049f14f400b4205867634520e3cd2d009505ce2e0853f07da16da0b8c22f04c5009e25e84c3099226ea000c0430002009c0b883b707722f520b8c04300822c341da8b0e811714040c4408989fa128a041c47309190196276814e805311cc3374003890e1842000c0271606000401383b9075a0edc61080270f2205c4000825b074a0edc1d68bfb077200a45a48c5517e20104060804302721474088801b00062c946c480650eba0c4c187875880cb022400582ef17d20532001c0410182010c09c817f0eae057c0ac8b7c8003009c58181710002044c01384a90182000c0328523074a022c041846502e61e3426b82eb0f1d05ce5ec8d030f0e132c268879280cb148c0e34003822612a406083a50086010409c8761038e2fcc2818065001e000c5db8029169205cc72b837a838f1d8c68184d70ecd05ce060804115ee05fc3ab40658ec20304250875f099614343b1400182e601040b880c10086071c09c8b19143e01145918027074a022c041820505860b1459c824f16a2) (q (ReplayFast.packedGroup 6 0x1de6000865f0ef135761f38998928f003c3c0c3130536038c1608e7d1ce6357430b84fb0c9e172c25084a508f60d9c20d85110736087c1748f05083e1e0244dc1e51e163c12432c7470c7d151e239847113950b860068234801f003c73982e105360a84432865f1266141c2a3486585c20a8414d800f1ce6219432f865b11b222742838b0b08e62522432cd3f001d151e44d894710ca235c0ed829108e6188415786bd0a8e3b8a585c52d1ded0b8662182e1001e364432f8e731026232c189889d126a25244ae88670ef6076c2398b0b0a5a396449388d90a1a3c626c8c65b001d0b860078c430cbe0b846e3498d8cbe196c43342e18cb6197c4098d3f0626252423982e11de218fa170c2e111b2252430c83131ce616244ac862d0a1a0b9c760893f0f8e04ec4c6493988e611c449c42e19ce614341704d3f8cb6343e32f893485630d5c687400f801e36ec3018e7309f60c4c76d8e730a1a0a8414d828f1ce6141c15888ea90e3198c4af42b1811634fc27d852d1b223c7c15881b51c062c8443842b19b8a0abc15881db018e1e9a6e2c6b50cd217c459080c70f9136464e684711bd134fe4d88877138e23844d984751dfd33ee49486631349003e5a5800e974722240ed88cc92fb3b7c041487192962584490847310e123ae6e2895e917321fc45c88eb12fa076c14883551dc12d2e2868e728f2b1df4331879491f311d44c6487186aa165469f400f9ce613ec189800f0bfa193c2e5862d0c6218a430d8c431b863c7c4388b2112be14b447c4b21855a198c67d48f990d2236c4b0895b03b60a44443ccad0ec121c63148c431b863c7c790862d110e198c438895e910f18a444388cc91970c4c1938143060d221e314863111f6278478f88870276263477d488786263582438c52d1ce60c4c27d889f12c2256c2c385cf1a7e2c841a7835502762484764845b07ca10a40b58526801f39cc27d8313001e2e8c78a8f1f11963c844388e7b1bb2320473c8235000e04ac2938d911a9521c64388887134623e41ab8b4b180521c62968b0b10e2266477a88de9197003c5d18f151ce60c4c27d8f211196186476d4d0f86aa2592465c8a91616232a5d1ce73062613ec2e58d0e965f1444789400f9a063c5478f800f0c32022c7698663165e050c67d8ba31e313bfe2968ef499f7280444489e11dfe23ec2968cfa9deb189c77a4ed39e2a3c7c007861901161df44af89410a5a2cbc09d81431e323b4c46d4f199ce60c4c27d8e7b1cf2115c2934ed38e361c2c271408b913e198c466400f9e2a3c7c6218e731cfa0c4c760800f1e32184419285291da60ab40458663111223ec4f08cfb1dfd022e2948143188639cc434896111b61df44a081db0c4e0a4478d873701161c743b0895a9da73c841898e731cfa310c760800f1e320c94308814302763c5478f8ed30cc61e544668f1b1df239fc0e682c101b23c72769c6110a520c4c73981430276310c27d89610efa257c44f8f1b08ae3be40458e7f12b607342c385cf058234fc764816f1da53c8649b866313913c566218dc39b86252a6f4c8eb19f637a2789cd6f0a4d321643781b51c052cbe7398313060e36fc6428327001a3c4a045ce7302860c4c29e8e7f00e614446b78b2f011600ec78a4f1f88e611d44d84f1d939223ec40789e108e6263278dc34106963c5277cc0df1df13c663ac865885c30b8473d4f1782d2149a007c1430c0e121c007834106923c5627d8457085201b4789c511011d115e22f8457011d310e2838e72971f183c5c7483b9076310a788c4c113513b8677082ae89cb169441d84e49e1f18cc308824f8a76093a77bc6211ded3c3629e820b0b013c2e61c8f0986c2128a783c0c1069e1292782c1e503ea005a781c635041a14ec1c985809e03015c1ef4eff919a300c47d4efd992a3a3a590c29b18ee0c2c160822501822c8277dc2e7101d3be60fa82c0971b2e347674ef7852219a46ff85470e8a0abc2a4863e9deb076c72cc2911cb13bce11285cd0b4d1fa626a84bb0fd13bc63a38ed18e321bd46f88ed1091d2636313898c9ddf377c2494eed9d621ad24c6c0f313193bae31382910e79258e1ab835512c53ba6238852d1bfd3b9e1488c368e771cec1584ee586a22f3a771c6fb01053b866fb8dca931b26342714edf9652372a76ecd6508113b6e2e5864e9cfb0c4c0088e7c99f7189c1488cfa9db301cc0454ed78522031c1584ed588ea1c6e14886270e35342601c8d089da70d3c1f284289da303040ec82c096432c84767c52d0b4d3b360ed824919da0ad25c7cb8f06c239da708c29103b63842765c12b025a060a4c6c98d0959117622a845c9d93356c763c83b0b493b160238264992f00542434b0b87ce0d5c0418b0b0df204ec3938c9706151c0e23a87029d8336fc18580111d811c0e3818c889d870d1c1d14ec1802a121c0e94ebf86ae34fa6f1c29108e6378a75ec183030a3aee01980ec9d0b00547424eb98c4611c46ff44d989b225c275bc38718513ad631686588d230c7411286909d6707dc2ac4eb1992a138a757c0df03fe0b02756ce8d1d5700dc0c34ea9842a1602753ce2f05a60c121b7c36f0ab130de0638c369d3b0d3c74e4ea5887a0fda751c35118f93a862c889589d2b18cc74a4e9f87320f8274ec1d90ab13a6e29885589d330e645d94e978c6a3a561cc85809d27) (ReplayFast.packedGroup 6 0x21404684669e9310cc734437d800a0df27a3c29505ed3d160cd81089e87154c798437d80260df27a0c3d70a4d064e05a81929e7f00bc0764f3d8132070279dc43b06860e8a78ac5bf1e293ce60958f37815a041a79ac199021131360638c4c9e6703246f94f31807a0802797c30f05813cb602b8e9e8697182c277834b1d493cae28a8e7d887a0fd2439c8731cf93ca661c849c9e4f120425a4f258aee0f7a791c03d1749364e2098d929d03010c74080b5002d1ace0c5809f0d65336604d8041033a336278ec33907153c6e1e184051a653c6605a805e8d13006c3444f178b8614cc0f985569e2b14cc2dc46e18dea1b82789c5391ad13c2e0ed87609e0716842ed4eff88e212aa0d4c1a91972013258dc111021e2c6a77dc2930cd13be614786689b6736cc027473b85221cec1664ecf844a3b3a6b3c3111acd35a62e18d689de30dac70f47dd80ee1f72701c4f91c0535ae27f8d6a9d5f0c5c7574d818b8e2c72215c5c51b0105c6188817083d7171c0f54429885619242144ee389ee149a770c1a11c993b7e01780589ce303246604e6b862a193a1bdc03b06f532ee04f8cba9c9b11cc062848f0d42329a46bc65f11ad0a8e15282a30c6a39342988f031c2e39c43e745858b72312c2c24769851a1da2080c1011cd50e76080839d09693b6e10a82dc9da714c473fc635041a395273dc09100f9396629a83650aa935d66ba89369bf315d43084de988e6124a6ecc47908fa05520f5c53703d6155a6e3c18b02a9371601d80ec9b23036c0da817f04be127a6bac921097225021adc35b0976134448d4d5d86261eda68cc36508f6128a5e0c19d060d0bd611482f48327064c0824025804a34624e6c9cd1aba277a5d2c33d002d2e761fd8535067a156a586cb0d174a2e745824b0d96322c3408d8bc09633043c0888b189a8b0d241fa439d88820e720a0c1410306063405f4d219e3e34844d94c858c6a1f3c3084b8f81721842226c63708992cde2ab860d0a6a14dc1608b2181a2005a4b9c29d053e005a3e7c2a30f9d1d5601b875490df21bc44084cb10ed1f3e15280168f1b1e343e584db12d11e3626a84cd0f9d13664b9878d09b226ea210ce1d05820a7400b42e185c21082581c63709020a94308497789fe30e400b80d3093d25b603b8df8816302c405986109173170c327486d810e02340e0486b8a0235d20d9c1b3166d1f762808d44889311243ee47759ade023c03587748fdf0c6429985c3045e16e43f781490cae0c223f7ce4f0a66170c11785b90b7610fc1fa833d03e6156a3eec351099630723e9c5c306321ede27d864e8f5718e44a74421884224da170c7ab09761eac26a87c0801b0b8400647b588820f823d6c4c90fc91eae49584c90f7d1e8e4e4880f097a2782210c941097a1f22170c313054239cc64088cb05c10036007800d08411e8602b81388f3f1e8426884d50f3d1e8643584dd0f411de626884dd0fb9003673984fb062600343bc86170a1a1b4432787b50f561eb443684dd0f451eb626284c90f3d1eae3d587ad12ee13743f747ad8fa6165c26e87ad1c221eda3e9c65f12351eae26284c90f551ed627d80db036a376425247ab8faa1f4c3da88b90f551de60068e730a1a13ec3bc81b51c061e023bcc77910e721cc25d84d50f4521ce43984c90f411de64b68779135b197c495496d897613543f787f10f5a1edc45cc5931c211de6264865b0fc9003614d800d0ef236423fbc7f709a212ec4bb47f792da13144d647818cb61dbe32f891f127e12e449a435b92321314495400d8536232c1898e731df213ec22d85270a2206dc00681690582087c0f283e307c20d6c0238e7e8da3365c6f44421801e39cc27d84211a061dbc6e3850d10ee13ec43d8e7d09723212210c781001e340c4758e730a1a39cc5c787f708b63c8427d83130da20a3c30185070116193c45c81db08423c7c76481b5030a062409d80c109c62c0c15946d19ce62e3c3fb845b0da2232c22b47f79ce613ec28685270a0e06d43fb8f1f0116396459087c8801b00346df4b8f9ce613ec6e2860f0d8e12743688b8e9b8f37143078b8f093937166e28dc68f0339cc2868e7309f61864189864f1cf61e040078ed30a4e10840c480d91a063b22769c2e91ce606d473d8781001e3b267908e590fae12e43f94e7b9ce613ec22d8d030a4e06d473d8ec18f92198c4074e7d90ee21ec25e87a69cf739cc007850d0f020ba472ccf21097a22964f0889b8cc625023fbc9b3139a12f43fb400f801e229472c8e7309f6183c24f80db0c72226c15082ec99d333a425a4e7991ae1f14079893c9c4714b47114e59914a003c30b8e7309f60c4c621864f0b9636446f48778918b16242c988c49b2339cc4658d909bd313ec1b3845b0d8e129423d84fb0a4e05d463384289673196c59c400d801a023a6ecc41b0a4d36ee0da8526914b39cc27d800f0c2e0c4c32785cb1b76371c307849f093a106c78b88a49b8f39cc18988cb060a0b861708d909b7739cc27d800f0c2e0c4c32785cb11360c946e2860f093e036c6dd82ec9b8b0c9c73984fb062636440068dbf1b8e05a425084a50c0e0d9c6e24dc78a4e195422d8dc58e961b426c8c4fb08ae2cba4a3c33b073d162e2c589fe9137003c4a3829b0626038c1608e7d1ce6185c27d864f0b963be410f889b008e1de41b3845b07b5)))) (q (q (ReplayFast.packedGroup 6 0x32c3c9800100ce0084025c3c315a5008606587930002019c309861715a6122c4bf400181fa000462d86170c2a0de420e83ff021a0e2c1db851f009629ec51986750d02008228fc0c112d10e2e30b861506f21074060813908220ffc086804d0ce619d436d86811a3a0e2c01086ea871728cc78e8a348003185c30a837907fe0434000873f07921e143bf8d8f0a3e0e2a3bfc6450c861dfc21647858bfa184c30b86190c0204b425a84bf12ce228c0da80c910591dfe06086450c8e184c30b86190272149c0c487850efe20bc2668f1902ba20aa39fc06715d5000630b861506f20ffc00080fd0182191432184cb000e00dc01e842d07061cfc4b4cd1d027120be4b480c9105d1cfe171810d00ce2bac1e4804d0cea19f434086f11526341c10b8db70e7e2af2683c5ff0bfa088c7b0857c8e7f148439f8a3c97fb12cc6d3497f92de196c4b8479380ce2882377c41d06f103f6033801b1441032e3c980fd0195147e00d804d0ce61b6c3778f1d0a3e2b62377cae10a3f147c377438b806e185430b8a7b1416006c02686730db63c741c5841514f91176293894e81fb015c06082e30272019c54080fd02ae05645378da70966102220ac415070110261ef83e11ef6100e20e8d5481fb04341d2806700ae288400d804d0cf21aa433986db018204e420180fd09662b741ef83e11ef63c7420e8ae510de3552201c0671502288406086171f02117441b84cd19ed032e02b8793074a04340338a210036013406586730cea1b6c3408a8114762b94010815f1e3a3c6c2018add08122baa375ca7b1e3a29f2204c3d115a5032e1f286470f260304322818900ae04e478c810d074a006c0268675195e1a043238793018219140c480670c2a057453780a90196208c6838527088e28ec0e3806108121bac38f8e63109a198c41248b38a563152453c6150c26186446180c9109d0e2e199838a90df191430a86470c2e0cf471d838109da3aaa411c613129d1e4e3098793129d1176309861908b91e4e0da851d0a1a208c33186170c3222cc4d7477f8c26185c30c8971114e0324418400180023e143bf445d916a184c30b89b1019221120d7c6190c26185c3c2861510de076c4e0879313d9019e0d7806708b91f5e01887528997185430b875288bb184c31e845d13221434330897e88bb18f43e8845d0c2a184c26587d70a1a27b23ebc7d11f0a030432286470c2618642ca88cd13e6032442c81b50a4e352c285850f012e023a3e8c6150c26185c5fe445d8c2a11743eb84d109aa1f542c987d08faf185430b87d709ba165c3f047d78c2a185c4b5859312dd117630a86130c2e1f5c22e8bfd938227242ca897088bb031c22e47d78c2a184c402880f0b2a1f5a22ec6130c321ecc26988a680cf06bc30a86130c32019c22e89ef1f1a2ff47be4f8d8c2a184c30b8f829f173e1432285270a1e30fa4f7c615072213544f788011f13163440149b7936e136c3f14bfd97fa230c2c388cc8ff7133426a87fa9f0f20fc063881693df0e442c9858913dd1ff626684d50ff93e0e4e089c90b0e27125fec6150c263df4063880f1767161c40249ef89aa201a22ecf850c2a17fc2fe86170c020e642bd8581096a08340cd844502060014009808f00aa0f841ef845d070127464ad866313fd270e33289ee8f1f198c4ab4067835e015c07e863d00cd0e4630a861707220e562c6859313790e4630a861701ff26fc2c489c281fb0e5421b83e080cf015c0d78f850182191430a86470c26185c30c80fd1382230c064884f0366062409c80ff0f1e023c1c8809700da019c1c083e281fb015c0d78f85018203f44e88bb3073204e43098f82976712cc4e8c0571f0a03042ff85fd0c26180425a83e101fe10dc3c78bb317f903f60d78f8513a203f27c2c5fd0c02010c02384b481fb03f422180570182184c25981391f0706cc5fec8530c26185c30c8bfd0b0e272406488cc97fb184c30b8619138a032446340fd80ae03042fe8601096a0f8407e80ff086e1e3c65d8613011e3dec28a814f02ba214e429858710b1274602b81af0bfe17f4309860117fa0e6474f84b501fe30fc4a7497b9052032444f478f8366191432381891ef6023a0d7c0c10c2a17fc2fe86130c2e186431e88b5136227643c780c701921fcc422897b00ae3e040d789e10b0e27740d9839707c232ec2bd497b8c2618544ec897b0b2a2782459c9d1116606d406488429f03397c09c82e31b4d1fae26a87ea9eff031c4074f7d8c26186440480c7118d3dee04b809107c13de63228f7788c23dd60dc85269047185c30c892b112603244114f738c6a0b72272c3e709c93dc62e185390b713dbe29c8f6d8ba616e269ec617063234f27b5c34909d20ff2702c5cd1c093da62e9857a9ecf171c0fe8e6c9ecb196c3fe4f6383e6171c2ab4e2989fa38a27b0c4451ba12f060cb8bc09ebf18b42e9857c9e53192432581849cf713fc794402d805a39ea7aecbf309ee3d6e01d849c9bdb11d46f64f598b8608bc18483050c1a02ec02f85ba9eaf17142ae4f5589fe128a72fc6470c8a060a534c9dd101212f44e24405803e0cdc2028e5f009d28a622285da874310d41d04a2789fa12920aec15d14d2057c513415d82ba056451446858d561a127a9c0b101cd06a608a81a89ea3137c0a74f4f83a608ca7a6c3d104090e3619c838c9e97) (q (ReplayFast.packedGroup 6 0x40c36d804301f202845b58281094e093457a83b31bae3c741c78b7116d2157c28182d0858b085c07c41038ce6010c07c809d16b202845b5824d15ea2db41e48f9c81f32d847d4800b1ed6040c14081e1021a093457a80f90ce60cd207cc281021a2d842538043049a2bd436d8f85042a2db45ad8ccd01f2157c1c7428180163dac085804305022dac0508b6105ae3ea2140c00b1ed6042c1408b61042e0b5416c4281849a111c0058f6b020a010c140812d014509e619d839a83c312cc5b341c5803e0efc0274043838a2d741378042838b01140218f6b011e09cc7cc404396c2010c5b74047838a007402781e10d5619ea021c27900863dac2b1856516e23b145b34043859e010c0228b5516ba15e40238773058a3dfa023c2cf049a2bd40238b67077201145ae82c3043a2d6c103c207003a1ab22bcc2cf0af2011c02286570afd15e602282d99f4a2d72168c27516bd0b3e13c8fa31ed6318a126cf9304de0b3a081c2d7020503e62bc8b6301f22d5416b824c81f319cc2bc8b630d1a021c512824d05860b6416880f9094e12a4761457985a630d41368b5e85b7002c7b584a709522d5416d810a889b14cc2ad424d986a0932222c5c304d510061dc8da8859f086c5ae40f7996603da13cc21716b909de29c8f5e81f7174c07d424d84ee2d7a07dc2391c8608d205bc5710af21842005c011144a3ebc2008b71088a08440058b55016e02e42b7400b80163dac126840116e200447d78445042217540478b6f0abe09e45b380a5059e03ec10d8af5077211340798115071e2d6436f82150cfa3e2c5ad444d9f2a03da07dcf9501f50b3e0058f6b049a10045b880111f5e111410885d5011e2dbc2af827916ce1a5434986df0cf20b3c1d88f95071d0b3e5b582cf01362d6457a811507720142222cfaf042e2d841388444866b3e040284279849a3ebc512827916d20cd42008b70866b004c0088db70aee16bc152833488033ebc1398f9684f33ebc13c8401088b0b4c5b140f5803a1d3c07a4401854a09347d78013144a09fc13b8b7116be15dc2d88335889a357a13cc3e5049a3ebc0098005001600447b58a25042236dc29c8d4d0af22dc43ae85bd0b82170c5b7827304662d8473b8f7d0e62084c10c861116d62d6c57a8c3907960074200838116c909367d7800b1ed611145b8827904e62d7c5b08e2f049a2d6c145821916de023c57a85d116d60cd42208b66888b11140088df904721c926fcc00b1f5e004c0028a251cee3ecc2ed856f8ade37e27d9c0130016001473b8faf017a195c7d8ce431c5e0c327d7cb5d1f5b09ec7bfcb6304fa3dfa7d5c27b04e23e5c5ae4451803a11427d4c26f16b932ce659805083a7074c11c4fa18a7216cc2be4f6b9ed62d740ce8fa49ed706747b54f97842e2d827b5cb63042e09c45b0466f89d219bc7b54d5f88860e8a371c6e30abe30d4392cfa116bd1b960cc810a8dc7354400e8f9a8ba302846698731087210cc5b38b7116d2158410c8af504263e5c5ad445184262d6a19ac01d0796013c33e86f10cf61c4c33986e30db611145b885df0ac236a4228859b199e0cd420686e50e4a174413c8d5e9f4f110c2ed4fa584f62d8a7d1c27d16e12e3e05b8b8e8d5b1ab40274fa184ee09e47bf8b629f3f1b6c1698c41186a2d9c2af8f81071d3e7609080509f3708545ad4daf868236ba7ccc44516e13e2e04c82cf15ea3e2c6794f97803a35427cac4a916d93e4e1108b6088a717b42294ec39d862d9a7c8c43d1ed53e3e5b28f4988223d227c5c3af16d93e160978af51f030edc5b64f7f8cae2dc27bec5df0bc22dac3988b609d0f0c64035818881e3127c6b580f08f1b1e345a083b318391e361d383ad1699136626c878d1d0e137426b87de9ef7135426d89b48f0b1e143ff4b998232047c0908b989e330c4478c497b92f624da7b4c4751a0d19de2808426880319dc2004f1b9522296c5458f1b14853d965798add0ad22a8a78dc4a90001105601b86150c2e105266fc03b01dd105619e8414880310042284adf8c2a185c0038cde953f2a7c2b1856515bd2a7e5528561153d132e01b84ca9e3331bc0ca83049aef11cc6bb84e09dbf026c76f4ec7877a30926a0cd410271378623884bb091d363e23980c5091d347627b8d849a0f0f9c76384e0989f17246274cb98c1218342bd440f80ba103a656c21b0b011a2e304868a98a313c42774c098c5a14e47b44bdd8b8a3142155c01500260aaa5c5c5c50aa91c6e23a83e70e361cb42d249ad89fa0dc4604842a92ff18b46f04171845e0c440b8896984d2025403d48c5862a07bc13148c186ae17ca3c1ca210f062baa45fc663113d22f630986170c3223347bf89c89147196c44e482f8cb61f1a416c3eb0b6d20ae2ff85fd07322f723c9c589100d1e0e1d98adc8eff231445f858d11811ade32d893e840f071410341ad8cbe24ea026c04d197206b2033c6b70d850006000877f00ce031c3c184cd0f26196c3f847938a1a3d923c1c6130f061e16330880e8f07184c3f9850d0ffd019e30986190f06019c45a850d1179019e26a80668eff1dfc30b861317151dfe30986170a1a26b44d8450b9f1606440db850a8e7f064465d46eb8a56147e656854a8a17142c04740678c32184c3d9865b0f61000600080670442086c1c5cabd01fb09bc55140cb926e008632d89348003) (ReplayFast.packedGroup 6 0x13a421e8d4493f3255c33189fc93cb27e44eb89e51bda267a686c3e71a193b763e3893512ba25244938827018a0f9c6bb492d8cb625522bacc390945158e2ba8562920711d4496405f8026017a242c65b1205120e308848509051a4e0da84fb0d25120e24180169d9323ec4b0831f12293b1632f865b124d35b63058d6c832306442934ec389323182744c52f0b9e341a73bc4eb19be156a59ac2c5087e35a2598cc3b13e6278425b89c88bbf177c59a85e7169d177e2ef85e1166139ae2e18541045a16e207bc11901ed1d46188822f0ea11eb625d87ac8297052c05fc485017d332e665863e9a03185c6804e5b8b621e6c06487b0910b22144448587110539467b086589c7b19246dd4e378c1e11ec23e8f0505a135f61ab8bd90d591d5e2e887568dc311d409e883a879f12e463e86e1079d32fe21f8e3a93e30c64414866310b1278e6cc84a51af626ee23e80e6921f38a4305842a8c5708b42a081d6834b0c642868dd71c6e18ac6be850d1bae14543158e3713e20c4471e890f0c9a06944f180c11375278e4f18ca7827a330435a86bd0d921a8c65f832f194d06964f1813d0912032473886b50d7a325435181a49c7b199471bcdd70a1a38dc31589509c6f375c315866112c12bde09e8e711dfa1ad24f8c50d062a2bdc4f84e158346385257bc3150a1a2bda70ac4cf1c991a36326864b0d1937e60cb8150914314344a741a5834a278c45084e29377360c4dd4ddd8cc626e26ebc50d0f5537561b4844c9b73209c44e80c30f8d2bfe08b8afe9b6f097413040ef802600240774d9383c607c400b4d9198f2337a6c5c4771b311ece7288c9c8f3b1e747c380c5018622c23cec7e70f3a03243d94d6d817e093a5e1c31f1e8d2e9e5d38b1b1785357e4f984cf1391355610d82dc9a9f0df425142b39bbe0aca0a6c14d09dd352605d81528cdb11d43364d2f819e037400b45bd8a7216f2682c3111eb121ae2e2886a801b1514006400f8a8a003a58ec3cb19e51a262e48b1c808301043444ced8aee3e9a126c315049933a627e8f08839f073c7a1439187223e32666c019009d10ce2198d928f1705d43c547df82d21f7a661c5bf1a5d32ce23b8f5c8807025c2014c9f89ee129259bc317166d2c6627d8d908227044c58c47798ef23b221a2c33b068a128a102cc69040a10b2132c2650b6d31060498d54982b00e464f4b4581ce03ac01d8d94967b04d476f478d89f2149a1c7c38f0f1a0edc1d783a9167d0e3e1c78b3d07860eec5a24b3d982a0f2459e438f871e305a612c4f90b8a116c1b484268f9b14ac2c484bb0f992ca65948c7a932714ac4c9858716521ab25f1c31f16dd2f6e2e48e368f9b1f3463d4b7187c634141f04b6f852a326a5b6c20d0bb52dae298842a963b0da458e473589a21cd25b4c5c91ae1259e30b8d9a8f9b377437c47cb86ae11c40628e14871f0e3c61245bd8ba635342de85c318951de63e584c50ef11f2e3e584c909aa259a3e5c7cb09761f325b3c4fd09392d9617182df01d5070604e81c096c712d40568ce896c308c40eb469f827a068418f8ca70d3e3d1a41dc3e7107616925afc5c11c6d11362df844c96bb0a5439c4b5b83b61c6465187498e9215324c9c4b7176d258e4b1896f06a6264a410c0c3018e20825acc5d10a86321c00380e696af14ac31185fa96ab0da47ab4b478b12362a0a6c19702992bd61a3839a944b001c00880e893eb004400a8e8917ba0dfa4e9c0df01a2093a4dbc03b1a45269e15f8db88f2303243c84689813236c2054c0a90d1125b66a78f1c902b08a4741447f816611fa0fec31503fa10823fdc0af029d1fa60198bda8fbf02bc0c5814e8f17024c03dc03300f511962dd8269087e38f2051c0a308ca162c2cb859113e9162e23289fd0a8a11942c54773802a08ca3a7c7330ab11d062e1822f062209a2398c8130c7d1c9606f81028dc70c544b982c08dbf15642ae860d0c960b02356c3570a951aae1b9808886df14c41b746958516088a349c319030515fe106857e8d1b10c4216833d07f91746009800901cd16c62d880c5018e20522d8c83d018622ba2bac0270aea135426d89a6808b01145f145af8ff626da2bac0270aea274a2bcc45b038515d601384cf1361158e2b187ff0fce12dc3f945638ac61fa43ef4563899a1e2a228c6151cb50e3e3c683bf168d0cd61f38edd1bd90bfe0648e5109290bf667682ae85b7186473542d986ce289a168c3171ad90b3e25d8bb6858b170c11785ba85030fbc698424d83f6039416041e18b9225b207cc5c703e639b2051c2fd0ece0bfc4c8404387d617046a6400b9f5a2d7410b800b05863eb45ae80f916aa093457a828116b204540218b61014609cc13681e116e22d7c5b38b6f186a1b8c2af857516d235242da8f8e80173eb45ae80f916aa093457a828116b20454021800b1ed60b3c5b0826d04e207845af8b6316ce2dbc0e883b900a20b143398cc316ad0b3e3928fab16c63eb45ae80f916aa093457a828116b20454021800b1ed607441628b5708a21d02162c3031baa36840aa84f51d0d0a06021809d16c209c45b1826d16be09cc5b8826f16ba093457a81e116ce0a043398f9f05b62db2140c043013a2d840f08b6704de2d747c58f9a83c309c45b1826d16be09cc5b8826f16ba0b4c620410385363cba07cc0f9058a2d7207cc28103c2))) (q (ReplayFast.packedGroup 6 0x62219dc5311c960cec72a4fe78f8616343e342d385a6088a7f2c63114510e76240839c93570d944d54fe386e22e2a7b0c36b1ec132160fb8c8493733f1c4dc849c9fc330e424e4f619b323f1c4dcc47b0ffb11f47e944db8ffa26e426d87e49e473f4c7918daf067e0a847b04fd383f2079c00b4fcf9cda35e40fc80168fdb30e43f64fc78ab215743058fc6990b156436f8b258a6a14dc4ba420f8a6218d474d837706ca083c64249ab8a620ddc64241fd92ea07f23f6cd2f0941146600283770a321fb2420c0ad015e2c9228cce590c2a155430586050a3120e65b883e1010e3f4a3fcc36b1c5518de4208838873b18dc1ce47ed8aba155c1bb87328e7f1cfc09c47eb9f9e1fac4d447e38fda26ac26487e28fdb135425d87ec8fc31fe426687e09fbf0d744bb4fd39e7609927a9c4f10c9d2d6621e814c89e72d647a9414d88f213cc0a680af09dd3d6e61c86109e23185c23c8610990b185c61c8c849e1f0db41f1802f0949391612f8610936b3c444da4c1581620b025d0c1930ccd25d60728e4486c313f44b5849f093a0d84697496b89fa11ec61c8d2f06e61292415c975097625aa2bfcf5b093d146660a84a28697067404741019f9a16242c98fdb06963f342cb8f9f1ae6182c10683990d1620ac080857f0a323c3c047805317420f7c0508fd286973f342c4859306963f6e32f89589fb314447ba434b86963f342c9865f05be22720a9c0af02a50d2e7e685931fba3f342cb86391dfa3f342c987ab1fb20b8c1568157041a18d47ed834b0cbe36e44a4847516f6041477688fe9fb7164c171820d0c6a197c3e389351ca63f6c47f4fdd8cbe24fa7eccfcd0b263f647ea4fdb96f604127ecc7ab1f9a165c31c80951df93f5e32f889c9fab197c4134fd3807a088a776ceed1981391606a8016820b0a8419282dd0a26064c082830d002239127bac513187e3dd27e8c4f10a4e142461f4fcf899212ec3f0434b89e2185c6cb8d89168a02bc058853906953f3632d8fcb8cbe255204ac0951f93144c61f4e9785420c4c71a8325028f064c16e40bf828e02fa34ac0550d2915fe1cb85d90afd35ce1068e96856711c406482b3091d11fe23f8d729f8f192424e4fc5815e03a27e1c6c111553f0671b849e9f7f11cc7778cc085b713e416d4e3f8baa023a21dc5d51c7e10ec6a647578eae3a927dec29504520be27ddc2a10336065c592cfb105b915d659282dc86fb0df42ba4d4f987a053c3fd8d4e9f7308a457d4fb785222d1a17cc3e708ea04f417c84e69f4f0c4c7d34fb381c638dc2504eed827a3bb2514ca290cb134062e08d009eeb3dd404747959872127a0fdc5d31f6507a618a84a30f2a11f423d81fb03d2005a7dac28b011d3ece0b9839b18113ebe0c681089f5b021c04681ba9f57144c0aa4dc79b8e061a66ac08f1ade335404a4fa988ae02527d3c0db09fe06d40c485270eaa3982338c52b0ce12ede18c8bb685a307bc1684fa58b0239541558af4963313fc58c8d6b01b606d47308527006e107412f8f868ef72894160409589f62cba03fc09500fd15d63bd857498c71dec63144838ef6120a6b6c77b1ad92c4e3bd8b12982b1dec60a4e378ef638da728c77b1ca1364e3bd8d929a5f1dec69742658ef6099239fc77b0e7d07f63bd81fc8e9f1dec3a746e38ef61b8a4fac77b13e911fe3bd847e849f1dec1274f0f8ef63c3a4e9c77b13a536be3bd8dae9e471dec7914c858ef63212399c77b0e65142e3bd850a9cf71dec73d4cbb8ef632ea359c77b0d6506ce3bd81b2966f1dec59b4ba58ef62e924bbc77b12ed25ce3bd897288af1dec22b44218ef610823e7c77b0f9d1dd63bd87749e0b1dec782425b8ef6096a5eec77b17b9385e3bd8e169b631dec6d84dd18ef637426e9c77b1ba535663bd8d589adf1dec6b74d278ef6349a66dc77b19b507b63bd81ec811f1dec0474c3f8ef630fa00bc77b002d30e63bd8c3885b7172416d4fa38ae635a2597c77b165d2da65b48b5f00193db637982950cd11cf629686fb052a189c39e4f47852a37fa48bc917059e246a443c52b0c46221a338c29516de189c3384f3585aa3cd22fac5f510c9161629c85849b1f0c747ce4d0d8b823db2366c13d1b1e1b347a34bb78b9201dc1344b7b841a09da179c52d07ce11cc1ab8d0d176e37fc37c82f316f53e7e6818efc992f004464b45bd981209dc62b85bc9f3b18b467849878c4614ac68549718cb625ba01ac0811c2600d4226477783b61dda158c9710562261a7cdc6110ae71dec2b94f138ba63c4a6e3cdc703113e661b08b6699c71e2c0ba80e719c603aa590c77b01be2c825c7cb8f02091e563ca82c09f2f038c168860f093d3e3e7c782c0979308a45e4424b80ba092a7cac4bd18f53e4e30a85bf0c9d3e3e30784a09b0f13cc6c34f8d89be0fd23cac60f09451dee681877b0f293e2e0718e609f0f060c3af817e9f0b0c6403b85c904d51df61b48cc28ef7197c3bd8d030ef93e061b58cc28efb196c3be4f7f818212922a5c52b0b0e152a7bec23106153aae01d8eaa9ed711e461e4f619e9e16ea7afc0f304060b327aec36917153d6605e8e8c9cc313fc2524b91818a3782589c6151cc22c4a4c1c98313f62e445004f4380ba002a797c5c51cd93b1e1d58ec69e13308461483a718593bf677e891f0cb6248277ec65f0cc626426a2c61109d3) (q (ReplayFast.packedGroup 6 0x1f1c261cee7127d0b1e0ff81650cbe18f468787c70a1a02e446c84911d5e07dc49f80f3058d1246306829d053e385c75942c7927e02e446c831705820304068874f069e12420ffc165054a1d5c3fa87570c76197c1528165017218e40fb894f11b2209c3e3895d126a03140ff89590a5e143449f8deb08e203cc37c86f30cd2130c39386c1052a15842b288ff0b4e1a4416341ff8cbe1f1c4138935018a2d5449386190a623d9c0ff8e9b0c5a2634040805d1c7a02c400547f586d632123abc65f11e6209c31d863d0cbe1d5c152816501721eac27b87c712aa25742868fc90a22141c296879b127e149c4a480f31ba211d447c8bcd0e0e04ec13988ff0cce195c5eb47d992aa16244ac479b820e3cdc23e84a08f27275c2c489da8ef71e4c401475781721eac32f87c7104e24d446c87650f310dbe1c983de83ff07fc1b74697817211de31c82ec854b196c7eb865b0eae1eac40982a502ca214427b8f0f1ec2278c474884d06ce0d74148877b0c7a149c752819f11ca1e6c6f986b50d7a325434b84770a2227945b885890092049c403477b82ca331c2868d348eaf1eac0b282a50172214427b8f0f1ec2278c1b3835d0eae1dec75288e5102623723cdc0c101861284401880b0fb21fd4237852d119d1d5e15281650f563d8442884f71e1e278c1b388131e5a141c46e422b8456075a247c75718710a9632d848f054a02e43d5883d10321e6c773850d1085123e68782a50f5626d431e850d1e661af437d8507091d0a960b288511af626d46878fd505220d3c15249b58172197c46c499f83f20dba4cbc4bb08e23bda3d6c7ad135e13543f849719dce11c4585880a91ef087c7e348e384ba3722428c8e30f5521364288589109923ce05c88d891d302e4477858911e5239623c8c511b1202bc5a248e39f92059246ec0b90cbe249c4aa889d12ba23644a4893f0a5a0a4423a88cf87ce34e2445c9bf0976275a30fc61f0c42239243cccf908f6366242ecf6b18dd1d5e115875690ab18e4423c65f05c120ce1b384308aff0f841f18393070113ce12e822288ef185c31784771b0615fc27947e188e2164629783e70b211ef64e789b48a33187428c45af8b5e16243de414b8552052a3decf7b0fc11e961b6835d12e51dee319839908ee2d8c6c147578416391a392c2951c01166614e877a8b230a547dc45198c3e188447142f980ba31e2152c63d019232320b2cc7b0b2216647ed816518f507b61bb8365002d072627f80e31a323e5c24f847d03d905960b280f90549059631e81650f561c9405c8639054a0be43ab81c91f660bb20e4c53109ee0b346b58e591cda14643038977039239523abc725054a25c43d584f70b32197c4c6895d124e209c2888507137201741fc89491c260f9c5ca41658e4a1eac2cc8597017218e47e5875702ca0bb41668d6b1cb211f47e747578a6207dc6428e6d06ee0d94325842112e625d439dc20b046e075a0b2c73b0e4a02e42cb85991f9625c429887ab1026197c0b2889c8e771c942cb85991f9614c43d584f713720ddc1b2873b1a5e082c316850d1ca91cee2508bf30c0e30e41058e5485f314c431984771966362c1b28b12859b036c63f8e6082cb217430b829102ca2154419879b0c5a14442868fa51086080c07982cd0d861c242838ded108d059630b81650f4a030c31685110a1a3e9443c820301e61cea0b2c88b0522185c02e82f90186059409d87570c5a14442868fa504061cec0798909027a272a17cc80b0f7a08a428687f105f2141c3fa488b8522185c3ec8df50c5a144428686b51f4a265c3608f5e90bb23dc42e888b11ba233c40c82930452143447282f90a0e23a24b8c5311fc51d5e27b847909de14143ab4725933e03e439289710e4a166468747258e4a31ea63cc0c5001526ae30a85c518891c964d5899f03ee1eac4cf89ab0b32185474d8e6d0c92192c2e28c790cbe26343168e4b1d623a8414d87251a753ac67558ead057634ea750c5071f55392e4938e13104e01741738e3d904e1f1c062800b007603a26bcc1f71e5d31fe32581b51c7a1d546a549ab935631ee31c8efc9357267c05c859918fe26ac2cc8fd6935713442cc899f0a6202e431c865f129e23641488d7903b22fec35e86fb135631ec2868fee9af313ec74d8e6d069e192c2e28c8d01823ab409d850d127e11c463d85070de63ac44a44c7f9fae1344298865f11b2209c14880c9191a26ae1a783511716249a4d4c0eb0015267e7cf82a58b2e16647e5420f898a13444d4410186a2267a05cc1010172083c151cf610f55083e2ec80b90202083c0f381f9187214c44d58c7e841f040405c8dd7041e176205ccdd70c62040430a82a30a6616fc5bd868719863d8c6bc81f71d420a9430882e30172392c76d4ea18b7e14cc30a8f2285470b7c1518dd705c6392c1518fe49c970c94725445186321142725c65b0cbe24d449f8fe7113a394c47f45d98c72197c32d8ea11df90e6e32f88fe86c70d8c5c542a385be040472b8631041a14c46eb86150f56144c1718b8f07360a8c32b8f728737040429886310f5618546eb82e3041a395c08285d91c9603e431c8af507360cec3bc82a500122df42aa8b8b0a0e19243258fab1d1a3b727f8c65b1fa93fbe48d8599127d3fb678a8ceb1fd7175c1fa4edd8cb6197c76e448f9cb6151c2474fe98366) (ReplayFast.packedGroup 6 0xabc449c1d91cd922463d5800f08da218c0b28021021618841ad863f0e8e1bd4283835b0c7224e432d848d1dfa0d44493410b8042188408586b701821d1c65186f51be6378444940218042218e46b875f86262c62236c00f05ce003c3d5846d0ebe12240da862102ca042c1ad863f0e8e1c6437a88631b3e3e7c60588f290c712244488e25122d1d7e06080d90c42059435b875f0e8d1ade31f84bb0d6d1d7e6518df3114511b600782e702ca003c3d588e50c42042c3af886308da13147cf446d8c422394085875f0c7e1d1c38c8ca308da39841a785f311e7187c44c475f836a367c447835b18921d7a447c1b509f60c640c480711b3e35ac7138e608ebf223c498410b89f606d43d08da7030605fc701852703361d7c002810a91cb036c01048d789f606d46b580db0312060c7308da706ee0dc409c8c3903d600b2448c931127624747518924911f248c71189188c8313dc16c8d970d8e0d9c22d847b0322149c3208c670851218e44988631c2224ea3eac7f50fa9003e417865f001d1ec627f87b0801f003c2648878891f0a4424748798c72196c450893e905f197c4174821926a17d449347bf86ca25ca3cbc79710421efa430c0e101a61cca40ec763174a07823e1c65f0cb623623d4cc87173516c672d85b10fc918de31c84c38f6e253a247c295111d003e6eb800e88db24c44308c031121003e261800f0a32123c23681650c7e197c3a286ff0a3224cc73c893d08e212b2261c48f08da235c46481650c420a4431f87470cbe18da247c65f091d11de2e385570c1a11da258c1f716a9123e32d88d90c72123c00782ec891f196c49f816511a618fc3a287470dea196c23684b1126a11c46f080c112b21f1c2978b9116ba23fc2618103091e07dc4aa44c3862e0c3c40e44b18cb624d423884c30f8631c43d444779d5e2cda236cb390cb6197c46c846d02ca11dc28c863f0e8a1bfc32d865f0c7221e477e89590f8e12c449f48798c7221e44a7446d8cb6197c46c816508ee11b2258c0f3070e12c2236c5190c7e1d1437f87470e32196c32f87ab08da0d3c2f9895488db3664237865b0cbe1f1c236893e91bb116c6cc8f911aad21e61b588f710f115762158b25135907f62e38e5903d615741bb81fc86470c8c7dd443d8a022da21a4c43d069121be1b18bdc908713ec6dd433f867e3b0a1b1c53506c520de23d8ce888cb11942dc47e3803a33d2337c00713e902a608f80a886930d2433740f19bb203c20b8c5c302e11f163f18a688f1310f44374637926631343e24477801e11da30fc65f0cb625545ad898c899b196c7eb44c18c6e13342608836891f14b424744dd8cba2532247c4711df23b4212dc4dd0c3d003e173800f062a096c2e4884286f71724037878886df30441388c0684b7003c0f7825b02060a6c24789d306f608ac590839313a60a6c30c862d0b020d041b74865869a181c2c0480b8416075a247c37b001e0c540f7848f04b6040c14d86190c72253c07c8511178230fc047828b00aa088c40580e900760f8a405c0b319ca202a1bdc48f001e03e41bd448f801e07bc12d810305360c5430c8e1d01ca093c247862d0c21214611c8268909b08e45db414d829a2d641fb48438c3220f631c8819988a253a405c0b707b91f0632d865f1026343c49385f512a90dbe105821b06de2c823b2c3410c6700ec1c044919ade060a1bdcf9f02ca196c40542c78c5a206212dc00f01f20b7c3d5850d0cb620f20f6c49904b5003e173862d001e07dc73685c50a623acc30c82c703da0a6c081835f8c220d0424c837a83db0b1c316800f03ee39b432585311d66059431c82371bae0cec105821703da1de46028bf5181e08f44c641ed9c3a07b2163c62d001e07dc2988eb30c32267c1b5835f09220a6c08182c70c2202c462184868923003c31685311d660d7c4cf81f71cda192c30c8491182a18ca1aec35d1b3118ee2388ebe8c3f13143e0400f85ce0b7c32d8dd70c761eb430f8765001e3f2a3b2c65b1bae18ec32f8d0f11b21f1c49f8765104d187e3d6861f02ca3f2c687865f11b2257449f88ff0a5a11c414a8dda8c771eac32d8dd70c3e18b40b2883d0cbe25544ae87c7127e132431f87470e321cac31d483d8c3e0594283865f12aa23644ae87c711fe24fc4a4852d052a132423a8dda9033093c7ad479583ca07d415f87949017204c3fa8d0f0cbe255471088648feb134426e87e48f7304445ea473b8c1e33a439d47b181c63f023abc29b0c32348c4db81f502051cee14e89750d5625ca348c5270ac519b6481892a8c770a6c18786191be214b40ec81031c3a039412786111872082c0eb8ef30af918ce00b8f050e750d761b6835d12ea30e4250447f8c9218440588f588457082c11542c7873218cc786847e854b2f8430841ff9276378449841658cb61eac286863d0cbe204c0b281ff058e0a940da84fb1c06149c223892712ba24fc2838949066a19b41a783851e010b1e17381ff8f560b1c0ff80b91f6611da163c7ab1a1e143416380b90f5a18ec34887b910061fc44b887b08d2326d431d865f0987130c44e463b83fe18643d684fb10260b1c32f88f30d2218ec4aa895d127e14b45b4847101e623fc5ae870109591a4632f87c68c77197c479881312aa249c49f82cf08e203cc70642c78f560b1c286865f126a197c05c889d11b2))))) (q (q (q (ReplayFast.packedGroup 6 0x163447647c78fb2164c2c689528af70b9c2bd87ab0a1a132632d865f0f8e132449f457b8f56141c16f857b001e2084496829b061e18643168539132e25344488610925b0b7c173865f0a1a146432d88790f861f1c4a487d908ea03cc3988e0b0e89208616f850d0a0e3f340078821108f174c75a83298a260ca2410c65f1042196c47f48218a32196c46c894912b21f6449f829508ea14ac6ed47998c5a174c4b5457b85be003c31c857b05ce1eac7e68799137e003c32d88130cbe20843ec85070b791e6600786390b82399c3cc850d108d1e6632d800f0b42343c32f88270f8e1e642c487d9115a18b44b547998e621d1c37a8b910f3115ee173894f0af6215628688548af7253c30c830f133e3f342bd8103132e26da2bdcfcd125a1864187894f133e26dc06fc0df01a215cc15f829b0c3218b42e9857b12d124b630c830f129e267c17389b50206265c4df865f135a24b24dac94f0a0e3f3430c894f05ce03a414d89b5137226fe32f865b0f8e135449a49b98c320c3c4cf89b78cbe26b24dac62d0a72143458a49ad8cb6204c3ec8820933f1704622453f8a7e18b42e9857b868e15ea0b0c1a102c1265e10a8276834f069c0d0884a93270d9c7c5498f993a12541ab899a930736fc4ba87fa92fb387407288911f35065618581950ff5068e3e481a3105125d611a819492e700ec01981c28a7b08846db422b8a7a08aa4b8c6490c96127c30782c092d714e46da8c4b0af906561828195061525a6590894d8a7225323d6c7ad0f45258e1c18cff0b6d257627b81e8918b170c4624445862a11124aac7550a4a352a20dc41b0b9525361058b60928b345412946cd922a216447d880f13921b344f54899900a27044f38911109e3b844ab47f18fe2203a1dec3bd11322c1a224c4491206307249ec4b9107d24ee3268f76926701541eb8931832206ec293492b81ca3f823dfc3770f7d24960fb8686924724441148882810b02146e3491f85c2247633187a2810b01f4042815492333b7c293410192c60402426c1ef10990d36307834c91bb186467747738a7e1dcc46e48658a7621921ddc91919160eec60f83af183124667848ec7183a0ec460b43bb87760ea4613491792d2098a481c903122e270207fc0ff1391245e1a883551341240e1a983551329070e22d85c10385068e0d181a112a123e62c3880e900730e41ae47f191f603cc4f047e58b46260a3e6c6630f9111ae32d846b0fe2201c3f287cd10051ffe3f987ff0fce201440487db1326203a3e5c8890f96203a47bc39319711f2e4d289c910b227f43e589e091e7023c61f839707c123964e489eb12fa27f246ec3ed1a61235e6af880e8fef0d5c4e447b990b227244f58915101e38544f94769939223ec4fe891513d627fc50086b78c4a0bca31dc80d0fe620143ed863b0fcd074e130826b0b86074a080c101137d0e76009839c8ab3220c2ca8888883f30ac35b8b52871f0de41c740a18a4e028421b8466878f2ef43dc8b50877b2e9c08d8115173d0a3620f8d110ab20ef41e683c1078e2cfa129c769051a2c44129479f8f3e04440058baf047e2eb23cfcb77178e08fc5e54559877a15641e183bb169d15665a183c9183d134e3cf887709a61e9a1bfc01306fd0efe2ac86df0a6e14d459043bd8fee235c1de83bf16a1235e5a683c51859226658d8b0e912b1f7c3fd8f4b0a4d1cd661087690e6a2d42448c60f08f625d4160488f88c6107a224cc31134a272422489f290c73cd45d0482b8ae616e21c7c38f1f3d1fde6108c1d07962d023b5c5771b9d1ce63fb89df138e12e44c740e9802600240744735877e345461642a58c32030415d82a48e43186414d84828e0f173c2b546e7803600640054253851a094a2efc5df16a51ade1d98c2e869b18341a6466d87ce3a42320c35517b238922fac83f1382241c47089b30a5a189c78f8706879f163c2258351079d123e2c3852b1af911b639987cf0ed50dc622d8d7a81e30d9c1b886c70c820b6462380f087b7036c447437186ce2372007c00f0f8509260ec824880f332ac03c845f0a4d083e2978efa83ff12ec2fa400f801e2ce2098c6150f6d042e49a891f124e1cd44a4400f9bae197c00740f188b6380c65581310a0e11b421440cf8b8a2c9c1b48c2508b615e479d8cb507b50086107882a801f07fc010862102ca003c32d889d126a209c35b8ca51e65003e3d584f7001e042c010862102ca18e406780f106e2196c43c898d1dfa141c44e8827124e2524262805d07ce18fc3a38ca30dce37cc783840c86e317141b88e29172625aa078c00f00421eac08580cf09ee185431c85c703e6243c32d88791dfa35c42838827124e252428984c511fe2e7409e83e701e22f9a067c4f706d636146cc80cf1f8e11ec7e9446d98e60f6a1adc9390cd9042e08581ff85ce003a085c10b004211b444c882512620d6c06486bd0df607fa236c10b0cb622742968935132e24fa1adc899104a3ccc498410b8f56196c27b862102ca042c25084a508de0d3c1ad89550a5a147a1adc2911139042e060835b12aa14b42f9834f02150d6e39086bf1be62272085c0c109ee12742378c831139008600782e702ca003c3d5846d0042218c310810b06b618fc3a388910b8a393c24785070dea328c31089390e7214a4297889501060d3c32d855b17a2227244ac895128a) (q (ReplayFast.packedGroup 6 0x60c756802d00120efc7c58cf9073e31741c7407f85d2253c28382e9129e074c16f81730576030403f831503de0b9c17480750c3207ac050859901d206fc3198c610a8618440fe821107f6088467c43fb844600bc7e28d6083fb11ac24140a189ee0b7c0b9807f03de0b9c0fe80a11f92149a050c2df05ce01fc0f7817303fa13dc05082df00fe0b9c0f7817303fa13dc1fd87e91c1d0fee27b8c351232088a0fecfad0f16144c6e8808f04c202646e441eb85be01fc0e9817305760c540f782e70c32171c0f58f6303fa314c302803b1a7608444b48fc50d2a0c1c193825d8a22023a0e9c2df02e601fc18a81ef05ce0ba403a8619129e1b2c060843b0d0e170c6cd848e82e701fc18a81ef05be0b9c174807502060b04306829d053e3d8c08381d30a0e09741be8d8902e5097603f831503de0b0416f81d30a0e0b9c14f81070c1a3d8c17480751b1205cc110825d0889074e174807f03de040c16f8315058218240e98969129d0df611c853c83a70ba403f81ef020601d416f82e7062a0b0414f81070c1a182430786190b861e9461a81d3129e18246cd857b06fa1f320e9c4f303a50df6110828b111e253458641bf81463e7c1bc877912063082020cfad0fbe0c1c6e980410445069e187829b020631dc0f28975043e07d4173886305d201d46c4814f034e0d743c241a782760b9c17482df00ea053c00983fb12a60d740de81a706fa1a7c0df805d10362114425870310911a7e4ce88df13321c0c4cd437d90be21ec43f870311010d7661c84f706ba0df20dfc00b15f204445b941a190d220a446d8929128224044a58fbd12bd054e6858b2a80ff0ba403a82e702a606fc060807f1d820684241c48312c101fe0a982e7037e0b7c15f82e900ea01fc3438ec1093701d417482df1e720aec15e82e7107a03a451283fb12a6260c17cc6630af506fe03a82e905be01fc0a982e705f23b040df81a18cc621640d087ca85f301d417482e71d8207dc36f834f02061a1c174807502a60b7c03f82e7037e198c50088fb13fe27844e487a3122a14bc31284711e8d06fe434882912520be449b415385d218640df82bd02a6245c17481bf01ca035415d82bd057e186437187330e9e126c24c836b0c22253c283869e8dc701d41748153037e0b7c79c807f05ce32141b2814d132238b43e6866312a5054e174894f0a0e0b7c0df82bd09ee0afc34380e5057601fc17382e900ea054c0ca823110061b8c34fc8951ac1054e0608153087625f4499869f0f7f161c331895a8d3f213c4ab88f113ce1a7c48841bf918a141c17482df037e231441c86190b96366c18780750f7e264650089a511f62784444885913d63ef448a47bf8c3223140df88390b96366c187807505d21efc331882912be256c49489411296240429685cf0dc1052e081814b1e0925c668f85871386256a499cbb3101120e66c484f7037e0b9c17489910146128464f860b12661e542898971187e20e24c8c07505d20b9c76082df00fe0b9c1748075132226944b087f1111221640d0805d17063ebc5bc499189ee0b7c03f8991135a1e5408149ad80ea0ba44d682c11a9225f203fcc0100fe32d40408223000e08424d6c4f70f29264603a82e9061e37e44bec66310d220a4494894b120204f402e8b7e8f7f0ba403a878e837f07dc36f87bf03ee0b04325864d037e155a4b5c8cb187e2cba267c9c1099e27b23f4c78b0fd2149a4b4c3291451258e283898292bb1de44d2899113921fc4772495390d220a446d895f125225044a5805d01e60f9c5ba49178b96245a31dc3790ef22ed45a0863b023604445f58faf179d1ade27d850d0a0e114448f86b6929b198c17046b78ed2253433188db1202257c4ad89291282252c35b89368ed326943b489e0929b27044d089e713f627dc6968e888a3721b428d48c585d2253a41ec507129d1b8e081829b0c3225f2366cb8712c118de27d894e8877216448a880f087625822bdcec90f461b32247c6630907255c170895b1252123c49b446b8cc6216448a880f087723ec34f89ea82e706f43ff8563161901ee444866310d101d62bd82df001e01ec2e98e6b0a7218b42e1831503de186421d817304ee085c13580750dc602c400b443b8af60b7c00785c300f62ccc3168f1303de09dc604843b0b7a0d0c034c069042e1112034c5d31cd614e4316861900d20aec019848280d31b8c034851719a501ee30c857b05be003c2e18315107a15ec16f8619001e170c18a86370af60b7c00781ef08d601ec365c17100661d0203dc7ab0a1a254c448857b05be186400785c3062a3d4c235894d03de2314145807b04d2089447186ca92a715ec16f800f0b860c5431c8619122f366c4a747a58b86245c2dd85b900123faa235c7a50af607bc18a82c1053e0b9c4a682df118a08841458dd7020e1824447846b11c7197c3e3488f9f5a36c4728446b877a11aa3d2c57b0f4a25743d547a58af607bc16f83150582003c2e187a51f3e18344b188c504423e3c44748c58af60b7c00785c3062a07bc13588e3118925362bd82df001e07bc343457b85be15ec0fb88278d0e003a365c7310e8e1b2c32d865f0f860e6c4a48827052a324a001c341000524b63288e7d0b6d23be1ef88ed84a63e7a448c65b0cbe24d425d893e8dd70d5c375439b8cb60e6a410c5d30c5a34a432c47d991de) (ReplayFast.packedGroup 6 0x14f40748765018214442bd8c61018a0f7c1f1856d016e196466d8222818b074c1fb82b11f3e1de460d85950892273432085f4817f186401182df00ea01fc18a85110c5a3874126824f058e00541058513011e1a5472a40898c5a170c29c8d45166501fe41085070341018e011862d05ce01d430c80f9124a39b46bc85311d36192c76086111c260d04160849b029a0cfa011c2e90045010622b8c5e80470b7c450807f0c32010462780230082018c03a80bf00fe00344fc40418046010430c830f08d501064a782e7008202fc011829b061e022428381be8113018c0208075017e008c08181d90112255c4ad896108e21d82044c30f0536040c63b813b0cc6216440789e1139203140b086a11c1101064a780bf00460a6c187804103ca258c03180bf008207d401181e51006028c7cf830f053631dc6d38c390c3201fc62282e700ea20dc044821f043a150c1cf84250836184417c8c75060a194c20f85df0cc6178c434879f0f9101060118507020601fc173829b061e065461a804101b20c9c22b878c81b30a6c187866717821fea05fc61900fe008c187899f129d018e011830f00fe26ac4a74023914202fc092831700fe0ffc03a8619055a042406c823b03de213417385c900ee3e140038c450442085c3668563166e25c45ff8bf516a22e5c0ef80230d0a018a06cc2df00ea042409280bf020e03640d180c1107a3c8476081411a5a11dc0b9866311b611144ad41a3824a1c1403f414192ae0a64367835c820f253c03a810905ce01fc0928ec1062e02fc4d581410582076428381071a5a120423b81730cc6236c4ad8389128105ce4ff8ec911f619c44f04141817e01fc09283171356186462282e70a0201d4084828f053a0a7c2838f45046e371c0838d2d090201cc20b8425002e0d341c2847702e61e8c0a041738cc6236c4ad895f0c4a14ac2c38706828322243f88bc91401042603f81250a020c5c46e40bf80fe049428083170c32038c71b81c9106e1cec35584211e0a02fc6778172817f01d403f812505be07240718e370d560c5c41b84210a021cec782814113263e7c2c582e7073e042415e80bf0345041e08389368903255c48889f7138223c414c89fb1a5a189414a8afc88ef2404331891488e31c7c37d86630f9210ec05041a38cc6068a235c07f0b922062224c95f10ae244c4f489c71dc22032092c8a1024a07dc17382df00ea112403f812508c713f43ca42bd93fe278476482f9070e3cd46094125929e143409282bd05ce0b7c03a8449929e141c2bd81d30cc61f2446d895b120224dc49c843b088b0284312852b1ed90af6450807f0c32111416c82bd129e267c0784445907a04947cf807505ce0b7c0d184450cc61b32222c2df05ce1e6c03a81251f3e068c0518da50cc60be20d1c7c91282131c0d142f98fe227fc4f0838717a5068e4ab87c911b6256c4a089011296189429580f3070e0a5466e412585f201fc2ae84b105ce01d428a850d09b2049441487c91202068c49b8e4d12950be64a7807f09620b9c2ae87790b8a0b7c03a8619188a0af42838da5088a2ee417c895b12820e1c490444585f210ee41487c9018a24da1fdc7b516e10f1e2878c3e877f0dac7e342b192060ac21c7c7f713490e2614a888686bb27ec4fe89f71d06248c4fd429991e227ec4888b2b11050a5e1bc8f9f097e118c224428d9b9a16ea0d0c1a10cc626420fecfed067a33aa0f5c4a1129d07767f585ba83a727644028899097a27020dfca25130505ce24087a8824b198c3dc407f85d201fc4a7408590ee265402e883e80ff1434462817300fe021407182bb057e0b9c1748075024a11dc0df84fb12d50496283807505d201fc04280e303a60b7c06082e7037e120c1d2891d0cc6269440788fb13fe1fc44f0888913fa2724312852b08e2263c1ab8dff0df21bcc37e829705321c7437f86990a9e12bc09281dd071236ca0e9c50700fe021415f83bf069e038c34382df1e72030417382e900ea38b448f81eb0cc61f244ad89291296257c0e980a083d726944ff87f1111227ac4e48a01092a0f9c29786f9178a1ba439385aa83a71be41f3878682e70ba44a7850700ea0ba40b982df0c3201fc18b87b70b860b9c04280c101c60afc23b8483123a198c3b4417385d2253c2838172820f23844d989b1138a270448381071e3e0a544c3417380ea0ba403f808501c60b7c06082e702e6123c4d288fb13fe278448a89fd13921e8c312852b08e21c920b9c07505d201fc04280e305be0afc34381730cc6269447d89ff13c2222448a89eb1392280431287e082e721a446d895b125224041ad894b12be18942c8410f84520f9c5c2410791c2271c43b8b2b120d02864a08deb126d021603f831705be0b9c1748075010a07bc23b82c1053e041c0b987b10ac61ffc36680a112e2145c5ea8bbd078e3cf40878bf0814301d416f82e905ce05cc03f8317010a07bc160829f0f62158c14784771a3e028408386cd12e22f545de810f0a362fc20b9c07f062e02140f7810305be0b9c17480750c321edc2e18fb30d6d02164628507010902863dd87db10121fcc3f386250a5611c4700408585d2253c03f80850536232c18b84fb0a223352042c07f062e13ec05081e503ee07d410f8e8d010a004c1ae838119f23e7c4a2828c814301fc18b84fb05820a7c7d58dc71d1a))) (q (ReplayFast.packedGroup 6 0x157c16181410c72041c1d28e9b1cda19241068d730b023d341e9822318b21a445fa8bff040e2d42083c1f7104e055431a8141029a083474d833b0a2a041a0f6c313190104c618c85c70261075630a85bf1ab905563d58155077e143444886870a1a209c00181410e621d1428381f50cb62ce432f881307360d6c44e8161841e25620aac161104e1a1c0f681d509f618c428885070c2a144c0fa837706ca25dc3e780110a6e0d7c0478155036e08de7c38b2e83ab13ec22881f5046e398424e80e10c1e075461c422b9f4e2c620f6c1410a1a141c0f641478542051c183421d886e149a0fbc2e3104d05863d5882702c2141c00181f50cb62ce432f8813073621e4493889d12b2252414984750a5e233a0fac3251fc90586413863103ea000c30a8639089a14cc1bb83650f9e18447888c3903fa08b40b041f59bae000c0a081ef9122196c7f8865f126a072444e41ed8f02041a0f2c60b10c23d520efc37706ca11b20ebc4ff000a03846e340478766011a058c0b11ced07561048e7483a70dac74d41c9819217c4591863e805300a431f41c781923bbc79941bf869e111c20741bd89ee3dfc6f941bb862208bc23241a783aa34aa0d1c171006e1d020d0c5070f5506560cb808e82e718e432f865b1dfa134449a4161929e16fc29986151b36141c18d8fed046230e44968610829f15d4721414d8cb61f543fa84d512dd052e268808282831a1c0b2412584663c52085c06b16590426116846481cb14e468680e4820f1cc43a386f50cbe196c08540e981d21842072c53901ca1842081c65b12b103a60eb8c3881cb13a4703407b931a01ea06fcf19029d0366494895f07ce252a06ac5d7011d03465a881c7172d031611283e519d502fe423800e816f01fc47d40a1987e149a044cbbf138101fe33188da80eb01d4473862311e901d6312862713b901a627b8d1880c7212c41f84b71089008e661816480070b7c17482e71142310c30c8063004618b414d806900fe274c30880d101c60c3c03a8003090e0d1c5f7808903de03e43ee80a1052e32b41ef40a181f2232c28887b71f6a023c6b7806b1e5209846d180950ef20ac41b740899ce61864031829b004618b45f7801511960c3c3db80a103ee14fc04440a180c60a6c18780230c321edc4658e9b01be02266df85cb02de115c214407f907a253c031829b061e01a403f8a250046186431680e918c2184429c898303de14c479b80750a220b6c5e087651f6a023c0448c3f0d2a01542b883dc81131de47cf82b112ba301c13780b717ee165410d873480ff18640118063061e0a6c03480e501aa0b1c00a81e504560654118897f0932125c74d894f0a22366c1fe8bc10b96115c03c842880d3008c316806305360c3c30c810310c607940f78997042a31dc03f8069028a3c146d7834717de219203fc063020607d40f280230e4214ec0a5406980c6040c03a821f10c601a403f81bd0ac62c343c2407f80ea01a4031810303ee1864011862d05360c3c0f7899718ee07944ba8c3d0c2214a410f81d90a2227e403f8c3f01120d3c1f140898a9e11c43d188e5140101fe0318103043e07dc011862d053618643ab8af511d901a6031830f020607bc14d8023132e31dc0f28975187a345c031810303ee07bc60081a680c70ba44a7850d05d2253c03180690a020c5c288850700fe022414f8fab092101fe03a806900c60c5c30c82df133e0b9c3d88f21004635e47608d2d01120b040ec821f13f2028403f87170de6372c7ca89de81430d3c1aa8f9f08b60f8a044c07505ce008c0348d7900c60b7c18b8619133e1ec479080c113f234b4760862d13a601fc37982a5123a028203fc4770d8201fc33188db1282257c31382950a5a19a203fcec911f62dbc4f04069929e018c18b851109f601a414f82bb1d421242034c07500fe07bc034806305be13ec22882e705a2141c4fc80890cc6245447d89e10f4628044e4838f052a189c774408991b624a44a089011296257c17089370c4e0bca03fc02305be018c18b86190f6e13ec41085cb03ee3a6c03f829f05763a84756407f80c6008c16f83170c321edc41085cb039207dc74d85310c5a3abc23f85070005018e031894e80d3008c31685c30ba63dc42de8d4d1f420fc41f9806880c7018c15b828f05be0b9c01180750c32141c03f8d79133e3b040628f210af6074c69686631052236c4a0895f0c4e02fc704407f80460b7c031850705ce0ae415d829d00ea022403f85bd06fa03642bd81d3020e04241f184610a2623ca084c07505be0b9c03182bb0112008c283807f0b7a0a7415b82b906fa03642bd81d3020e08e42898109024a100c7a68e0f042e1a2a092c5270afe192401b8850821306ec04e8c4104c1041e1588f9f0b2a18ea06cc063018b0adc15c82bb1f1d02de4d089fd13b227ec4f3844b0669022601182df0a0e01d407c89250341018e4a7850700ea0b7c0118063132e0b9c0fb81ef00fe3b0423180c480c7141c03a808900460b7c16d879905ce3b0403180b7018b3c842bd81d31a5a198c46d8941120210ec4af873d014102fe2968dfa816f0b7c0118df901120b6c3cc823709f20b9c7a280b7094a2d9c495860b101502de011861906e602dc06a81ec816f127c6b6880b18710226283807500460b7c173806300fe1864044862d062a0b0405f8a250472) (q (ReplayFast.packedGroup 6 0x274477e8d750b1e0d7425c89c8868b06940f98687121e1a2407c8f571ec614a417f800311220d120bbc4bb09a205da1a2c1a50e720c444e88efd1aea0d7431183870972272445889070b9e0a4c2b585071a410bfe0d2894706220d3c00182e518520b8c00789d11dfa27c41c3834c85cb0d3c11d816513a227c477e858f18ca272417f88cc827f3d8c302874b129d011e30a85c703e63d5c1ba8f630c0a243c344818101f2000c11d85450c9e26ac1bd8345083221bc1b180eb00b204fc17284d905e60e744a38217008d04fe001813e86c726ac175894e86bf12e4650435d8cc627821a9c46f09de34821a6c9b112160bfc45a404797522eec5dc8b05008e2eaa1a5c97b0cc60d264c288cc868f198c4bd43458c9e108c135418186320602062ce710d6a32543648d5b018a358a0f4c4730192320a071c4ff01c607a21a0c81b0192238219fc4ed1cf90a6e21b834a82e705cc46142819992014212bc27710b503d605380f483770dd42268b168347171c29987ef045e11340dd8281034505de48d866312f1011627b861706ce1b1c22d878d01e20b6467781c30c1e06444b98d5702ee0c6c049874304ae30e414d80450c5508e6302860d0471018e2608062867706240c280af1e7d0cd61198f6e864717144c4431798d20e844a38426862b036c3af81b51a950c3e22d8832839b325c0e64113961a2e641878113023a2c22187cb9915fe2c0217dc44115e90be6002837e83c7078c1cf4155921e0552179c1d30f390ba6008800504010b9e4cc84b912c9060630a818085c33f343c742df89ee1fb461c836509390b6e27b80a085a330941b483631986141c63342c78e4e205215ec53106c639fa14cc299121e1ff471441818a02060215dcba5085909de43b80c9102108162e9858483c717441a241e197be1d82070c0e106da3d520ebc663112d05f60ed888682e723342c388c6829b12e475c414b98d20814217410985420c946b3405380e2075a01fc07103e2014c1b680e1007d035e7ef8e7a81a31b1c4dd82d8817f1eac00785c100ce035c18c80d100ce035c05f87ab001e04240a5845b0299052e001876303c20fac6b78077063214046cf82bb0309035e06b81f7017d035e033800f0b82035c3d5836705b215e40be896681af035c3d58855017d035e3d5800f0b82019c06b81090c2e036c513875f12a9042605f87ab01ae116c0b940d78f56019c0da878c81a3185c14c80d10a4a1d8c0f08dc107de25dc0f185410211034614c83191b3e0af406989771b2608b45db40bf800618e41768067029601dc18c87ab001e14040da80d71b3e06140578573017e116c0de80d0817f0c642e0876303c220741f780be81a31d9c068414b8c72000c17681a10f56019c11582c71f3e165c001865b102618fc3a386f504ee2d6c0a542c78f56019c0da8e02858b0fb400b42c1998a3332068c0d1043e08847c240d180ee08ec086815701a1052e43e814b10e90af60708ed8857702bc6e24065943e019451c40d781ae3b6215cc0ad1d790a961a78c9e8407000c26641c98b82035441640bf83c60422033c003001e18e42a280670b26162432f84cd129e25640de820303b62632033c7c3099a0a44033800f0b82168431c80bf1fe2196c32f894f09f2072430b8d011ae226340ed8b4712b222b47b782fb1d6902fe3e184cd0522188403386391fe2196c32f894f0a0e25240e487af08ea02fc4ac852b16ae147c35f834f1be6030451341c98c72253c32f865b126a0a940e442b788b613e41b38d99193e149c7c88cab085109de45b814b115d019e001806682970d540a540679d8a197c033420382ca23643e38bfb04ee3e7435a8203063a3f0a033cff1114618e44a780df03b2196c00787c310260a445fd8b4700ce1aec4ac86b1037a3e74433831d17da09d416442ab89ee3f6206fc10701be3f32082c51304b9040e1ab849281bf3b140018639056e0aac06f894f020618c419183250c2e0a8428382b9020a128430887fb0d1d041627b83250c620a847b58fb11fb2041215cc1030c62141c27b8323064a38e42e680b9020e3e7c6a783531a8e08945c68b3881bf196c32f8103017218e406f898d129e228444e8b5b09ee1d1c39881f71fb2132215bc65f020618e41cd865b113a253c7f887af0a0e252423a8eed05c636e2155c107020602e431c894f0f820a96286889083ff137c62b41bd9e26211a081c7ab1d8a040c001800f0cbe1f0c32d889d0c423e742868507063a24fc4a48475037a18f413b8c0904060e1445586c5095506f632d865f001e143449f8f9d063a000c44e87c3052218840ff8d3f09ee06f44c68b5b0d861d1c64d863f105e3f640fb41bd801e037c05f41039d8a041c47181bd0cbe040a0dec0030c3a14ac32f87c31fe2196c44e8291054a34fc3d78507129211d42fd851f0d7e0d3c0de42a59e6637dc356429f81721f6214ec0570137026c23340e58c5a039214dc60b06910a6623d8f98820b1434082429789f6124214ac2a9108109863188e96849f00cc6714239842e0b720b8c1db1f6d037e117817103461b2c00280091b0e083c30680df1afd083e1628b3507e9081e6fb8e6283bf0aac5f741d38cb616c2083c15501f2209c0aa810703a618d42988615041a3a6c19d8b0303bd07de31c865f10f2131477e410783ee209c0aa86350a62) (ReplayFast.packedGroup 6 0x1be46e7839f0e3a308c5fc8e5d0ace03620a6c2e10c5218b44e880b71f3e028c03f8495090a18bc27c85c1062e053205bc6290c6202dc24a84850a0e0b7c17086290c5e348431689d100fe18c430d86050bfa000c168899f1dce3b04289893b0393072404742d1852233ec4fc852b0dd60d5c2c3841905a21f4c1a442e18c5218bc452414d89723ada06cc8f106fe276203fc631001e053424285070c5218bc690862d092a000c30d8497117e0b8400789d1091e141c2c3807f0522315428f86b5069e0d5c1aa8f9f093203644d14499801e3b5c1b88ec080ff003c03f44978c5218c4007862d13a2053424784850a0e18bc69084950c3617f424b820f0932172462289f10192320c47d44998c5218bc3168631090a141c0078d21029a083c4e8848f05a1125e314800308421214318800f0c52141c31689d1029a123c3178d210c36280447d89eb134a0a4446742d193fa23ec4f08ef5111105362428507000618a4318862d0c5e186c30289d11a42125c500842111f627ac297829118aa1ad40a689a507ce3d8c4448bfb1d3a3a4a0a6c629090a18bc4f080030842125431689d10c6223ec148860505a23e7c0a6834f17150366297829101b1125e3148003117e18a4318807f090a141c314862f1a4218b44e8861b0522125c438852f01b31cdc331872701b2386a24bc6290c5e226c314862d13a2125c2e78870892f1214316862f05a20a4428386291a42274430d8efd0b1e0e1c331856b0a5e257a24ac629092334fc790448f8a5614bc4fd44858c52253a0ebc65d03ad072604681c888db0614648818887e721b467043898192378a065cd0301950dae1548746857b083417181931ee50aa630f84cc83430dac31a82bd071208ec30a85310542184419282a903423a141f9823486d714c41b582bd0c2a18d4150861108f63b4a1f9c635064a33c21c4c0f913190af615e820308fe1d1c6518389020e076465e84848713080c23f87471946041c0ec8cbd07120dac37a865b120a24247518f9e8713080c298848f07110dae101853108fe1d1c651849106d611b40ec8cbd056a030468e83f286d71244778864b0a623e0407c846d05420dac6d58c770ff22f047b5449185c6080c298846d0cbe123c0ec847f0e8e328c1b583130f2e0ad21b5c635041a0daa247c47f0e8e328c243c1d9197a0e6a0a3cea7028d0d8e26b836288ff02e431c894f0e62143408943f38cba0fca058c61501610976283847f04b903967b7864301c90b7e16f84831a0627aa241c65f12910dde1bb846d020e14d46338c2489030c4431883250212051c71c851116d911fe043877485fb0bf461942df9a06196c331894a824b079c2df853319860a347ae8124849b093461c424183ce0b7a11fc23f0482090c553423f950608fc54244779d7a03aa15fc9a7057e3422238c44505fe16bc3df841e87671e7405c83b288db0c8c0834195886e0652235c7eb13b1119664a8d36886322a440b805d10b50b1616e82ec85530a840f6875b0619083e001842083bb35fc11782a906120c9c06a40538c1611f423c847b002a083c029801680e714042e08677086201cc1624015802a170c2a0822d03ba16e2224c5c31a79075e15781d68807100c32c43bf87a63c9a103c20718050e7e1cf801504210db66e98e508557196c21041f78372117c771411391221eac26482ab03ed03fe06080a3088a000c0b980c3018e03fc224839509fe360c232894f077e327c1b6823703263d040894465888a000c0b980c308920e544a78463836e041214fc29f0b26118c474429f88ca0a7c07989d488cb16242c6829f08c703cc3c9444980061a5a1cac853109d03fe07f83951f050efe05182d9077e03fc7c180bf0b1a26f2222c345100e20042c989d088770264498442d9b460612215c8c902ca37c2214cdad1e6905ae214816b1f5907ee14887768087010c0fd442983163562212c0191a650af659382bc80a70c64029410b8632042a211c39b08ed01d628c80748843133446640438baa010a03cc03300f1107e7bd84ce88370e94269441988e637ec6f4441783e60604083404783e6011c08341d783ae22ea201c32505421d646a18e3487fb076c2968229197a1aec35a87270d92169c13f8d1a87ef16a46f643f59bde381417a43f3921a198c47e43f199960e6a1f7c85f10b621dc0e3881087db288456e83ad15a50f8e05c8173077e0f8c4e843eb8f4e216c063887687c7031c1a243bf81723e0a1d9c79d00ce1dc21cec0671f990bb600182ec871310ac083437586ea04121c2c2bf09d50dfe148814c829f0a840a7437d86822232062c13d01890dee327860306090c2e323860306150cfe3ce89a88677390419d405f80be0cfa0d1c1f303450dde6ea810680470d3c011437588be32a2073c033015e05bc0734373908a0e1c418436f8c16154c2514201802a002410041738efe05ca1b5c325028d0d96149877686c73774497434d97c631b459542eb863222e206ac0d51f45049665f81248253015c2b1402f815a00bc09482ea868b0d147c48804868b162447c42ff89b6235a175c00301d90b9626f8e3a834b2954327413f9b3a37dc65e4047800603e40f986891ec61814023813f0e96060448780eb1eae0694343877905ca0bcc5de413f827e011c17581a503e6243c7ab86870d1203e417f834502ca)))) (q (q (ReplayFast.packedGroup 6 0x25604e80d902da08847cf81250222025422182790342285a088c14b022204920a5c125012a05b404e8f9f01b21dac10c82f0824b05b40924095842e088406a814b02da027406c86450c26190c4e8818f062e02520a5c5ff0bfa15f40a58cb6831f05b404e86150c26185c0d6414b8c8617fc06c809d18d216dc0b686450c2a184c30b82190426288c5108a0d02ca063c0a581ad86f20ac450b418f82ca05b406c809d18d2286c30a8613099638c450b8a110a92168c4fd416d813a036432285ff0bfa190c0d6818f062e05b410b857c82db02747cf81bb078a06b406c86430c8a063c0a5816d04a20c5c2bb8aa304ea2aba0ddc1ad013a03643218645031e052c265816d04a20c5c0dd8aab0aee09d454e416d835a027406c864318d219140c7814b0996109c02d816c837706b404e864501b2190c0c7814b099631a456686150bfe184c2db8ad5037638c456987e5155506ee0d6809d0c8a0364321818f062e17fc2fe857c831f185430b809d06f2063a0d6c09d1f3e06b456e83b715dd06b604e8f9f079a0ee456d41a18782287a0b6c09d01b205b47a6818f9f3e05e60bc804b879a012a0bccad1078a2bba0bbc01f003a2a220b6c221013a3e7c0a0875507da05dc0b68a1882ef0eac1dc8a16828328ec51983b91405044604e86150bfe17f4309811082373e7c32286150c2e190c5758a21074e2b4c1bc82f90cde00c415d41118b02028a044c7bd0111027630a86130c2e1864046809d044205e40a0811101d60ecc5208a050242294a088c08d013a08840bc80d90222282c0bb8193023505de1108111013a282c046817901b2397c0bb811b940e045c50f4111811a02740bc80d9023604440bb8a59023229fa088c6450c8e29040c181110326296208dc08d013a05e406c86450c8e045408d818f0306064c51f418f811a02740bc8121022a036453281778c8a191c30b861903260ae20a0c0d90c8a191c30b86430c322a0451081410236299c0d2819302ed05e630b861302e105de056847682e30084760409d811a184c10b82ed02e202742fe860303820fcc0c782dc82e317f4288836c811b036402b817110460234043845911e60fea0b8c8230c8a3dd20b0c1db114d051630a861312220c7c4ab4141822a04961108a2081b3143441140d58c2e008204aca0f143215a4511408b864a144c318840280e30a9c7be406f845e0c4c2e1807104d21d4414581f100dd01c6189806b00e201be0ee814502860352010c6390042253a014c4d106c5008601082e301b100860378029001e143404585d700de00a409284fb001e0bac0de84510c7202547cf8da515ba0bb4010837915a60eec1d6829d1441008605f802115dd022e27d82eb0bfe35a4045412589f6003c0de84510c72028c17684fb1fb1036601480d90a1a120206cc06f0052022e289825c8053196c0148507090500a6286808b001e141c011800302c2196c40984cd1a7e03640a086150b7e00a40ec81cd024a1dbc19a81ac8053204c2838377089a1dbc1a78028828334fc04581711f99036600184cd0116003c41080d90116003c4108003099a204c283814103b204943b781ac82c3022c69f81610cb605c600184cd1fba02fc32f898d0f86249c6018ddf059d0586037808b001e07547e6408b80de11fc3a38709011614341898e350276196c0b084e3191211cc4d741618a0e09da045c003099a196c03f808b016f11fc3a38ca3090e041a045c50d0c72108c03f81a10a0e204c23f874719461d140378023198232f406081d90376022c32f8b3906b60582045c615020a14cc3b981b700da1f3c722817e80ff000c23f874701720aa2037c06f0172000c28681ee80df0e7400780030a0e18e40378efd0cb6197c26687c31fe234fc4a480c909a2378a037c77d0406037c0ec806f08fe1d1c65182b51fe2032469f406f8a1a34fc28381f2808314442e485130a0e041422b806f1aa60102011c02300fe18a4001808a80ff000c31482ab004701fc24a84850a0e18b4317861b0c0a17f405b8023133e05c40fe8b5f02ee05e40d681d9028211341a7863f0e8e1bd404182778cb6120a0d6c5d907e105e63028f5c82ef05dc7018369064605e40e141718bfa121401180b7092a141c318862f02e2313c03381ad0976197c4a188d5071220920d6c0670359008e01180b700fe121431885fd04ee1f4c1ce4277804605c605b86310c5a03667e6865b0cbe26343e1817112b1008e05b807f092a121428386310c5e186c2fe85bf020e07640fe8d5d04ee196c1cd80d90a8e12340118cca84ef02dc317889083fb02dc24284950a0e18c431781f39fe2196c32f88910f8603246f1894881b31bf435f8bfb0f8502de03f80b70d0e18a4242850701b201fc05b85bf0c5e348424a80030c6217f40ec81f305a2330c092834f03fa357411282e106920d0413b897b05220bf2170cb1f09250b4624280b701b218a40f981d90a0e01fc2df862f1a4218b44e88495000618c430285fd198636341a7828d1aba364401a82d10192002c1f7879100ba0b9a168c84510b220d41b983cf1061036605b86051eba03620a6c34f19850366328862f0c52229405b807f0eba0f9424286290c5a274424a850701b20d7c77e40d98e021c2469b8dc2816f0b84314862d13a21254318862f016e3e7c0518387029a0ac41bc8c7d1832) (q (ReplayFast.packedGroup 6 0x2a341c0801d009e0ccc33986790db61aa42008ae7087211a428e8d6f19ee29f2026c6150c2e3394090801301fa0f441d280950c8e184c321861904d6049466f80df02563d240268a85145e2924042843102c2095a026c6e70026037c32180950c8e09ac02585fd0c26185c30c804d067e029417185b51869013601d801301be012c07e83a50c26185c30c8085086204b478d8a430e52000408f82570692032453884b7050e0132096c6150bfa184c30b861904da090c12b88850b6a291a095c643012a191c13586130c2e18645468ab7146a29441218256824b02540ab8111151a2adc51a8cf3198a339a088c6450c2a191c30b833d022218cc09541218026191430a86470c2e048450d833d082a10440888633024a04ae75586b30311048604a8a13086e048404b808f04e2067450a412182422b7c07e83d11432004c50680951426012c1d286470c26185c321826b1406090c092815719ce1a0c36e838d1e3a157c253821105c621ca092ca0d012a284c50182430c86191c13586150c2e3394309861919be037c12b8a04824303f41e88a19067210dc0098a0d012a284c1d2803b07fe107450185210d0619fc36e86d71b520e341f48a230abe3c0a07ec03b0026025430a85ff0c26190c7cf80a304460494086812b07fe052c0968411083a04842db8577028203f4178412d942e0f34568412b8076004c04a86130c2a088c0518f9f0bfe185c321837904a610d42bb8467012e04842db83431e5631a2090c643012a191c13586150c2605947178120824b00ec30a86130146004c04a8223041a33f2090c09f0ab103f604a83b9034e2ad41218a8a81f728342a48a16813f025411f8a2f145608f451640278076004c04a86150bfe180c32386130c2e190c2ed82e3004230d44e88263060a16ec4428027086608fc518404b80260254111403b944200ec01e8013074a025455e8a93003a013c33a868104de2a8c0578a93012a2af4323864303a20a6c04f8097150209ac51d8da119ce056c537403b802628845498aef0076012a07bc3a5009d02761388a1480973e7c04a86150c8e184c30b864307860edc5658ab506f210741ff826b1466090c0d3810d083500a67cf8617005206ba01dc4350c8a191c3218f9f009609e404e84a7007600040d240af84da2aba054c2c10a4102961368a2c80eb04cc127406584e22b1a015c177142e00ac506406383b6227a01ecac9012a09c455e4013812a17fc2fe8013007a027410a85810716185430980a31f92253a013c2e300e9007e54f8f648027185c010802705c6004c18e801f0182049430186470c26185c1ef80630196238418f8907178202941834063824a03f41ef8435004e0854009801f0182019403140a58bfa196465d8bfd027101d630a86131d92161c0a288f080cb19143238fe90366025c0ca818280c7018c171831d03b2191430a85ff0bfa191c30986170c8618644bd839506fa229c40b831f0afa2fec40f85cd0d760dec39389971eea3b3c4c540638c26185c30c81570695004e10a801f004e03f4092807507be0294031839105c601942598cf900261b92032c0af1581018e096810d0c8a17fc2fe86471d2a15f41718da71d96018c5608ac714ee29ac0ac80a880c7369c1d286450c2a184c30b861903321b9469282e90142025c11d806502ba018a052c12d0c8a191c30986171416285450f82d5033200042538da71d962824050815900c501d600f802701fa01d456080a5072202be2458ac6814b03042ff85fd0e7e15f203ac01f004e049406083df027210d404f8db0803f009c0928215003e027c09983df148a10d413d8db11495007e0578215004e04941d2809500ea0f7c00f84b3094e0294558826f1535029610a81390c2e03ec1c280a5024209ec55080f714b9048604a816c81f704340ab812104f6283a00fc2150c3204341d280950c2e33e400980fb025603bc0ab801f024205b61388a1282430254090827b1531048602886790d52335c13d8a72803f285453b8ac114c2007c0d48665167503ee3d0819b1a8101d607e80af004e049432b819d01b2184c30a82e300ea18640b981d90c8a17fc32386170c860f7c67c8f3b002608042db8d41070a05944e8848f01f6095421640fb8c26025432286470c2e190c133816f06a60c2c15a86b51df6108a057c0950bfe17f410a857d015e2a6413d8657156102be10a85ff0bfa15f40578657141e09ec50a40af804e04941d2816d0726085409080390bfe17f42be810d0c06014433c86a9031e09b40d081cb002e02bc32b80fa80cb29fc0328a3902b629b20d0c0950c8e190c1338a97012e09ec6938aa8831f04cc08683a50c2a185c30c82e9070a055c1378a73035619941404121812a29241378a44823315944e8410b949e15945224027804e025455d821504de2a82013c0fd024a184c30b83df086a05e408c810b140a00047e480268217191430a85fd0c06184c30b8619042a269c15f80eb015a02bc503810b022e282c6d882c4823305e404a86170232048410a89a7015a297c1378a5c824305e4090811f0232184c30b8a3f148212cc291856282f3184c30c86971d8103f604a8abd042a03f20b6c5ff0bfa3aa2092cf9f024a05e45104125824a3e7c0a5c3c5034104967cf8a1700962b42088c6150c2e0cf42088380813b185430b83d10ea5) (ReplayFast.packedGroup 6 0x6601586750d02025400c8a49023e2aea00cc10d012a185430b861916fa03ac0ab8037145e0064012806115660ffc3194037821a185c30c80eb012a3aec0ba80ad14ea045452f402b812a185430b8619038a2acc0158cf3199a013c0288a85145e006c0868a49057e2df407580770c6500ae04a801d87922aea009c0130012025430a86130c32007455c8aeb02e60354015803703b627f41438956806f02540048013003a2bac10a8ab90c8e190c01b8263186a0b4c1388ac4803b025400e80130c8a180c32386430c32085401d823b007a30d462582c305a60b8c16b830700962af45498a67048628ec073816b034a0ef407a404b812a185430986170c3203541f184450096297c524811501d605a453a404b8c2a184c30b86190bda27f44b08ba3150e290c19580eb02d229c201ec23b012a191430a8613013e00f405180d500962a142f6804d12c23f645c3404d8c2a184c30b8619088a03fc5218cab006603b453880ad022a296a025c0d50c26185430c817303b627f43318026807b025455e8a93047a2aba01dc215012a007400986150c8e184c30b86430c3200ec61a82d305c60b5c01e80d5006e0f8c222826b009a17b4025896114862a1c1958b6502ea29c2026c0950c2e292452f8b6502ea045453a404b963a19f4378867b0cd60f2c2f682890cca114a01dc0950026191c321821504c600dc0578abc806f185430980d51109009e30a86130c32018c4ab401d842a004c51080d50c26185404a8a13001228742f689fd0c32191c3218a0d1746098c61a82d30139004e0098a21012a002400e80370026157c323864315d609cc579857715ba1e0c02582150075007601b8013003a15dc1398af2803b0024026820b006e004c2af86150c322b7465b878300963cc4549801d009e19cc36d838d15ca009c057404d80262882025c78307ba3e7a01dc26b1526105400e804f15ca1c8c66740378026025455e4013842a00dc04a80131426002455c83cb0abe2a1458e867b041a1c4c01d4037812a004c00485e91571009e2d98e2e8027157c0048013004e17842f68aed0aee002456c83b91f3e0f7404a86150c8e190c10a802b003a33cc6a8867515c21a0421f833d082a28dc135852119ce0ffc0ab8e33009a39a2013c55f00260024013820d074a184c01b803b8b3e166c30c80670f56210c34b40378daa19f4028810d05d900ae10a8a8e804f3e7c1dc83cb15b215dc1398aec8027002450e80131f3e0ec450c857704e6288a009c009143a17b450f80090c8a184c30b83e11d3e0e5c3d68b3103223de40474009812a18543098617002600ec07e803707be00245098a1f01f6088c0138f250732288c2f0888b13f9009e0098095007603f401b83df0012287c50980fb044610d430a86130c2e03544fe85e11446195c7e4802708e1002601d80fd006e0f7c009802b012a012c55d8a851566152407b867b0e26088c04280d9012a0e442458a49150a152421a83a50c2a191c30986170c86186479d83a301122adc00480ef08b611842028157145e0194131807c810b0f7c1d286150bfe184c30b86430abe3c941c983990b3a022461f816508b616dc2848e7c8097004c04a8223009603f41d28013006e00ac01d804f0cf61c4c1ef86150bfe184c30b8643010a157c7928399012e178454a8ad50a92167404481650fd6116c2db80df18ae06d47e840978732157c1d285ff0c2e190c2cf859b187608340b280bf187e16dc2848c56810b09cc01d80d50c26185402580fd006e0f7c0098617010a025c61a82e308e20f1c3d640978c2618544fe80950bfe191c30b86430c32098c4448ba3013e2a2454a838f19da104c2dd40858bd600ea032c3910c26185430b8c3501720b8c1ca847102f2142c25e89d8809703f41d28013006e00ac01d804f0cf61c4c5488ad10a920194571804b010a025c2f08af10a0609b455640978c2a184c4fe826d017230d45564085874a157c792859b0bc22bc2032c013152200ec01b8ad10a9203f41d2802b009e19d436c83df086a101419b8a3906b2025c1ff8fc908d100de07e83a50076004c04a83d1006e2a4450f8abb15b6007402786730db60214571833908022bc432b8064810b025455d8a910c2a191c30b8643067a10542088f49022218cc1358a39009b037c096403781fa0f440908037009a2b7c0428647002602a401d80fd07a2102404b86150c2e01346728adf006e04840258125003a02940958437032a0a5c234412b82ae025c30b86191b8a05d40868a7b0fc60a6c5614125812e09c414d8a868153013456f80370242004c01d80fd07a2012c04280a9151628ac00c80a48153190c04a864704d6185430b8ce515be0e943098619003a013c33a8681014a28cc1218ce702ae337c06f8257149d02961d286150c2635444b6855f0722084425e82e306890216009803b009603f41d28095156a2a1400e896d1aa212a42af8a5f05ae0842026c0370242004c01d80fd07a20e9404a86150c26185c1ff845b08aa10740268ab5150a00744b68d51094e2cc42c38088809b01341398271152a195c543404d803a013c33986750dae1a042908a331aa20ce42af856107d23c0c51e4037824203f41d28013012a00dc1ff8411083a2a3455b80a9146900de0908013007603f41e883a50c2a185c02680970812105401b815715ae))) (q (q (ReplayFast.packedGroup 6 0x400583d5196e015c00f40018026002402b8027004a002c32285ff0c26185c30c800101d60f640148e99072e1a446b785628053004c004800b012a015c01380250c2a184c0148abf15aa2bb457985ed13de087c4fe8549152900a630b80130012025402b80250c2a184c01582ff08e200a2015c50d004e004c30b800900020f6402b861916fa34d2000c0090026015c3098617004a000425385630c8a064402a802707b211040474029957a179c575400180120094005800114ae086c13e8a44804f0024009800b07a632dc01286450bfa191c30986170c86180402b80270037129c25a8001005e295c52781a513de006a013c0090026015c00583d3196e007e01286130c2e1f1410d801e8027009400580090c2a17f430986170c02004c013803107ae1d4c0978cb7096a086c089801f13a1009e00580090c2a17fc2fe8613005200240098b3d1f3e009400586450bfe17f4323864315a606941d4800115ba129c01383a08027002c00485ff0bfa00ac01380128057002c7cf80250c2a184c65b80a315ba0ebc5754025804a002c00486150bfe17f4309861700562bbc02b802f14a6086c2be80fe8057002c00486150bfe17f4309802a804b002c00486150bfe17f4309802500572bbc014c0a3004f086c2be402594ca025455d800b15e2002430a85fd0c26180457785e1004a2b6c25a8cb70ac2274402b829f0ef500960048aef0c2e0f4c1ea821f0042009a00dc56113a1004e0128f9f0016025432186450c2a184c30b80a307062bcc55e8aeb15a6109c2f381008017002410f800b0056000425380290026035400486130c2e186400d8ec10f3a158c08e8055150206c4631402b95de00a600580290026002430a85ff0bfa184c015858100ae03fa015c21b001100a6005801301aa00241ea83d3004e00ac04a86130c2e122c01489c9150a17b4547402b8002129c04a801301aa002430986170c322acc56785ed02520d2442188bc805318543098617091615244e04027812a18543098abb00522a42005c01301aa002404a86150c26002c10d8abb15222bbc01383d507a600a65748ad10bda15244fe402795422bbc2ff85fd0c262b6c2c081188017006c01b8643012a191c013826b0036004c06a80090c8a18542ff86130c2e0694005887304363a5444240278c26035400d8ec10c2a185c0138029005600dc52185491382107c25e850d08d500de0048617005e00f2015c0090026191432386170c8618640d28075005e2a0408b8a66804f002400986450bfa191c30986170c8618641eb8027034a01d479f802f077e1a42014c0090026185c30c8a4d00ea00bc53c811714c5009e004821b0026035432286150bfe17f430986170c320f5c1e9858108e2274429380750215006e04680138012191432386431f3e00ec09a801314a606941da83c1149e00945264013801200a432180950c8e009c135809101aa004c015801b0a26318a015c7d115dd004e01d80090052190c04a8647004e0b8c131813500923e7c06a86130c2e18640098a7f157609c45638da31cbe0cc44bd4029843e0022013c009007604d40248f9f01aa18543098617006e009c441887706aa00a4009855915dd00a63228a4314a62934014802b0a4d009e0248009007604d43228647006e32d40c182e301aa02540258a4314922904013823d0656291c6d18a4a80970124004803b026a19143238037196a060c1718f9f01aa184c30b804d004e012c0098f208097025455d804b047a368c556404d9f3e2a44549800109721f4201bc009007604d409780491f3e035432286470c26185c0c4804d013e002c01b8a7114562a440af893d000100de3238009007604d402486450312035401b812f009a3e7c30986170c32076c17188b1102e227c0ae8da30026012a005c09514862924121800a809b3e7c00486150bfa184c30b86190c02220c43b825706aa294c52684b900621d4c25a887a807701247cf80d50012025432286150c8e184c30b86430c32087c720833b04d61e7401d833f148629241218559034901267cf80d50012012404a86450c2a17fc32386130c2e190c30c8099026e087c63580591c82001c018826b009a0fac3ce809f196208d42d9818b04ca10bc71f8cbb1206028c08d8aca809b190c04a864704d6191430a8613034a290c5248a4d001615241218882809702545638abb065629fa01ec0090bfa180c32b8d5519f900ee00486170c3204d4075402b8c2a185c37740258012185430b87d68037184c30b84bf094e0002009c4b900010026004801304de006a00ec7c311f5006e1388a9b0cae09cc552401980422722004c009012a2ae4509801d0012025455c8a13005619e435486130c2e006400d802502ae05c404a81331576344c53a40258036002430b861901d61914309813308b9006e00480951572284c00c801b004a292430b80210075009604a8a2f005619d43408157080e10946de8ab307fe1e2455b401b812a29240048ab91426006c06a80250077185c30c86130692185c30c8613068d00de30a86130c2e229c4e040258012210c411401b812a292400c86130c2e186476081d30c263b0404a8a49003600ac33a8caf02ae009452f80a7019a00dc04a8aba806f12ec0004025812a29240128193094e000455d4025812a397c049818d08522ac413f8c63157d) (ReplayFast.packedGroup 6 0x4be2888d6f05b60f6c176411180ee253a052c133044a04b4007806f0a5a000c08585cd0b4e1cb4088813b022604bc45080a51076198c23a80be814b029c76a80a4822304b4007806f0a5a04cc11285cd0b4e1cb435c800302160c4c183828f026e044401b82591692061a09bc52d025e228407886631ed202fa097c053013e1c6c0974133825a003c037852d06260c24182813b022618240998e19026b19642e684e501e104ce18983050c120c240a18e6f1f6901be0378020825f2d2c03c412d8626171c000412b8b920252092c13b024904a60118658816f01dc23a82911be6189c35a86c1116619a464d80e30a5a02da092ce8b022502de6c7802080cf081c2a88067165202da032c511166601947c64121874a113a08fc3cb1f3d04762638f9e82370e1c7cf41198b2a3e7a08bc4df07f1045626f81508227052416f411189ea0b7a084c4f105bd00fe286803e804f0424013410d8c5a0812085c421020f198c04b41018dd233ac1f2840a81ff18940f440fd83b632f435d86b50e4e1b2414983f4805f0a4c148802e81f71774073401f88b6210c00f80ed1ca6108a07bc5f91bd2153c37e85f717d1012e2e4804a81eb253c28382df08e6000c21080e701323efc0e38423064a0072078c09d0cc6027a007c00f13f103be007835c81db003c76040e9801e0d02073c00f0691038e00789d081c3003c6ba40df801e2e8a06dc00f13090366007838e81af003c76440d5801e27c2069c00f12f503460078f1e819b003c63240bf801e278205cc00f121502de00788b4815f003c48040ad801e2542054c00f12c1029e00788de814b003c4cc409f801e24a204ec00f134902660078858812f003c44f4067801e22c2029c00f11b5013e0078888808f003c4344045801e27ca01cc00f122900be00788d08057003c4144029801e21ea006c00f001a393c4fc4027864a38e42898507054218c4721814f187a01145144021801e23aa00ace4902fd003e0178029002a00bc00782a1004e008406f81e703f20c943188c391db600c429985350e663a0414a864d06dd003e010802b1f02003a00ac02700420054015800f1f020e7200ac02f002a009c01c8003063626ac3d54015802a3f3400180668073011c0174027805e008414c8021007200ac001802f004e079c0fc8c39009e014c02b8067816e133202bc2a10061014e01080390c6200aa027c021004e105c00181cf03c900fe1898096807300547e682a3004100be00a8fcc804f041c5b58154802b013c31c802f0042009c3078067017211fc3a38719194600fc06f81d90aa215341a785f700a600541268c3900720abc64f8b8080a7019c05c847f0e8e1c64017803f01be07642a685f71946000c157842a807f019c23f87470e3202e40108027005e013c029803f1be215441a780e3013a10aa01fc1d9013e019c23f87470e561c64010802708f20b7c307860b0c0e0264027852d1c4637947cf8225007e30e41048056813f009c010804f005e014c59c409d8b06197c0608c9f09b9019e0108027005e013c007805300cd00566ca8014804f0294027802f013a037c18c80210a8a009c00787ab01c2170c04f8015045a14142848fb504c50296010802f013a037c27f804f063202e423f87470e3201640108b390f561a9c2f9409f8a8a035c013409d83b202740278021089207640108067017211fc3a387190aa20d3c6cc8067017211fc3a387190a9a17dc651800303ad02760018165001e11fc3a387191946027204cc65b0cbe249c017c04f0b92008427e802f017e0b8c31c8423017e11fc3a38ca30406330404c8ff1018620ba04cc04f0b9218e404ac3190001013e32f804e80ff17041ba404f8406263402781db0cb623fc1498cbd168e1afc4ac874d08fe006c007406d8a22144c28384fb020a35bc22b806c809f1eac03f83130c720264027850d012a0bb203fc54500fe019a04cc0030132019c23f874701721514154409d8e9210aa04cc09906261eac32f84fb01960b3401b40998912008204bc04f012b320419282611c5e024e2d68e3881230d447cf408d89723e7a045c2ed0c620a84192850d028d01b6036868d08d9022623a8c890c46323a042c5cb009d01f60ed82b480f301e4314874b00f324fc32d894080ef141c16f40018002130a03ac001011501ce00087d280cb00040ef406380020baa030c00105f5016600088b880af0004074405580021d92028c00119dd013e00087b6809b00045c7404b80023112024c00117b50116000856e807b00047a7403b800205ea019c0011ab900c600086108013002436386070e9500264a78033001200c2019c5c90b820ada018c2d909fa0c3c019803100060342018c031129e3ecc02240378002193a018ce7300620c4c1b38e2b0da20b6422d8fb30386034c03980e700e100c64a7800106ce13f416c80f1133e070c188807880130024078402f800235c2015c02b0c720bb2015c7ab004e00ac120802b03f2009a015c827004d00a614c8020804f197c0108fcd00ce18e401380db05d9009e0018f9f1f9a00043d58bf311a6019c2cb800f0fa608ac12d836b0c7d00960008c4e803f000421e401b96f62082009c44b1f3d002e1aa8f9e80130d842a0851303ee0722000c6010c86185c30986470bfa1914004800b004a004c02b800107aa32dc00d80130012)) (q (ReplayFast.packedGroup 6 0x228405f8475009e027402e80a9054218c40ab80391a8e04ec7a8875b02c6001405a8057065e020476d82390eda2e2201cc423002e0c940188049008a38e42e68027114202fc0018421013a013c11283f7007e00e40104049804e018400b894f010a0124385870d0e2a1ac437480f100ba016c2f7840b081e0f9c1a7802116f6038c02f8f0b001d017e3588101089a0894124405b80ba108c0ab80750c960c94318824b048e07640ed8225001e351c736805f19d628a2024c0f10846005c192894f054222843318079191237b409d8021061a089401c8285007f017412386af0d720ad4061804901d900e60ec81db007d00c628e894e802f000c0858039129e03c40138423114200c4076804900f60174037862708ea0a446f986bb0d6a1af43748c950cd21a8c37d8ded191214a4010813b02ce067c00b84911bd2040c05040179dc606fc64f8d990166037423d8c39002e192c03840498182032424884f70942144423e8513011e3dd402d40318522030c6fa86b5129e01bc61b86ff016e11d431380f30922003c7b0811d0959009e0328423009200840188063004e2d2c001810b0622253c078806f00ee259c23a83e70b8e003c29680870cc6014c14886271a71021e00e86271905018e0188b4b0006042c188804900420304031894f01e201dc4b383e70b8e003c296806f08ea026c33180870039026e03b84750622259c2e3800f0a5a0304001810b0092014c043c2910c4e2bec11284a10a26183c42e40638092009e013894e806304444a78049004200c42e3800f01e20f9c29680030a1a026c068870b1a0e1c5437b8491118203ec08140318092009c001810b0622008401b808707ce1244239803101361c2c37b8062814f03e407140639bd20d3c6c080628063000c073803101d1026e28680d109c1021e04e8031014d019611d80030b86108c085831100ca253c28e8093006d01962e1831112ce253a031c103001d016e0dc84f716963b8c10e809b1a8100e600e866300a500c627c8064805b03f4010400180ee0ffc06081b509f60004010803107ce1d7c18a8d6b1c56060c02d846f069e04ec2068d6509cd000606081b509f600cc00080190ebe35ac12f8182800306d427d803900023a3c09d852707fe06d4060817f005a13ec7c38139000a066c4508d4080030c642e18000807300cc01c84fb0e161ae40318003084232f40ec80df007f1a1c00740318182027400c81b509f600841f380310626021c0c4870d00b61ba42058447108500c604e802107ce006423980c1007202b435a80030046143421080bf052632f401f813b1d4202f405d8e8b00621c34388870f0a521c9c3698eeb0b4a0bdc34e801c807f07642108293036a13ec3498183009e037c3258229001e004401f40ad813a0f9c232408780660c4c0108125030500463118b84800f01dc11d8293055a0ffc177864b0c9a0c6c73680e30c46001c0878020800f01dc0828533089a021c0db82e50b7608cc00380111d4208da035c0cb01c20244246403d8b9a0bbc01e80210b9e038c75a8e571a5100f61ff80770b9a0bbc001875d0b7e07fc08680e307fe173417785cf00421d742df8f1500d600dc18d80ad0c6213a401e40ad815a2c6417640ad865204a2052c2ef00ee006c6f38020806700cc2df80548143053400740658006042c084800300460a44032800f00d60294010809f01960f9c23980ad0142038a056c52f1302386a050c63701a6027c01586491cda14c407c8c0101620282032c0f10212124423980030c6e0d5c331806501a600846f4852d0df63bac2868078814b198c00186370c9a027404c80190842039c4a78109194e11cc2118075003a071c1a780a506ae003a052c64900d6008470f80e30a5e03fa03ac02700e9024e032806b001e18dc33180990032011402780d902122bdc21180f51a090196001806b001e18dc324809f0152024c05684f70212008c06980cb08e60d5c08186f90e3a152c07b80e303b63dbc5bd8047045e0192049c661015101ae4a7803589ee01ac0498649000614cc31b8023016200ac069809f015e068c01a80a19e86011a049c06b0126068c2114093810a192400185330c6e13dc01180b1006a198c04e809901b63d0c02740858006042a035c0030216042427b863700d60214331802a810b042427b80c5092101ae04c80c5003100fe73680e28067253c0018033001a01ac0078049062601dc0428093007e007421080df17f60a4435d86b50d7e228435886c1017e11d43138b5701c63e7418e82c904de09d4122403f80920c4c019800d010a003c01f810700660c4c024800d010a024c035800f01e20284331807700a6032c0fd835701c6081c2e9851101ca381c08c88f71f19028627d806b062608942d68129060614442318185052e016c0608ecc812707b41928092807f01ac024850d045603b401f81070cc6076c03c80530c4e03cc5fd829103f61ad407186c105963e7200bc017046220ac2dd843f1f1901be0778078801b01242e0800c80d7012403d40618cc6011a02ac313000101260248055062638d4089813b0c620c94096800f00de14b409a4055804a253c0528655064e04b418984fb0a22118c097808f00d63a1c0c2830100aa143427d86550142149c0308cd911dd04be052812d064e04ba052c049025a0294094894f0a26) (ReplayFast.packedGroup 6 0x1a0600040028299000a2d2c0008009000e038c001811b00dd000e000800d004a2d2c0378011001e000c000800d0216002c00380050012028c5a584fd0b920c5c071852b0c46004c3318099052600144a7807708ea329c28f80c10549004e015894f00ee04f45f28197022900460058422801b002c2118085000a000400480070146038c001800f001a037c09f400d8016021400380e3001e00340308293000a076c01981e108de03040f5400d969602e405f83650051001e003800d004a0002006c94f001600043cc806d000f0044001800b001e004c00a831b004218b400384230cc60032003c005000213f40018097008e001c057401580260004020894e80272dec176400b800a00040048b4b0026010c00880030002002c002800909fa2d2c07180a303c601bc07680050002002408d811d1851004e008801303ea0bb2009c0110c5a2d2c17682a1041a0c947b982bd03361a3c0264011800200144a781f70209003608580fd009d001e000803700a217140084005802a083c002823b002a00644a780130001001600280150132006410780db002e00844a78001000e01dc2868473017e00341718086802f00540278019000a036c00d800f00fa1af437d894f1142001c03b80bf1bd23274046834f002d006e002801501b6006c15a86bd0df6001400a80db0032253c00080770a1a033c64e808d017d006e2df853303b2155a00ac005006a0ab433180cb0056034c4a78001000e01dc28684f900de3f640468c9d0dfa1afc7998014802f0dc4000401585c6014a006c5f70a5a14bc00780e30b8a2c9c046889305650016000800b0846008c002800d0b8217242e28021010a003c07e8060801b000c002810700160014003800d197a1af437d894f0922198c03b850d036a380c0708083069e01fc036400d892207641498007000a02544a7866300ee14340da8e03008e11cc03780e103b6003c73680e30c46005c1a7801a8017003402a40058006108400382e300160bbc02a800d0009002e21180850002001c00a8019003e003c095801d0002013c4a788a1180601dc0da8e0300de1af4239808d001637f200fc0d7003a02a4000802f0302013c4a780770a1a06d4701806f011a189c3d980c1003e076465e86b50d7a1b2437d82f501060534010401f88e6171400f86f301060d3c2ad844d0a52054c010401f8b8a1b2477d82f51a362f0c2948021044a04ec2ad8e6519d500562488085000e0004211894f0cc6009428681b51c06014c02380e1002a00042e280530a1a01e4313807708e6009402381b51c0600bc00b834f0036076465e86b51df614a42aa401b8ab61134294853100421cdc16380e2802f123437986fd0dfe1afc65e81d91cda038c08d8efe802b0ab400781db0232002c0334013809601dc06a8af70199001e4a7800700790046016800e800f253c00380010f1a117c0824007800e0044009800103623ea2009c00109f2000c17980eb18b62eec009843b1609004e08f8bbc800f004c000845b000e003c00f84908027000422d819f00ee0044076800305e603ac5dd80150026006200ac51d07fe394c3978d770de61bf41f28c950d321a9435f8c251912048c093800f00fa0484376869b0d0202ac66881668027004400182f30002116c0758bbb0a22008c1b685ef1761004607684bd0921001e2e2803b10d50006018801b008a143400d80bf0072006c05f8017009e011403b80030842027400280270182000407680110042001c002801b002e089c0274007803602a400b804f008a000c2108005020a06dc00386bb0d6a1ac43648d631a3604ec1968014800f006c0018017009e011403b8475084202740028cbd03b2037c00780070025004606380190152030405f847505260f9c11483fd069a0044007801d01c63d840348ed2804f006c05f804500ee00140018421013a330435a8c95004e37b40104027807e006c05f8017008a00141778026807f006c05f8017009e011403b8475000a000c2108293013a003c03e86bb0d7e1c9c5ab80a501c5005e00d804500ee00140018421013a00e40398021007e005c660403f8036011401c86370182012408240398036000c054804500ee11d400284210526026409e83211931006e01c801b129e198c01f88a100f100fe010803f001e03c403b852d08ea341c03b802107ce17942ee8511022e144c7da8c0c809306dc743403f81e204c401080a7000a01dc29785cf0cc600ac370803c8073006c4a7803900c100f6286806e80730084002803500ee03c41f3822905262d2c03784750022038c31680fd001e00f41fb40358006041a019c29302f9006e4a7801b00662dec0de40338006042c071801b00ee00141498b4b0066035409e8f17001e198c2958077011201e2019c5c3047601644b380928037000c083894f000a0bbc00d80278b7e14cc03b868719860a3428882e48037001414982ef001e006c071877700c1004e01a8f92800b04440138423114200140428e73002603c4037809900660c4c010808b00020b8c00e8df3002f1ad464a8dec8027108c0028e73004e198c015809f00660084450866300f211d427d8313011608ac24885111eea004c03580910cd900160248005004e013c14180a8800b108c00b8325006201240228513004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25503 : (runProg 6 (evenMask 217) (s25503,get4 s25503 0) p25503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h64 h69 h84 h92 h96 h108 h111 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25503 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4889,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z915,(R Z5869 u120 120),Z915,Z915⟩,⟨Z1925,(R Z7669 u108 108),Z1925,Z1925⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z298 u69 69),Z5296,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,(R Z6342 u116 116),Z1182,Z1182⟩,(R u121 Z2125 121),Z3373⟩,⟨⟨Z535,(R Z5519 u96 96),Z535,Z535⟩,⟨Z1485,Z6733,Z1485,Z1485⟩,(R u126 Z2394 126),Z3718⟩,⟨⟨Z700,Z5693,Z700,Z700⟩,⟨Z1763,Z6939,Z1763,Z1763⟩,(R Z2663 u116 116),Z4506⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4981 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z6022 u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1966,(R (R Z7813 u108 108) u116 116),Z1966,Z1966⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z370 71),Z5353,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z6434 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2186 u108 108),Z3454⟩,⟨⟨Z564,(R Z5596 u96 96),Z564,Z564⟩,⟨(R u23 Z1555 23),Z6811,(R u23 Z1555 23),(R u23 Z1555 23)⟩,(R u111 Z2482 111),Z3783⟩,⟨⟨Z770,Z5741,Z770,Z770⟩,⟨Z1816,Z7061,Z1816,Z1816⟩,Z2719,Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z6110,Z1082,Z1082⟩,(R u111 (R u71 Z2021 71) 111),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z440,(R Z5405 u120 120),Z440,Z440⟩,⟨Z1339,Z6570,Z1339,Z1339⟩,Z2248,Z3572⟩,⟨⟨Z626,(R Z5623 u96 96),Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z6859 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2551 121),Z3841⟩,⟨⟨(R Z809 u96 96),Z5777,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1832,(R Z7198 u108 108),Z1832,Z1832⟩,(R u126 Z2806 126),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5237 u96 96),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1123,Z6198,Z1123,Z1123⟩,Z2074,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z484,Z5471,Z484,Z484⟩,⟨(R u92 Z1423 92),Z6654,(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3653⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5650 u96 96) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,Z6890,Z1743,Z1743⟩,Z2619,Z4014⟩,⟨⟨(R Z887 u20 20),(R Z5814 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7370,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2885,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5966,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7714 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),(R Z5310 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1208 u8 8) u20 20),Z6370,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,Z2136,Z3413⟩,⟨⟨Z544,(R Z5556 u120 120),Z544,Z544⟩,⟨(R Z1497 u125 125),Z6749,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u111 Z2431 111),Z3735⟩,⟨⟨Z704,(R Z5699 u120 120),Z704,Z704⟩,⟨Z1779,Z6973,Z1779,Z1779⟩,Z2668,Z4582⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4989 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,Z6042,Z1032,Z1032⟩,⟨Z1972,(R (R Z7828 u108 108) u116 116),Z1972,Z1972⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u1 Z392 1),Z5371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2198,Z3472⟩,⟨⟨Z574,(R Z5606 u96 96),Z574,Z574⟩,⟨(R (R Z1600 u87 87) u96 96),Z6822,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2507,Z3801⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5755,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1820,(R Z7091 u108 108),Z1820,Z1820⟩,(R (R Z2743 u54 54) u61 61),(R Z4786 u96 96)⟩⟩,⟨⟨⟨Z141,Z5034,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z6126,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2041,(R u126 Z3207 126)⟩,⟨⟨Z459,(R Z5412 u120 120),Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z6594 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2252,Z3589⟩,⟨⟨Z635,(R (R Z5629 u96 96) u120 120),Z635,Z635⟩,⟨(R u65 Z1703 65),(R Z6867 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2576,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5786 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z7234 u108 108),Z1836,Z1836⟩,(R u126 Z2818 126),(R Z4836 u96 96)⟩⟩,⟨⟨⟨Z285,(R Z5245 u96 96),Z285,Z285⟩,⟨Z1127,Z6234,Z1127,Z1127⟩,(R Z2080 u120 120),Z3321⟩,⟨⟨Z488,(R Z5485 u120 120),Z488,Z488⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z6674 u108 108),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u111 Z2332 111),Z3675⟩,⟨⟨Z679,Z5665,Z679,Z679⟩,⟨Z1750,Z6895,Z1750,Z1750⟩,Z2632,Z4058⟩,⟨⟨Z895,Z5833,Z895,Z895⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z7393 u108 108) u116 116),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u64 Z2895 64),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),Z5982,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1951,(R Z7772 u108 108),Z1951,Z1951⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z361 71),(R Z5342 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z6386 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2160 u58 58),Z3425⟩,⟨⟨Z548,Z5575,Z548,Z548⟩,⟨(R u126 Z1535 126),Z6764,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u127 (R u111 Z2435 111) 127),Z3741⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5705 u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1793,(R Z7018 u108 108),Z1793,Z1793⟩,Z2674,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5000,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z6066,Z1067,Z1067⟩,Z1976,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z421 65),Z5380,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6498,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2214 u47 47),Z3531⟩,⟨⟨Z583,(R Z5611 u96 96),Z583,Z583⟩,⟨(R u64 Z1626 64),Z6834,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u121 Z2535 121),Z3818⟩,⟨⟨Z788,Z5759,Z788,Z788⟩,⟨Z1824,(R Z7124 u108 108),Z1824,Z1824⟩,Z2758,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z5048 u120 120),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1105,Z6146,Z1105,Z1105⟩,(R (R Z2053 u8 8) u39 39),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨Z472,Z5429,Z472,Z472⟩,⟨(R u92 Z1369 92),(R Z6614 u108 108),(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2256,Z3595⟩,⟨⟨(R Z649 u69 69),(R Z5636 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1723,(R (R Z6879 u108 108) u116 116),Z1723,Z1723⟩,(R (R Z2586 u54 54) u58 58),Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5799 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R Z7274 u108 108),Z1845,Z1845⟩,(R (R Z2846 u39 39) u63 63),Z4843⟩⟩,⟨⟨⟨Z290,Z5266,Z290,Z290⟩,⟨(R u23 (R u7 Z1137 7) 23),Z6294,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,(R u57 Z2086 57),Z3339⟩,⟨⟨Z492,Z5497,Z492,Z492⟩,⟨Z1461,(R Z6698 u108 108),Z1461,Z1461⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨Z684,Z5670,Z684,Z684⟩,⟨Z1755,Z6900,Z1755,Z1755⟩,Z2655,Z4274⟩,⟨⟨(R u84 Z902 84),(R Z5847 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1911,(R (R Z7484 u108 108) u116 116),Z1911,Z1911⟩,(R u57 Z2940 57),(R Z4873 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4963 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z6002,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1961,(R Z7801 u116 116),Z1961,Z1961⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z365 71),(R Z5346 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),Z6406,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2171,Z3439⟩,⟨⟨Z555,(R Z5588 u96 96),Z555,Z555⟩,⟨(R u126 Z1546 126),(R Z6789 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u127 (R u111 Z2446 111) 127),Z3776⟩,⟨⟨(R u71 Z748 71),Z5723,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1799,Z7038,Z1799,Z1799⟩,Z2683,Z4745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z6086 u108 108),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u71 Z2013 71),Z3071⟩,⟨⟨(R u65 Z428 65),Z5395,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1316 92),Z6514,(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2244,Z3566⟩,⟨⟨(R Z594 u108 108),(R Z5617 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1672 1),(R Z6852 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2544 121),Z3835⟩,⟨⟨Z802,(R Z5771 u120 120),Z802,Z802⟩,⟨Z1828,(R Z7154 u108 108),Z1828,Z1828⟩,(R Z2767 u125 125),(R Z4810 u120 120)⟩⟩,⟨⟨⟨Z189,(R Z5054 u120 120),Z189,Z189⟩,⟨Z1112,Z6174,Z1112,Z1112⟩,Z2061,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z478,(R (R Z5440 u96 96) u120 120),Z478,Z478⟩,⟨(R u92 Z1376 92),Z6634,(R u92 Z1376 92),(R u92 Z1376 92)⟩,Z2260,Z3633⟩,⟨⟨Z653,(R (R Z5644 u96 96) u120 120),Z653,Z653⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,(R Z2610 u116 116),Z3986⟩,⟨⟨Z864,Z5805,Z864,Z864⟩,⟨(R (R Z1865 u108 108) u116 116),Z7300,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u127 Z2868 127),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5282 u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z6318,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,(R u121 Z2115 121),Z3355⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5504,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6716,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2388 126),Z3712⟩,⟨⟨Z692,(R Z5677 u120 120),Z692,Z692⟩,⟨Z1759,(R Z6915 u116 116),Z1759,Z1759⟩,Z2659,(R Z4422 u96 96)⟩,⟨⟨(R u84 Z906 84),(R Z5857 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u69 69),(R Z7610 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2947 57),Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4891 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5954,Z917,Z917⟩,⟨Z1928,(R Z7671 u116 116),Z1928,Z1928⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z319 71),Z5301,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u23 Z1184 23),Z6354,(R u23 Z1184 23),(R u23 Z1184 23)⟩,(R u121 Z2126 121),Z3375⟩,⟨⟨Z540,(R Z5539 u120 120),Z540,Z540⟩,⟨Z1487,Z6741,Z1487,Z1487⟩,(R u111 Z2428 111),Z3719⟩,⟨⟨Z701,Z5694,Z701,Z701⟩,⟨Z1764,(R Z6944 u116 116),Z1764,Z1764⟩,(R Z2664 u116 116),Z4554⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4982 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6026,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1968,(R Z7817 u116 116),Z1968,Z1968⟩,(R u57 Z3032 57)⟩,⟨⟨Z386,Z5354,Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z6442 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2187,Z3456⟩,⟨⟨(R Z569 u28 28),(R Z5598 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1591,(R Z6814 u108 108),Z1591,Z1591⟩,(R u111 Z2489 111),Z3786⟩,⟨⟨Z771,Z5748,Z771,Z771⟩,⟨Z1817,Z7075,Z1817,Z1817⟩,Z2735,Z4775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5026 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z6114,Z1088,Z1088⟩,(R u71 Z2022 71),(R u126 Z3204 126)⟩,⟨⟨Z452,Z5406,Z452,Z452⟩,⟨Z1341,Z6574,Z1341,Z1341⟩,Z2249,Z3574⟩,⟨⟨Z628,(R Z5626 u96 96),Z628,Z628⟩,⟨(R u65 Z1698 65),(R Z6861 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2556,Z3854⟩,⟨⟨(R Z810 u96 96),(R Z5780 u120 120),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1833,(R Z7200 u116 116),Z1833,Z1833⟩,(R u126 Z2807 126),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5238 u96 96),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1124,Z6202,Z1124,Z1124⟩,(R Z2077 u120 120),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z485,Z5476,Z485,Z485⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6658 u108 108),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3661⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5660 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,Z6892,Z1744,Z1744⟩,Z2620,Z4022⟩,⟨⟨(R u84 Z891 84),Z5821,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7377,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u64 Z2886 64),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4898 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5970,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7716 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),(R Z5324 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z6374,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2151,Z3415⟩,⟨⟨Z545,Z5557,Z545,Z545⟩,⟨(R Z1498 u125 125),Z6757,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u111 Z2432 111),Z3737⟩,⟨⟨(R u71 Z733 71),Z5700,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6975,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,Z2669,Z4590⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z6046,Z1054,Z1054⟩,⟨Z1973,(R Z7832 u116 116),Z1973,Z1973⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),Z5375,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z6462,Z1282,Z1282⟩,(R Z2210 u47 47),Z3495⟩,⟨⟨(R u92 Z575 92),(R Z5608 u96 96),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1614,(R Z6825 u108 108),Z1614,Z1614⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5756,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1821,(R Z7103 u108 108),Z1821,Z1821⟩,(R (R Z2744 u54 54) u61 61),Z4787⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z5040,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6134,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2042,(R u126 Z3208 126)⟩,⟨⟨Z461,Z5413,Z461,Z461⟩,⟨(R Z1364 u28 28),Z6602,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2253,Z3591⟩,⟨⟨Z644,(R Z5630 u96 96),Z644,Z644⟩,⟨(R u65 Z1704 65),(R Z6870 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2581 u54 54) u58 58),Z3863⟩,⟨⟨(R u65 Z843 65),(R Z5793 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z7243,Z1837,Z1837⟩,(R Z2821 u120 120),Z4839⟩⟩,⟨⟨⟨Z287,Z5248,Z287,Z287⟩,⟨Z1128,Z6258,Z1128,Z1128⟩,(R Z2081 u120 120),Z3326⟩,⟨⟨Z489,Z5486,Z489,Z489⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6682 u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u111 Z2334 111),Z3677⟩,⟨⟨Z680,Z5666,Z680,Z680⟩,⟨Z1752,Z6896,Z1752,Z1752⟩,Z2634,Z4082⟩,⟨⟨Z897,(R Z5835 u120 120),Z897,Z897⟩,⟨Z1900,(R Z7464 u108 108),Z1900,Z1900⟩,(R u64 Z2896 64),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4946,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5986,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,(R Z7780 u116 116),Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),(R Z5343 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z6394 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2161 u46 46) u58 58),Z3427⟩,⟨⟨Z550,Z5582,Z550,Z550⟩,⟨(R u126 Z1536 126),Z6772,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u127 (R u111 Z2437 111) 127),Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5714 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R Z7020 u116 116),Z1794,Z1794⟩,Z2677,Z4666⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5009 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6074,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u71 Z2007 71),(R u121 Z3058 121)⟩,⟨⟨(R u65 Z422 65),(R Z5387 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6502,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u111 Z2233 111),Z3550⟩,⟨⟨(R u92 Z584 92),(R Z5613 u96 96),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1659,(R Z6835 u108 108),Z1659,Z1659⟩,(R u121 Z2538 121),Z3823⟩,⟨⟨Z795,Z5766,Z795,Z795⟩,⟨Z1825,Z7145,Z1825,Z1825⟩,Z2761,Z4797⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5049,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R Z6154 u108 108),Z1107,Z1107⟩,(R (R Z2055 u8 8) u39 39),(R u127 Z3255 127)⟩,⟨⟨Z473,(R Z5434 u96 96),Z473,Z473⟩,⟨(R u92 Z1372 92),(R Z6622 u116 116),(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2257,Z3596⟩,⟨⟨(R Z650 u69 69),(R Z5638 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1724,(R Z6883 u116 116),Z1724,Z1724⟩,Z2596,Z3875⟩,⟨⟨(R u65 Z854 65),Z5800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R Z7276 u116 116),Z1848,Z1848⟩,(R u127 Z2862 127),Z4845⟩⟩,⟨⟨⟨Z291,Z5268,Z291,Z291⟩,⟨(R u23 (R u7 Z1139 7) 23),Z6298,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,(R u57 Z2089 57),Z3351⟩,⟨⟨Z503,(R Z5500 u120 120),Z503,Z503⟩,⟨Z1464,(R Z6710 u116 116),Z1464,Z1464⟩,(R u126 Z2380 126),Z3707⟩,⟨⟨Z687,Z5673,Z687,Z687⟩,⟨Z1756,Z6902,Z1756,Z1756⟩,Z2656,Z4350⟩,⟨⟨(R u84 Z903 84),(R Z5850 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1914,Z7513,Z1914,Z1914⟩,(R u57 Z2941 57),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4964,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6006,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1962,(R Z7804 u108 108),Z1962,Z1962⟩,Z3018⟩,⟨⟨(R u71 Z367 71),(R Z5348 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z6414,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2180,Z3443⟩,⟨⟨Z557,(R Z5589 u96 96),Z557,Z557⟩,⟨(R Z1547 u96 96),(R Z6791 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u111 Z2449 111),Z3778⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5730,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1813,Z7046,Z1813,Z1813⟩,(R Z2689 u20 20),(R Z4748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z6094 u116 116),Z1076,Z1076⟩,(R u71 Z2016 71),(R u64 Z3076 64)⟩,⟨⟨(R u65 Z430 65),(R Z5400 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),(R Z6518 u108 108),(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2245,Z3568⟩,⟨⟨Z599,(R Z5619 u96 96),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z6854 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),Z3837⟩,⟨⟨(R Z805 u96 96),Z5772,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1829,(R Z7163 u108 108),Z1829,Z1829⟩,(R Z2770 u125 125),Z4811⟩⟩,⟨⟨⟨Z247,Z5206,Z247,Z247⟩,⟨Z1116,Z6178,Z1116,Z1116⟩,Z2067,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z479,(R Z5441 u96 96),Z479,Z479⟩,⟨Z1384,(R Z6638 u108 108),Z1384,Z1384⟩,Z2261,Z3642⟩,⟨⟨Z654,(R Z5645 u96 96),Z654,Z654⟩,⟨Z1739,Z6887,Z1739,Z1739⟩,Z2611,Z3990⟩,⟨⟨Z882,(R Z5808 u120 120),Z882,Z882⟩,⟨(R Z1866 u108 108),Z7313,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2874 u87 87) u120 120),Z4857⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5283,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z6322,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,(R u121 Z2117 121),Z3357⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5506 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1475,Z6724,Z1475,Z1475⟩,(R u126 Z2390 126),Z3713⟩,⟨⟨Z693,Z5678,Z693,Z693⟩,⟨Z1760,Z6925,Z1760,Z1760⟩,(R Z2660 u116 116),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z907,Z5858,Z907,Z907⟩,⟨(R Z1922 u69 69),(R Z7614 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z928 23),Z5958,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1931,(R (R Z7683 u108 108) u116 116),Z1931,Z1931⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z5305,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u23 Z1186 23),Z6358,(R u23 Z1186 23),(R u23 Z1186 23)⟩,(R u121 Z2128 121),Z3378⟩,⟨⟨Z541,(R Z5548 u120 120),Z541,Z541⟩,⟨(R Z1495 u125 125),(R Z6744 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u111 Z2429 111),Z3722⟩,⟨⟨Z702,(R Z5695 u120 120),Z702,Z702⟩,⟨Z1765,Z6950,Z1765,Z1765⟩,Z2665,Z4558⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4985 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z6030,Z1023,Z1023⟩,⟨Z1969,(R Z7823 u108 108),Z1969,Z1969⟩,(R u57 Z3033 57)⟩,⟨⟨Z387,Z5356,Z387,Z387⟩,⟨(R u121 Z1277 121),Z6446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2188 u108 108),Z3458⟩,⟨⟨(R Z570 u28 28),(R Z5602 u96 96),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u127 Z1592 127),(R Z6816 u116 116),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2495,Z3799⟩,⟨⟨Z774,(R Z5750 u120 120),Z774,Z774⟩,⟨Z1818,(R Z7078 u108 108),Z1818,Z1818⟩,(R (R Z2740 u54 54) u61 61),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6118,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u111 (R u71 Z2023 71) 111),(R u126 Z3205 126)⟩,⟨⟨Z453,(R Z5409 u120 120),Z453,Z453⟩,⟨Z1358,Z6582,Z1358,Z1358⟩,Z2250,Z3578⟩,⟨⟨Z631,(R Z5627 u96 96),Z631,Z631⟩,⟨(R u65 Z1700 65),Z6864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2560,Z3858⟩,⟨⟨(R u1 Z814 1),Z5781,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z7209,Z1834,Z1834⟩,(R u126 Z2815 126),(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z5243 u96 96),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1125,(R Z6218 u108 108),Z1125,Z1125⟩,Z2078,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z486,(R Z5478 u120 120),Z486,Z486⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z6666 u116 116),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3671⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5661,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z6893,Z1746,Z1746⟩,Z2623,(R Z4038 u120 120)⟩,⟨⟨(R u84 Z892 84),(R Z5825 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z7381 u116 116),Z1871,Z1871⟩,(R u64 Z2887 64),(R Z4865 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z5974,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7721 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),Z5325,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z6378,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,(R (R Z2157 u46 46) u58 58),Z3422⟩,⟨⟨Z546,(R Z5569 u120 120),Z546,Z546⟩,⟨(R Z1499 u125 125),(R Z6760 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u127 (R u111 Z2433 111) 127),Z3738⟩,⟨⟨(R u71 Z736 71),(R Z5702 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6983,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,Z2671,Z4594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4993,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z6054,Z1056,Z1056⟩,⟨Z1974,(R (R Z7844 u108 108) u116 116),Z1974,Z1974⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z415 65),Z5376,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z6478 u108 108),Z1288,Z1288⟩,(R Z2212 u47 47),Z3498⟩,⟨⟨(R u92 Z578 92),(R Z5609 u96 96),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u64 Z1615 64),Z6830,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨(R Z784 u8 8),Z5757,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1822,Z7113,Z1822,Z1822⟩,Z2749,Z4790⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5044 u120 120),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1103,Z6138,Z1103,Z1103⟩,Z2047,(R u126 Z3209 126)⟩,⟨⟨Z462,(R Z5415 u120 120),Z462,Z462⟩,⟨(R Z1365 u28 28),Z6606,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2254,Z3593⟩,⟨⟨(R Z646 u69 69),(R Z5634 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1706,(R Z6874 u108 108),Z1706,Z1706⟩,(R (R Z2582 u54 54) u58 58),Z3864⟩,⟨⟨(R u65 Z845 65),Z5794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z7244 u108 108),Z1838,Z1838⟩,Z2825,Z4840⟩⟩,⟨⟨⟨Z288,Z5249,Z288,Z288⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z6278 u108 108),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,(R Z2082 u120 120),Z3333⟩,⟨⟨Z490,Z5494,Z490,Z490⟩,⟨(R (R u92 Z1443 92) u96 96),Z6686,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,(R u111 Z2336 111),Z3690⟩,⟨⟨Z681,Z5668,Z681,Z681⟩,⟨Z1753,(R Z6897 u108 108),Z1753,Z1753⟩,Z2651,Z4086⟩,⟨⟨Z899,Z5841,Z899,Z899⟩,⟨Z1903,(R Z7470 u108 108),Z1903,Z1903⟩,Z2897,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4949 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5994,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1957,Z7798,Z1957,Z1957⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z5344 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z6398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2162 u46 46) u58 58),Z3430⟩,⟨⟨Z551,(R Z5584 u120 120),Z551,Z551⟩,⟨(R u126 Z1544 126),(R Z6775 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u127 (R u111 Z2439 111) 127),Z3763⟩,⟨⟨(R u71 Z745 71),Z5715,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1796,(R Z7023 u108 108),Z1796,Z1796⟩,Z2678,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6078,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u71 Z2010 71),(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),Z5388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6506,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2239 u108 108),Z3563⟩,⟨⟨(R u92 Z586 92),(R (R Z5614 u96 96) u120 120),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u1 Z1663 1),(R Z6837 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨Z797,Z5768,Z797,Z797⟩,⟨Z1826,(R Z7148 u108 108),Z1826,Z1826⟩,Z2764,Z4801⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5051 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,(R Z6162 u116 116),Z1108,Z1108⟩,Z2057,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z476,(R Z5437 u96 96),Z476,Z476⟩,⟨(R u92 Z1373 92),Z6626,(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2258,Z3613⟩,⟨⟨(R Z651 u69 69),(R (R Z5640 u96 96) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1726,Z6884,Z1726,Z1726⟩,(R Z2607 u116 116),Z3881⟩,⟨⟨(R u65 Z856 65),Z5802,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R (R Z7288 u108 108) u116 116),Z1851,Z1851⟩,Z2863,(R Z4846 u120 120)⟩⟩,⟨⟨⟨Z292,(R Z5274 u120 120),Z292,Z292⟩,⟨(R u23 (R u7 Z1141 7) 23),Z6306,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,(R u57 Z2095 57),Z3352⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5501,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6713,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2384 126),Z3708⟩,⟨⟨Z689,Z5674,Z689,Z689⟩,⟨Z1757,Z6911,Z1757,Z1757⟩,Z2657,Z4382⟩,⟨⟨(R u84 Z904 84),(R Z5854 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u69 69),(R (R Z7562 u108 108) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2945 57),(R Z4880 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4966 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6010,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1963,(R Z7808 u108 108),Z1963,Z1963⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5349 u96 96) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z6418,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2183 u108 108),Z3445⟩,⟨⟨Z559,(R Z5592 u96 96),Z559,Z559⟩,⟨Z1553,Z6799,Z1553,Z1553⟩,Z2454,Z3780⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5736,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1814,(R Z7049 u108 108),Z1814,Z1814⟩,(R Z2690 u20 20),Z4749⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5018 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z6098,Z1077,Z1077⟩,(R u111 (R u71 Z2018 71) 111),(R u64 Z3088 64)⟩,⟨⟨(R u65 Z431 65),Z5401,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1326 92),(R Z6526 u116 116),(R u92 Z1326 92),(R u92 Z1326 92)⟩,Z2246,Z3569⟩,⟨⟨Z609,(R Z5621 u96 96),Z609,Z609⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),Z3839⟩,⟨⟨(R Z807 u96 96),Z5774,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1830,(R (R Z7168 u108 108) u116 116),Z1830,Z1830⟩,(R Z2771 u125 125),(R Z4823 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5219 u120 120),Z267,Z267⟩,⟨Z1119,Z6182,Z1119,Z1119⟩,Z2069,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z481,(R Z5461 u120 120),Z481,Z481⟩,⟨Z1393,(R Z6646 u116 116),Z1393,Z1393⟩,Z2262,Z3645⟩,⟨⟨Z657,(R (R Z5647 u96 96) u120 120),Z657,Z657⟩,⟨Z1740,Z6888,Z1740,Z1740⟩,(R Z2612 u116 116),Z3994⟩,⟨⟨Z883,Z5809,Z883,Z883⟩,⟨(R Z1867 u116 116),Z7325,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u64 Z2883 64),Z4859⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5289 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z6326,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,(R u121 Z2119 121),Z3359⟩,⟨⟨Z523,(R Z5514 u96 96),Z523,Z523⟩,⟨Z1476,(R Z6727 u108 108),Z1476,Z1476⟩,(R u126 Z2391 126),Z3715⟩,⟨⟨Z695,Z5685,Z695,Z695⟩,⟨Z1761,(R Z6928 u108 108),Z1761,Z1761⟩,(R Z2661 u116 116),(R Z4462 u96 96)⟩,⟨⟨Z908,(R Z5860 u120 120),Z908,Z908⟩,⟨(R Z1923 u69 69),(R Z7616 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2949 121),(R Z4886 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4895 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u20 20),Z5962,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1937,(R Z7708 u108 108),Z1937,Z1937⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),Z5308,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z6366,Z1197,Z1197⟩,Z2131,Z3412⟩,⟨⟨Z543,Z5549,Z543,Z543⟩,⟨(R Z1496 u125 125),(R Z6746 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 (R u111 Z2430 111) 127),Z3733⟩,⟨⟨Z703,Z5696,Z703,Z703⟩,⟨Z1773,Z6964,Z1773,Z1773⟩,Z2667,Z4562⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4988 u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1025 23),Z6038,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1971,(R Z7825 u116 116),Z1971,Z1971⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),Z5361,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6450,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2189,Z3471⟩,⟨⟨(R Z572 u28 28),(R (R Z5605 u96 96) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u127 Z1595 127),Z6818,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2506 u108 108) u128 128),Z3800⟩,⟨⟨Z777,Z5754,Z777,Z777⟩,⟨Z1819,(R Z7080 u116 116),Z1819,Z1819⟩,(R (R Z2741 u54 54) u61 61),Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5033 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6122,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2030,(R u126 Z3206 126)⟩,⟨⟨Z456,Z5410,Z456,Z456⟩,⟨(R Z1362 u28 28),(R Z6586 u108 108),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2251,Z3579⟩,⟨⟨Z632,(R Z5628 u96 96),Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z6865 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2563,Z3859⟩,⟨⟨(R u1 Z823 1),Z5784,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,Z7233,Z1835,Z1835⟩,(R u126 Z2816 126),(R (R Z4835 u96 96) u120 120)⟩⟩,⟨⟨⟨Z284,(R (R Z5244 u96 96) u120 120),Z284,Z284⟩,⟨Z1126,(R Z6226 u116 116),Z1126,Z1126⟩,(R Z2079 u120 120),Z3319⟩,⟨⟨Z487,Z5479,Z487,Z487⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6670,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R Z2320 u46 46) u61 61),Z3672⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5663,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1749,Z6894,Z1749,Z1749⟩,Z2626,Z4042⟩,⟨⟨(R u84 Z894 84),Z5826,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R Z7384 u108 108),Z1879,Z1879⟩,Z2888,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4901 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5978,Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7728 u108 108) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5327 u96 96),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1235,Z6382,Z1235,Z1235⟩,(R (R Z2159 u46 46) u58 58),Z3424⟩,⟨⟨Z547,Z5570,Z547,Z547⟩,⟨(R u126 Z1533 126),(R Z6762 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u111 Z2434 111),Z3739⟩,⟨⟨(R u71 Z739 71),Z5703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7009,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,Z2672,Z4614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4995,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z6058,Z1058,Z1058⟩,⟨Z1975,(R Z7848 u116 116),Z1975,Z1975⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z418 65),(R Z5379 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6486 u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2213,Z3530⟩,⟨⟨(R u92 Z580 92),(R Z5610 u96 96),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u64 Z1616 64),Z6832,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨Z785,(R Z5758 u120 120),Z785,Z785⟩,⟨Z1823,Z7123,Z1823,Z1823⟩,Z2757,Z4793⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5045,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1104,Z6142,Z1104,Z1104⟩,(R (R Z2052 u8 8) u39 39),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z470,(R Z5428 u120 120),Z470,Z470⟩,⟨(R Z1366 u28 28),Z6610,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2255,Z3594⟩,⟨⟨(R Z647 u69 69),(R (R Z5635 u96 96) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,(R Z6876 u116 116),Z1712,Z1712⟩,(R (R Z2585 u54 54) u58 58),Z3866⟩,⟨⟨(R u65 Z847 65),Z5796,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1839,(R Z7268 u108 108),Z1839,Z1839⟩,Z2826,Z4842⟩⟩,⟨⟨⟨Z289,Z5256,Z289,Z289⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z6286 u116 116),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,Z2083,Z3337⟩,⟨⟨Z491,(R Z5496 u120 120),Z491,Z491⟩,⟨Z1447,(R (R Z6694 u108 108) u116 116),Z1447,Z1447⟩,(R Z2346 u125 125),Z3691⟩,⟨⟨Z683,(R Z5669 u120 120),Z683,Z683⟩,⟨Z1754,(R Z6899 u116 116),Z1754,Z1754⟩,Z2652,Z4246⟩,⟨⟨(R u84 Z901 84),Z5845,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,(R Z7472 u116 116),Z1905,Z1905⟩,(R u64 Z2898 64),Z4872⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5998,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1960,(R Z7799 u108 108),Z1960,Z1960⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),(R Z5345 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1250 57),Z6402,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2169,Z3437⟩,⟨⟨Z553,(R Z5587 u96 96),Z553,Z553⟩,⟨(R u126 Z1545 126),Z6786,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u127 (R u111 Z2443 111) 127),Z3775⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5722 u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1797,(R (R Z7032 u108 108) u116 116),Z1797,Z1797⟩,Z2680,(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6082,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u111 (R u71 Z2012 71) 111),(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),(R Z5394 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1315 92),Z6510,(R u92 Z1315 92),(R u92 Z1315 92)⟩,Z2243,Z3564⟩,⟨⟨(R u92 Z589 92),(R Z5615 u96 96),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u1 Z1666 1),Z6849,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨Z799,Z5769,Z799,Z799⟩,⟨Z1827,Z7153,Z1827,Z1827⟩,(R Z2766 u125 125),Z4804⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5052,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1110,Z6166,Z1110,Z1110⟩,Z2058,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z477,(R Z5439 u96 96),Z477,Z477⟩,⟨(R u92 Z1375 92),Z6630,(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2259,Z3620⟩,⟨⟨Z652,(R Z5641 u96 96),Z652,Z652⟩,⟨Z1729,Z6885,Z1729,Z1729⟩,(R Z2608 u116 116),Z3974⟩,⟨⟨Z859,(R Z5804 u120 120),Z859,Z859⟩,⟨Z1857,(R Z7289 u108 108),Z1857,Z1857⟩,(R u127 Z2865 127),Z4847⟩⟩,⟨⟨⟨Z293,Z5275,Z293,Z293⟩,⟨(R u23 (R u7 Z1143 7) 23),Z6314,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,(R u121 Z2112 121),Z3353⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5503 u120 120),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2386 126),Z3710⟩,⟨⟨Z690,Z5676,Z690,Z690⟩,⟨Z1758,Z6912,Z1758,Z1758⟩,Z2658,Z4386⟩,⟨⟨(R u84 Z905 84),Z5855,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u69 69),(R Z7608 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2946 57),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4977,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z6014 u108 108),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1965,(R Z7810 u116 116),Z1965,Z1965⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z369 71),(R Z5350 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z6422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2185 u108 108),Z3451⟩,⟨⟨Z561,(R (R Z5595 u96 96) u120 120),Z561,Z561⟩,⟨Z1554,Z6807,Z1554,Z1554⟩,Z2472,Z3782⟩,⟨⟨Z758,(R Z5740 u120 120),Z758,Z758⟩,⟨Z1815,(R Z7051 u116 116),Z1815,Z1815⟩,(R Z2691 u20 20),Z4772⟩⟩,⟨⟨⟨Z87,Z5019,Z87,Z87⟩,⟨Z1079,Z6102,Z1079,Z1079⟩,(R u71 Z2019 71),(R (R Z3095 u28 28) u58 58)⟩,⟨⟨Z436,Z5403,Z436,Z436⟩,⟨(R u92 Z1328 92),Z6530,(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2247,Z3570⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5622 u96 96) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1694 65),Z6858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2550 121),Z3840⟩,⟨⟨(R Z808 u96 96),(R Z5776 u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1831,Z7181,Z1831,Z1831⟩,(R u126 Z2803 126),(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5220,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1121,Z6190,Z1121,Z1121⟩,Z2071,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z483,Z5462,Z483,Z483⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6650,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2295,Z3651⟩,⟨⟨Z663,(R Z5648 u96 96),Z663,Z663⟩,⟨Z1741,Z6889,Z1741,Z1741⟩,Z2613,Z4010⟩,⟨⟨(R Z885 u20 20),Z5812,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7336,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2884,Z4861⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5290,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z6334 u108 108),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,(R u121 Z2123 121),Z3372⟩,⟨⟨Z526,(R (R Z5518 u96 96) u120 120),Z526,Z526⟩,⟨Z1481,Z6731,Z1481,Z1481⟩,(R u126 Z2393 126),Z3716⟩,⟨⟨Z699,Z5691,Z699,Z699⟩,⟨Z1762,(R Z6930 u116 116),Z1762,Z1762⟩,(R Z2662 u116 116),Z4478⟩,⟨⟨Z910,(R Z5866 u120 120),Z910,Z910⟩,⟨Z1924,(R (R Z7628 u108 108) u116 116),Z1924,Z1924⟩,(R u121 Z2951 121),Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25503 ok25503)
