import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s36993 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 909811792493494298) (lf 155653)) (node (lf 123156108116120) (lf 83571340345368) (lf 123156108116120) (lf 123156108116120)) (node (lf 99135754527527676485877828) (lf 8634058128869695373398) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870067985174806694) (lf 7231754255613330292744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 837753102903230488) (lf 8191264187117543702566) (lf 106507)) (node (lf 164929764360204) (lf 8456634412) (lf 164929764360204) (lf 164929764360204)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 6272559594774731063308) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 1117002667811340360) (lf 108858631192646) (lf 99516071190661)) (node (lf 34638576050203) (lf 8486484158687564480566) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 1130514567211335702) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 909804097522712588) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50029859659795) (lf 6862999526919656341528) (lf 50029859659795) (lf 50029859659795)) (node (lf 125907840311491) (lf 9150548940839411433544) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269340878) (lf 138001460478008) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260709) (lf 7453223278585886048278) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3359067) (lf 7453340377673756033056) (lf 1335431)) (node (lf 29140078338083) (lf 8486421093999130017820) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416455883) (lf 1117010363386036310) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 675614717875765256) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112159649513604) (lf 85769423388683) (lf 909820589123387434) (lf 112159649513604)) (node (lf 12550856883) (lf 9150503893848021368884) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 137997836746760) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 7010438364923710062604) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 117656200593419) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 100064014762038) (lf 12685107357) (lf 12685107357)) (node (lf 103971162662587912732344344) (lf 137999044706330) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 7453178241490100633620) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 819738703521300504) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 1035937873914544200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 8781505945485701529622) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 909817289648832548) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1035913683719208988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 119855224062042) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 765686709349597192) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5436088337) (lf 1008905281906409524) (lf 108857020432440) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 1026919678603984948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522401300) (lf 1130507969470382092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 7010483400919983849484) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 123154631475296) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 963872583295090746) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 1130496975964553252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 7896161310237346398232) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 1035940071998275660) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 1130514570432561222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7305631313796454940698) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3473779) (lf 891803990382542886) (lf 319495)) (node (lf 58827831877675) (lf 1008918473160097836) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1053967664647323748) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 891787498379329544) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122323) (lf 100063074762763) (lf 7453376422963449479230) (lf 46732801122323)) (node (lf 135801968320663) (lf 8633913996089433210934) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 137998641856532) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056411) (lf 882782497342423052) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233353) (lf 9329164400) (lf 48930482233353) (lf 48930482233353)) (node (lf 8338874188302428700867) (lf 102263038017594) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701911) (lf 137999850078246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 909808493958610964) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 8265123213309972791320) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 8634085149367948017748) (lf 48933703852103) (lf 48933703852103)) (node (lf 65427989127207) (lf 16442392656) (lf 65427989127207) (lf 65427989127207)) (node (lf 3342661) (lf 765696606027989018) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 8781559990880253329434) (lf 286731)) (node (lf 2886000675) (lf 8633886960198017777692) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 8412724221582542372950) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 666607515399782408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155211) (lf 1008889888743620632) (lf 91266445148198) (lf 1155211)) (node (lf 4228243495) (lf 8633895980591412068404) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 1130491476527284232) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 112159515082828) (lf 1071978764487606360) (lf 117108525670533)) (node (lf 1414164371814563866) (lf 1008906380545622070) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48934106505241) (lf 1130534358420930582) (lf 48934106505241) (lf 48934106505241)) (node (lf 991345) (lf 76972793987084) (lf 991345) (lf 991345))) (node (node (lf 85232590831888008332066826) (lf 810731503327019032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342661) (lf 8634085142770878251080) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690018337) (lf 134703730999352) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7010528442413815775254) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3277151) (lf 891800693055733792) (lf 1597579)) (node (lf 10773348923200854310916) (lf 954848890426392604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 8486511200076538052698) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 7453178234893030866952) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 85771236130844) (lf 93464394596394) (lf 385055)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 134699302060040) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 675616915825278988) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 1035947770391609434) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 720657307998093332) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 8633913979596758794264) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1117002666804641864) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 138001460625470) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 882787997316579350) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 12282290339) (lf 1053928083168247836) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 9150612004428334268512) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 909801896486043656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 111056580591672) (lf 1812127763)) (node (lf 34638441930775) (lf 1035926877858742324) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364884) (lf 1130514566540247052) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117028512710705334) (lf 738667308461096972) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 31338296188951) (lf 1117019160485757030) (lf 31338296188951) (lf 31338296188951)) (node (lf 5033730115) (lf 981886980865081402) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 1103503965503078436) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 909808493555810324) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 8486457120597125791768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044291) (lf 112158642667596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727093284) (lf 1103503967784779846) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162431) (lf 738675005042491418) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3375481) (lf 999890383050047526) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1117009263874179116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 125352782200932) (lf 7449747535) (lf 7449747535)) (node (lf 16040902862) (lf 909801897425715208) (lf 16040902862) (lf 16040902862))) (node (node (lf 46731190509573) (lf 981886982677020730) (lf 909831585313407038) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 8265042165009354391606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653068439) (lf 137998642053140) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056381) (lf 76972793724940) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 6641530511643681980440) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418591) (lf 138000118251562) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440925) (lf 81370840498196) (lf 3440925) (lf 3440925))) (node (node (lf 53328528793625) (lf 9150593950447406153752) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933166964745) (lf 8486529211176512684116) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 16442523728) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 909811792090693658) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 7453223284083444187168) (lf 548899)) (node (lf 11476967587) (lf 819740901605031964) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 666607517547266056) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 810733704162213916) (lf 93465468141610) (lf 1155085)) (node (lf 3691421747) (lf 7822257255745224917044) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 134699301666824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 7822122132367603810436) (lf 981901276328181844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911211163) (lf 8634112154473037873206) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 7822239225953552613400) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 8486529204579442917448) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101313244) (lf 16442392632) (lf 15101313244) (lf 15101313244)) (node (lf 3162411) (lf 82468741251094) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 909815092638990368) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 8486484144393913319452) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634004080183119200394) (lf 1008926171754922074) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234498250) (lf 7453205256490795139080) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695883) (lf 126453166161964) (lf 999903577189630008) (lf 1695883)) (node (lf 1387139475112869924) (lf 9150548929844295155764) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 7231817308207136849932) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 1117012563684425818) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732412989545260630046) (lf 8633995063081749282874) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 134700912279584) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 7896107267041817853976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98530627489893313900199942) (lf 9150539935839179931724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 1130534361105285182) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 82469278318614) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 909817290588504100) (lf 10000375941)) (node (lf 1368229) (lf 819754091852234796) (lf 1368229) (lf 1368229)) (node (lf 121509793800333) (lf 1053965465624068192) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324303) (lf 1071931485487300616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 918834388870463542) (lf 5906235448) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1053941277307781172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 134699570495500) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 7453232280287582666764) (lf 8121032761) (lf 8121032761))) (node (node (lf 48932092846103) (lf 1117021358502264843) (lf 48932092846103) (lf 48932092846103)) (node (lf 13624713411) (lf 1008908579568877626) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 1130496976098770982) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 81370840236052) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 954846692342661144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 8486466160781729382484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260004) (lf 1130534361642156102) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326271) (lf 7453232287984164061210) (lf 3326271) (lf 3326271)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 855775194571587622) (lf 79791760533807327459983364)) (node (lf 128655344099466) (lf 1053967664244621356) (lf 128655344099466) (lf 128655344099466)) (node (lf 6375989319) (lf 1117019159479058534) (lf 6375989319) (lf 6375989319)) (node (lf 7584211025) (lf 74773770731528) (lf 7584211025) (lf 7584211025))) (node (node (lf 83418980840614172431630340) (lf 1053944576715079738) (lf 891820485338775620) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 9150503894947532996662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 1130491477466808342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1941725) (lf 855760900920426508) (lf 1941725) (lf 1941725))) (node (node (lf 87971199107220) (lf 7895909108658213191704) (lf 87971199107220) (lf 87971199107220)) (node (lf 97926090784102505085681668) (lf 8634031099575349706824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105785658228184424395685918) (lf 1103492970789290026) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 7010456384819777716246) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884652056) (lf 1026904285441196056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120437257) (lf 9150621005030519259220) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 16442523736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 84669375119386) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 855771894291824672) (lf 1335429)) (node (lf 12013887651) (lf 837755301054070812) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1026938371241181270) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 675614714654539784) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 7453367404769078444074) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 7822320306140008218676) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309060) (lf 1117009265149542484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224218816401005428890) (lf 1053942375879884854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769417) (lf 1130511268944838682) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 693635710233821204) (lf 3293443) (lf 3293443))) (node (node (lf 981870491076804746) (lf 8412535036313332006936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8412670172896167502018) (lf 1026930674659786824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101296800) (lf 16442523704) (lf 15101296800) (lf 15101296800)) (node (lf 3309867) (lf 1071939182068695062) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 1071944679627227168) (lf 2483101701)) (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 1035947769519194202) (lf 1679437) (lf 1679437)) (node (lf 9224444022773874507946) (lf 7453232278088559411208) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731789) (lf 9329164332) (lf 107757508788280) (lf 2214731789)) (node (lf 1387139475112755220) (lf 9150593965840568942644) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386017198214) (lf 123152819290123) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325111) (lf 954865384040333370) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 1130514567882424352) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 747678905762365460) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 8633977029991542095896) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986883) (lf 9150593979034708475980) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772442787) (lf 134703328460868) (lf 15772442787) (lf 15772442787)) (node (lf 3211577) (lf 6272613645666841002010) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 7010528451209908797478) (lf 13221666949)) (node (lf 11141415048) (lf 1116992771199516716) (lf 11141415048) (lf 11141415048)) (node (lf 1062962225558880396) (lf 8634112179761805312100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110620845065368920025317422) (lf 7453367386077380771848) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 1008906381418037302) (lf 130849266401336) (lf 12013756563)) (node (lf 105015642841239) (lf 7896044233139708969014) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1130491477332590612) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712122612) (lf 7453250294686092181516) (lf 16712122612) (lf 16712122612))) (node (node (lf 31337759285257) (lf 136347495825419) (lf 31337759285257) (lf 31337759285257)) (node (lf 14161600707) (lf 1035930177333149754) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7453367392674450538516) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 8634040080386325397528) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 963886876946251860) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7010528444612839030810) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10268778629) (lf 702645114081869848) (lf 882796792335859750) (lf 10268778629)) (node (lf 1351104630041640972) (lf 128650377510956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 128651317084266) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 102263910547514) (lf 999906875724726340) (lf 117108525670547)) (node (lf 11511308765289750364184) (lf 9150539923744552026166) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332287348821) (lf 134700241190934) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800671) (lf 7453376395475658784780) (lf 8523800671) (lf 8523800671))) (node (node (lf 1269787) (lf 837753097467297816) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 8043744296414825070664) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162959) (lf 1130525563669954602) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293473) (lf 7453205264187376533526) (lf 3293473) (lf 3293473))) (node (node (lf 10805813401) (lf 9150620972045170425880) (lf 10805813401) (lf 10805813401)) (node (lf 57730333810761) (lf 1117009264277127252) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375437) (lf 8191210137324945391642) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 909811793030365210) (lf 286725)) (node (lf 1335331) (lf 1116976278928293912) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 981902374027870294) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243941) (lf 7453115184498247565320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 221195) (lf 900803493189845003) (lf 909818391173873702) (lf 221195)) (node (lf 3154468903) (lf 136347898544172) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998051014) (lf 1130484879457419272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056437) (lf 666609714423037964) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 109960223506504) (lf 122052099637328) (lf 117108257235077)) (node (lf 32439015923739) (lf 8634058111277509328950) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 137998776270870) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040505) (lf 76971720179724) (lf 1040505) (lf 1040505))) (node (node (lf 50031738740763) (lf 7379508360984463310872) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 963880279876485192) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610177982670) (lf 134703328297016) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309861) (lf 747680005273993238) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3440987) (lf 882793493800976416) (lf 1597575)) (node (lf 29140078338053) (lf 8633995046589074866204) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509478091) (lf 117656200806486) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 8781325793804024987656) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112160656171146) (lf 85771236016156) (lf 8191264189316566958122) (lf 112160656171146)) (node (lf 12282388643) (lf 918833288486420532) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 137997836812296) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 7231799293808627335180) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 117657073336406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548469) (lf 1116992771602710582) (lf 1548469) (lf 1548469)) (node (lf 103972048106303450790821912) (lf 137999044771866) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 693635712381304852) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 7822257240352062128152) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167501956) (lf 1053952271484534856) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024067) (lf 1130512370872401982) (lf 6913024067) (lf 6913024067)) (node (lf 3522861) (lf 7453367393773962166294) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 90165859516452) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 9150620974244193681436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104460) (lf 1117012562812010586) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 765686710423339016) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 98963563118603) (lf 108858631045176) (lf 1204243)) (node (lf 1098981675319459988) (lf 9150611980239078457396) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 117112149942421) (lf 1103489670241091596) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7231844329804901122060) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 125353654616164) (lf 31337759301653) (lf 31337759301653)) (node (lf 12752224416) (lf 8265123232001670463546) (lf 12752224416) (lf 12752224416)) (node (lf 9224362949183415074970) (lf 134701180715044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 765693306419363860) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 8043735262827291246616) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 9150621000632472748108) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603338648727339076) (lf 134703462613062) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 7453205266386399789082) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3506547) (lf 909818389160460326) (lf 581639)) (node (lf 58827831894059) (lf 1117004865827602476) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 9150639028225121796196) (lf 5436465227) (lf 5436465227)) (node (lf 16040935654) (lf 891787498916200456) (lf 16040935654) (lf 16040935654))) (node (node (lf 29139004497941) (lf 1116992772475125814) (lf 909831583702794302) (lf 29139004497941)) (node (lf 855784546461073558) (lf 837769593765707830) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 1130507970007253012) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056379) (lf 909804095509299212) (lf 2056379) (lf 2056379))) (node (node (lf 48932092911641) (lf 136347898544135) (lf 48932092911641) (lf 48932092911641)) (node (lf 1613893) (lf 1116994970625966138) (lf 1613893) (lf 1613893)) (node (lf 69825498701855) (lf 1130525563401519142) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 909808494495481876) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 981868289167409176) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 1008922872280514644) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 16845045840) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 8781415875692177211418) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 999883785980543002) (lf 548875)) (node (lf 3422871587) (lf 810733702350274588) (lf 3422871587) (lf 3422871587)) (node (lf 110514207752328) (lf 8486511197877514797142) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454243913) (lf 7231790284410349322248) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1269899) (lf 83570400100363) (lf 855777391849963562) (lf 1269899)) (node (lf 7449468967) (lf 819754095744565300) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 1117004865827602443) (lf 130849266532440) (lf 117110136348821)) (node (lf 1414162721943142426) (lf 8486529194683838267446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882073) (lf 1130491477735243802) (lf 66526426882073) (lf 66526426882073)) (node (lf 991329) (lf 1071933684510949388) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897477251082) (lf 9150395792063801491480) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377215173) (lf 1008916275210747976) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338129) (lf 138002265882680) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3318163) (lf 909815091028377632) (lf 1335443)) (node (lf 10773348927598900822020) (lf 9150539909450900865052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768067) (lf 8634085152666482901082) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 693629115311538184) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 100064886702124) (lf 93465468403754) (lf 647199)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 137997836943368) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 1053962168901124186) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576148511) (lf 8043699252721969889338) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909840411) (lf 1130493677161185312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 837753101091291160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 109959619412040) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 138001460691006) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 891795195497594902) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 7453367401470543560740) (lf 10000343173)) (node (lf 15503515811) (lf 1116978477548830748) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1026943868799320160) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 74772159856648) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 98964502642699) (lf 999910174259494968) (lf 10134659219)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 134699570298892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 1117019159478976523) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 9150566947541339553850) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 1130525563267301412) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 81369229623316) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 8634031073187070640152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 1117004866230616140) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 1130525565549002822) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 7453223280784909303834) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3408249) (lf 91266444886054) (lf 1630343)) (node (lf 129205167022243) (lf 1117010363385823276) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1117018060370149476) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 74772696924168) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801187861) (lf 1053944574500093959) (lf 999903577189843006) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 9150485880549023481910) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116066455) (lf 1130525562193559572) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007277) (lf 1071933684510556172) (lf 2007277) (lf 2007277))) (node (node (lf 88520954929289) (lf 6862891440528599253016) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 7896161336625625464904) (lf 55530505183301) (lf 55530505183301)) (node (lf 105785658228184424664186958) (lf 1130507971483648042) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3473693) (lf 1071938082557329428) (lf 3473693) (lf 3473693))) (node (node (lf 53328528777241) (lf 1008889887871205400) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 1026937270790029396) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 16845176912) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 84667764506650) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 747685502832132128) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8486529212276024311894) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 666607518621007880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 24740152582149) (lf 819740903416971292) (lf 1071950177184972842) (lf 24740152582149)) (node (lf 3959857203) (lf 8043618184630142189620) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 137997836550152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 666609717644263436) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309074) (lf 1008922874092453972) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150620029098) (lf 1035927977370370102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 134700509626394) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 675621313334919188) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 7896026202248525037592) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289221) (lf 8634103157169387765832) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095008) (lf 16845045816) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 82469278122006) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3375461) (lf 8781559994178788212768) (lf 1089541)) (node (lf 12148056197) (lf 8634058096983858167836) (lf 12148056197) (lf 12148056197)) (node (lf 8634058124478226456714) (lf 1026940570264436826) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444023324234498218) (lf 720650713075810312) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695879) (lf 128652189450284) (lf 104460584468536) (lf 1695879)) (node (lf 1387139475112869908) (lf 963869284760207412) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 119855223881735) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11732696719070832476190) (lf 9150503897146556252218) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350219) (lf 137999447162912) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 738671706507608084) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 8043681219631762702360) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 9150548943038434689100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 82470352060438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 909817291662245924) (lf 11074117765)) (node (lf 11208532105) (lf 1116991671687872556) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 1117015860944175200) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 7453340364479616499720) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 6979977272) (lf 10403111059)) (node (lf 93696104703966975552176150) (lf 1116991671688364084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775721031) (lf 1130534357749841932) (lf 52232775721031) (lf 52232775721031)) (node (lf 8120901689) (lf 765688906225369100) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 8634103149472806371386) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 134701314932774) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 1071938082557067284) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 8043744270026546003992) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489772093574) (lf 8634040113371674230868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099004218327990436) (lf 138002265931850) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 747682206444732442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 8191210143922015158310) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 1117018059967332396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449731143) (lf 126452293828710) (lf 7449731143) (lf 7449731143)) (node (lf 7584161873) (lf 1071931485487562760) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516071190675) (lf 102263910432826) (lf 909834883848290372) (lf 99516071190675)) (node (lf 66524279136281) (lf 7896161326730020814902) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108003719927611542) (lf 1130493676490096662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1941693) (lf 7453367388276404027404) (lf 1941693) (lf 1941693))) (node (node (lf 84122707067016) (lf 702645112269930520) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681079912863791333380) (lf 954873079682203720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105785658223678075989245982) (lf 1130514568553513002) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 7453178242589612261398) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 9150611964845915668504) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 9150639019429028773972) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 138004682096728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7305766421785276301338) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 909815090625576992) (lf 1597573)) (node (lf 15235113123) (lf 8265042150715703230492) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1035945569556414550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 7453160220494521352200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 7453376411968333201450) (lf 81000834017453136398098442)) (node (lf 12550840499) (lf 7896107282434980642868) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 1130512367248523272) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 6124994649384040972300) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 116557561708628) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9150639002936354357302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287234073) (lf 1130512368456482842) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403978) (lf 8633895965198249279512) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7822338331541218279556) (lf 8634112164368642523208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 16845176888) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 7453340372176197894166) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 747687701855387684) (lf 4630585349)) (node (lf 1026919682161262724) (lf 1026906484464451612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 1053962167089184858) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726117) (lf 747672310840082440) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 918833289358835764) (lf 107758045659192) (lf 5435957261)) (node (lf 99517816152213) (lf 1008905281033994292) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 1130496974353940492) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 693631315408535564) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 123154631360608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819316918) (lf 8043744288718243676218) (lf 12819316918) (lf 12819316918)) (node (lf 122610245001371) (lf 137999447359520) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7453232284685629177876) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 900803495874592792) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497987) (lf 8486529206778466173004) (lf 118210990497987) (lf 118210990497987)) (node (lf 8634112179769926238370) (lf 134703328591940) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277113) (lf 720660606532976666) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 7453250308979743342630) (lf 13221798021)) (node (lf 1400875) (lf 1053944574500093996) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1035953266137808996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567638062) (lf 882780299124572168) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 1071978764487606328) (lf 14161240211)) (node (lf 105015642742935) (lf 8043618185729653817398) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712122612) (lf 765688907835981836) (lf 16712122612) (lf 16712122612))) (node (node (lf 48929945329673) (lf 136348770959472) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 1053944574903140410) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 882786896194338836) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 963853890657894424) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 8265123246295321624660) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273482311) (lf 134703731245130) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490004101) (lf 83572212203544) (lf 7453376409769309945894) (lf 13490004101)) (node (lf 164929764409380) (lf 1117021358502264876) (lf 164929764409380) (lf 164929764409380)) (node (lf 16040714443) (lf 1117021358905032810) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 918844284475113544) (lf 107759119564868) (lf 117110136283283)) (node (lf 1405189058262908952) (lf 8043744286519220420662) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 48934106603593) (lf 137998776074262) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735135) (lf 891789697939456012) (lf 8523735135) (lf 8523735135))) (node (node (lf 32437673631771) (lf 954846689523761176) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111478853827) (lf 8265105225299742343240) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708973774) (lf 138000118644778) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326241) (lf 720658409657204758) (lf 3326241) (lf 3326241))) (node (node (lf 123705863938201) (lf 1053925883205468184) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933703852041) (lf 8265123247394833252438) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 138004682096744) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 7453367395972985421850) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 8191264180520473935898) (lf 548869)) (node (lf 2617548835) (lf 1116978477548273692) (lf 2617548835) (lf 2617548835)) (node (lf 13490503876) (lf 9150566962934502342742) (lf 13490503876) (lf 13490503876)) (node (lf 66527500755045) (lf 630578719991365640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 900803497686532120) (lf 8781559997477323096102) (lf 352267)) (node (lf 4228243499) (lf 8264961099116549947444) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 1130485978969063432) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 981896878281670732) (lf 6980042832) (lf 117110136316053)) (node (lf 1414164371814629418) (lf 981884782781349942) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348761) (lf 1130525562327777302) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040497) (lf 76972793921548) (lf 1040497) (lf 1040497))) (node (node (lf 50031738707987) (lf 8412526029114077249560) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747322053) (lf 8265123239698251857992) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 134703462531128) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7453232285785140805654) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3490139) (lf 8191237162221244547104) (lf 1204363)) (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 1117010363788755030) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 693629113164054536) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 1116978477548142603) (lf 909820590197129258) (lf 253969)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1103503963624030216) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 7453160222693544607756) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546404981246148614) (lf 1008926172627337306) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548445) (lf 8043681238323460374586) (lf 1548445) (lf 1548445)) (node (lf 103972048137830297584074776) (lf 1130525562596212762) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 8781343814799604269076) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 7896044216647034552344) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 1103492972131467326) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 882787995705966614) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 90166933258276) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1053928082228723740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495237412451287052) (lf 8634103170363527299168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 882780298319167496) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 98965375549492) (lf 1071965570347876408) (lf 1543675923)) (node (lf 1499191) (lf 1026919679543509044) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1103490769752735756) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7305631306099873546252) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 1117018059967332363) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 8486484160886587736122) (lf 1597507) (lf 1597507)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 855765297222058004) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 8265096191712208519192) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393151171) (lf 9150639015030982262860) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727339044) (lf 138001997496390) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473723) (lf 720660608680460314) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3539315) (lf 91264834273318) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 112158642372652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1053967665586847844) (lf 5436465223) (lf 5436465223)) (node (lf 131407344877774) (lf 891787499989942280) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190542357) (lf 100064887291958) (lf 909831584239665214) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 837769594705231926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 1130512368053829652) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056429) (lf 76971183112204) (lf 2056429) (lf 2056429))) (node (node (lf 48932092846089) (lf 136347898544139) (lf 48932092846089) (lf 48932092846089)) (node (lf 46734412128323) (lf 8265060189303468556360) (lf 46734412128323) (lf 46734412128323)) (node (lf 69825364451415) (lf 137999850209318) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 81369766690836) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 981868290106933272) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 9150593983432754987092) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 134705073340496) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 855768595756941338) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 84669375381530) (lf 286739)) (node (lf 6644097059) (lf 9150395794262824747036) (lf 6644097059) (lf 6644097059)) (node (lf 13490503816) (lf 8634085150467459645526) (lf 13490503816) (lf 13490503816)) (node (lf 66527500755017) (lf 7453151213295266594824) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 1116976279800709144) (lf 909820588183715882) (lf 1400971)) (node (lf 7449600047) (lf 9150404814656219037748) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 666609716033650700) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 1117004867103031372) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399583387) (lf 1026920778115612726) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 1130493676758532122) (lf 53332287332425) (lf 53332287332425)) (node (lf 925793) (lf 5903633724897170210836) (lf 925793) (lf 925793))) (node (node (lf 85232590957989897410068490) (lf 810731504266543128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853765) (lf 9150593976835685220424) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332689952801) (lf 16442327096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8191120063133374562326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3342687) (lf 909815091565248544) (lf 1597587)) (node (lf 12148056227) (lf 954848891365916700) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478226456770) (lf 1008926170815397978) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407411765419) (lf 693629116385280008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 119856096297004) (lf 909831583300042808) (lf 647215)) (node (lf 31339638579237) (lf 8043744285419708792884) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1130534357481406472) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 693631312187310092) (lf 8121147479) (lf 8121147479))) (node (node (lf 118207768879251) (lf 119856096477274) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705591) (lf 8265060181606887161914) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 1130494776672829472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 9150422813661565763608) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630151012419) (lf 1117002667207360584) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789635) (lf 1130525565012131902) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 909809593470238742) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 7453376408669798318116) (lf 11074084997)) (node (lf 15503646887) (lf 85770363600924) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 8634112177562782056544) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 74772696727560) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 837769590141796359) (lf 111057654333496) (lf 10403094675)) (node (lf 34638307581975) (lf 1053941276368257076) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 137998105182220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147497) (lf 7453223273088327909388) (lf 8121147497) (lf 8121147497))) (node (node (lf 31337759301641) (lf 126452293746699) (lf 31337759301641) (lf 31337759301641)) (node (lf 97322144410151951708749891) (lf 981886981804605498) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853149) (lf 134701181108260) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 81369766494228) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 954846691403137048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 8043744303011894837332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 134703462809670) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 6272640667264605274138) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1071947978161717286) (lf 1122313)) (node (lf 102266058326154) (lf 1008926169741606956) (lf 102266058326154) (lf 102266058326154)) (node (lf 6375989323) (lf 1053968764158951526) (lf 6375989323) (lf 6375989323)) (node (lf 7584211049) (lf 74773770665992) (lf 7584211049) (lf 7584211049))) (node (node (lf 83417800140907063963435012) (lf 1053944576446644282) (lf 891820483728162884) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 8486421108292781178934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 1130534358286712852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007261) (lf 7231979437793722482700) (lf 2007261) (lf 2007261))) (node (node (lf 88520954912905) (lf 7379400274593406222360) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 105784551419033653416149022) (lf 1130511270018580522) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 1071938082557460500) (lf 3490077) (lf 3490077))) (node (node (lf 10625473221738958618640) (lf 8486529178191163850776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852101) (lf 9150611997831264501844) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 138004682096720) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 84668301377562) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7453232291282698944544) (lf 1138821)) (node (lf 15235063971) (lf 819740902544556060) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1026938370301657174) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 5903633718300100444168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 900805696709787676) (lf 7453340383171314171946) (lf 42334217805837)) (node (lf 3959873587) (lf 8633913994989921583156) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 8781316788803793485836) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 116557561593940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 9150620988537844842550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48933972287513) (lf 137999044509722) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 675621313871790100) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 8043600154838469885976) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311429) (lf 1026930673720262728) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709958095008) (lf 134705073340472) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244331) (lf 999881586957025302) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3391845) (lf 999887084515426336) (lf 872488965)) (node (lf 15369412773) (lf 9150593952646429409308) (lf 15369412773) (lf 15369412773)) (node (lf 8634058123378647646346) (lf 8634112174264247173210) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234301610) (lf 720650714149552136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13825556614) (lf 136347495268363) (lf 1071961172301299768) (lf 13825556614)) (node (lf 11363446580124630417428) (lf 8265123228703135580212) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 1130491476795719692) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7453178237092054122508) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 119856096591962) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11732696719070564040734) (lf 918836587021303866) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610379350171) (lf 1130507970812559392) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 7453223277486374420500) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 8265042148516679974936) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 9150566957436944203852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 1130512371275055172) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 999881586957287446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 90165859713060) (lf 13221601413)) (node (lf 1368201) (lf 1053942375476805676) (lf 1368201) (lf 1368201)) (node (lf 1062970472097464516) (lf 123153758945376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291535) (lf 855758702970912776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 963870385144250422) (lf 122052099637304) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 98964503134260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775720983) (lf 1130485979774369812) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 7010528436916257636364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31338296188949) (lf 128651317035015) (lf 31338296188949) (lf 31338296188949)) (node (lf 15235326147) (lf 8634112156672061128762) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 137999849816102) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7453340371076686266388) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 8265105198911463276568) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 963886876006727764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 138002265997386) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 8191102050933888303130) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 8781505954281794551846) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 1053968763756265516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449862223) (lf 1117019159881777254) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1071931485487693832) (lf 974931) (lf 974931))) (node (node (lf 117108257235091) (lf 1116994970222805003) (lf 107758045757508) (lf 117108257235091)) (node (lf 66524279119897) (lf 8265096208204882935862) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553853078) (lf 1130494776001740822) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1810621) (lf 882782498147827724) (lf 1810621) (lf 1810621))) (node (node (lf 87971199107208) (lf 9150287705672744402968) (lf 87971199107208) (lf 87971199107208)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195735) (lf 138000118448170) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 8191048005539336503318) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164884619280) (lf 1026904286380720152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 1117009263874408532) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 134705073422430) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 7453340374375221149722) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 87966836260896) (lf 1138823)) (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 9150621006130030886998) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 675614716265152520) (lf 1925227) (lf 1925227))) (node (node (lf 85771370446980) (lf 1008892087766876188) (lf 8781541985277836836906) (lf 85771370446980)) (node (lf 12148170915) (lf 8265042163909842763828) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 6272568601973985820684) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1008923973604081750) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548475) (lf 1053942376819408950) (lf 1548475) (lf 1548475)) (node (lf 66526963769369) (lf 1103492969715548186) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 819738702581776408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 1035937872975020104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 134706147213368) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 855766398478565398) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 7453232293481722200100) (lf 1409392645)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1053962168028708954) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 747672311913824264) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 954862086377865268) (lf 107759119401016) (lf 2214731785)) (node (lf 1098981675319574692) (lf 8486529193584326639668) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531272257522515988) (lf 134699570102284) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 6272613637970259607564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1117015860944044043) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 8265105217603160948794) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 1130525562998865952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 747678907909849108) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 9150485864056349065240) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 1026932872743518284) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 138001863475268) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 7010483408616565243930) (lf 3309881) (lf 3309881)))) (node (node (node (lf 73735) (lf 3359091) (lf 855775192826708006) (lf 73735)) (node (lf 32438747504683) (lf 954873077803057196) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 9150621013826612281444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 882780299661443080) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 1035927978913873974) (lf 130849266532408) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1130496974890811412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040052) (lf 765688909446594572) (lf 2040052) (lf 2040052))) (node (node (lf 48932092846101) (lf 8456634375) (lf 48932092846101) (lf 48932092846101)) (node (lf 14161633475) (lf 1053944575842664506) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 1130514568285077542) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 891794095985967124) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 9150548914451132366872) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 9150566961834990714964) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 138002266128458) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 765696604954247194) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490135177) (lf 810731505138958360) (lf 909818389563260966) (lf 13490135177)) (node (lf 164929764409356) (lf 128651317035052) (lf 164929764409356) (lf 164929764409356)) (node (lf 14966972615) (lf 136347898544240) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987))) (node (node (lf 99516339658901) (lf 1008916274136809479) (lf 108857557385286) (lf 99516339658901)) (node (lf 1405189058262892568) (lf 9150548930943806783542) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523735103) (lf 909804095912099852) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 1053925882802307096) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 8634040106774604464200) (lf 125907571876035) (lf 125907571876035)) (node (lf 123160269373654) (lf 1130534359763107882) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 9150638986443679940632) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 8412697199984778100822) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108012517094375590) (lf 5460866824533992112136) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178833) (lf 7453376403172240179226) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 909811794104107034) (lf 155655)) (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 110514207752328) (lf 981902374967394390) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 954846693215076376) (lf 91265371340838) (lf 614411)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1130488177992351752) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 1008918476045942860) (lf 122052770775128) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 9150593966940080570422) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882121) (lf 137998776467478) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040481) (lf 999876089399148556) (lf 1040481) (lf 1040481))) (node (node (lf 85231410240267290920763402) (lf 8633886957998994522136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840344261) (lf 981894678385999944) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 138001997414456) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 747680007421476886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3162463) (lf 7453376406470775062560) (lf 1335435)) (node (lf 10773132750418740527108) (lf 8265096193911231774748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509461699) (lf 8412724223781565628506) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900137643) (lf 7010456377123196321800) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385041) (lf 1116978478823964700) (lf 8781559999676346351658) (lf 385041)) (node (lf 12550824099) (lf 954862084565925940) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1130525561388253192) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 675616915288408076) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279848181766) (lf 1035947770123173978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058205) (lf 8486403096093294919738) (lf 12685058205) (lf 12685058205)) (node (lf 103972048137830297449857048) (lf 137999044902938) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 6272613642368306118676) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8043618169236979400728) (lf 15944730714125) (lf 15944730714125)) (node (lf 47833655337027) (lf 1053952272424058952) (lf 47833655337027) (lf 47833655337027)) (node (lf 106993846205060452603936802) (lf 1130514569895690302) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391797) (lf 882787996242837526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 1071946878650089508) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1026943867859796064) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 891787497708126216) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 1116991671687872523) (lf 111056043720760) (lf 1812111379)) (node (lf 34638441930791) (lf 8634112153373526245428) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 1130512367516958732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 7453205258689818394636) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 1117018061242564708) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 8634058113476532584506) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 1130514568150859812) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 891794094777892884) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 8412670144302153367576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173379) (lf 1117004865827897420) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 138001997561926) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506491) (lf 8191075029336124031002) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3252619) (lf 91265371144230) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 116555749425196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1117018059967430756) (lf 6376005711) (lf 6376005711)) (node (lf 16040935630) (lf 909801896888844296) (lf 16040935630) (lf 16040935630))) (node (node (lf 46732801155093) (lf 918836587893719098) (lf 8191264200311683235902) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 7822320307239519846454) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976533143) (lf 1130514567077117972) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 76971719983116) (lf 2056413) (lf 2056413))) (node (node (lf 88520954929301) (lf 136348771008632) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042021443) (lf 918844282663174216) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364418639) (lf 1130534359494672422) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375389) (lf 999880487445659668) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1008889886931681304) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 1008922873220038740) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 138003608223824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 882790193923817498) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 1071941381092343834) (lf 548883)) (node (lf 11208532131) (lf 810733703289798684) (lf 11208532131) (lf 11208532131)) (node (lf 13490487432) (lf 1008923971792142422) (lf 13490487432) (lf 13490487432)) (node (lf 66528037642341) (lf 666607517010395144) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1663115) (lf 83572212875288) (lf 93464394399786) (lf 1663115)) (node (lf 1466419) (lf 819754096684089396) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1130496974085505032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 666609716570521612) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 112159515197516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015911276699) (lf 9150611981338590085174) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 675621311724306452) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 7527091320773662916632) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571875973) (lf 1008916276150272072) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332287299617) (lf 16844980280) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 909809593067438102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8191264183819008819232) (lf 1597603)) (node (lf 15369281699) (lf 9150548916650155622428) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 720650710928326664) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 123154631229484) (lf 104459510726712) (lf 81605370723245044590002182)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1103463281961631756) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 1117012562409111563) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216705583) (lf 8486421110491804434490) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558297154224275482) (lf 1130496975696117792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 7822320290746845429784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687883331) (lf 954875278705459276) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 138001460822078) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 909809594007109654) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 909817290051633188) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1116978477951549468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 1035951068054077536) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 74773770469384) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 1071967769371164728) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9150639001836842729524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 1130525561656688652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121032793) (lf 747674507715854348) (lf 8121032793) (lf 8121032793))) (node (node (lf 48929945346057) (lf 128652189499498) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 8634085135074296856634) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 999880487445397524) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 9150539907251877609496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 8265105231896812109908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260036) (lf 138001997692998) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 747682204297248794) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 7453340380972290916390) (lf 9739988966106397196292)) (node (lf 128654337392778) (lf 1117015860944044076) (lf 128654337392778) (lf 128654337392778)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 999873890375893000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980732527781374738436) (lf 1053944574500093963) (lf 891820484265033796) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 918834387058524214) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 1130488178931875862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007229) (lf 7453340366678639755276) (lf 2007229) (lf 2007229))) (node (node (lf 720660063086346376) (lf 7822122132363240767512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 1130512369530224682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 693636809745448982) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 8634103130781108699160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874309) (lf 1035944470044786772) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 138003608223832) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408201) (lf 999883785980280858) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 7453250305681208459296) (lf 1204357)) (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 9150611998930776129622) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282160193960349040712) (lf 6124994647185017716744) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 8781505956480817807402) (lf 80999653353768227677749252)) (node (lf 3959840787) (lf 837768495193604148) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 1103489669972656136) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 5682272791614206427148) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 1117009263874179083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150619963546) (lf 1035927978309894198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 1130507970409906202) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 6272586620770541846548) (lf 3260675) (lf 3260675))) (node (node (lf 837755303000948874) (lf 8264961083723387158552) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377182341) (lf 9150611991234194735176) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101313184) (lf 138003608223800) (lf 15101313184) (lf 15101313184)) (node (lf 3260715) (lf 82470351863830) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 87967910264864) (lf 1409359877)) (node (lf 15369281669) (lf 1008892086894460956) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 1035947768579670106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224435015574619766954) (lf 747672308692598792) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1140957193) (lf 136348770959404) (lf 909834881834975288) (lf 1140957193)) (node (lf 1387137825643986964) (lf 981883683269722164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 693631314334793740) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1053965467436007520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251522628260181950494) (lf 7896161328929044070458) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066955) (lf 1130512368859136032) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 738671708655091732) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682651) (lf 8412616101106624823320) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217821735768159698950) (lf 981896877409255500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 134703328395332) (lf 15772442819) (lf 15772442819)) (node (lf 3178809) (lf 82470352125974) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 765703199876530214) (lf 11074183301)) (node (lf 1351817) (lf 100063074762796) (lf 1351817) (lf 1351817)) (node (lf 990904631520952460) (lf 1117015861346893920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361578709332567834702) (lf 7305793433487435923464) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 6980042808) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1116991672091082804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 1130488178797658132) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 7231889365801174908940) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48930482233365) (lf 128652189614186) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624729795) (lf 1035930176393625658) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 1130507971215212582) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 855765298966937620) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 8486466127796380549144) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 9150548947436481200212) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 1103503968053215306) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457347) (lf 765696602806763546) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9740205143287027277830) (lf 3383707) (lf 7453367402570055188518) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1117019159478976556) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1117021358502314090) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 1116994971498381370) (lf 107759119499332) (lf 99516339626131)) (node (lf 1405154423445291032) (lf 954863184077553718) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798001593970114710) (lf 1130496975025029142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1126034063100707004) (lf 882782499758440460) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 87971199090824) (lf 702645113209454616) (lf 87971199090824) (lf 87971199090824)) (node (lf 97926681115943860034904068) (lf 954873080621727816) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195727) (lf 138000118513706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 720658407509721110) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164750401552) (lf 1035911484695953432) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729259970569) (lf 116556689178708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 138003608305758) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 855768597501820954) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 87967910002720) (lf 1204359)) (node (lf 1351717) (lf 900805695837372444) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1035945570495938646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 675614716802023432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918820095354028164) (lf 1053928084040663068) (lf 909820588586516522) (lf 918820095354028164)) (node (lf 12148170899) (lf 9150485879449511854132) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 134699301863432) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 675616913677795340) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832446984211) (lf 1053959969877868630) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107381) (lf 1116992771199991862) (lf 12685107381) (lf 12685107381)) (node (lf 66526426767385) (lf 1130514567479771162) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 9150404799263056248856) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 138004682096696) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8191210135125922136086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 7453250307880231714852) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 8634112140179386712092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1117012562409291866) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7453250292487068925960) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 981883684142137396) (lf 909835981346619448) (lf 5435957257)) (node (lf 1098981675319574676) (lf 8634103146174271488052) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1531270608053633044) (lf 137998104985612) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 720652909951582220) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 1117015862219309152) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564833) (lf 8634040099078023069754) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 1130534359092019232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 765693304271880212) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 900803496814116888) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393167559) (lf 9150611993433217990732) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139264581) (lf 1130534361507938372) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 7231844337501482516506) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3391859) (lf 882796790993584166) (lf 188423)) (node (lf 58827026571307) (lf 1117002666804314156) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097415308) (lf 1035953267077333092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361574202983892762670) (lf 882780300735184904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1053942377691824182) (lf 7453367415764194721854) (lf 1220629)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 134700106973204) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056427) (lf 855760899175546892) (lf 2056427) (lf 2056427))) (node (node (lf 31338296188937) (lf 8456634379) (lf 31338296188937) (lf 31338296188937)) (node (lf 15235375299) (lf 1116994970223247418) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701915) (lf 137999850012710) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 891794097059708948) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 963853891597418520) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 981901275455766612) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 1130534361910591562) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260741) (lf 8191120065332397817882) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900803497552822404) (lf 819738704125280280) (lf 909818390100131878) (lf 900803497552822404)) (node (lf 1351104630041640972) (lf 136347495825452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 6124985642184786214924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525703317) (lf 1008916277022687304) (lf 108858631127110) (lf 117108525703317)) (node (lf 1531963) (lf 963870384271835190) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 1130512368188047382) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523604031) (lf 909804096448970764) (lf 8523604031) (lf 8523604031))) (node (node (lf 32437673615379) (lf 1116976278525018136) (lf 32437673615379) (lf 32437673615379)) (node (lf 117111747289283) (lf 963880278936961096) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269373646) (lf 134702925594680) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227941) (lf 720658410730946582) (lf 3227941) (lf 3227941))) (node (node (lf 15100813465) (lf 1116976278525575192) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745161) (lf 8486484176279750525014) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 5534653800828964536328) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 8191246166121964421146) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p36993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba41268acd0cc62b1c93ac649230d49ce0a3814119b2475c65852718e8e21cc391526f9a22187c68f511da23a321a936c0c9249149ae2fe866aa4d30d2c0095267819a45fa932d26524ce32c40d18cb2a4cf06a40d28cd6a4cb336468581a71969498e69c81d51a0148ee91d8cef03a633c28f6cd2f03a60754688919719ed19568f68654a4c3048406480c519ad1956030873f0f1602bc32a8246a34b02bc8d287928f2321c43c8525f8dc21b7c6b991451add497610485e5048d496e0309199048a17946b75259815e47c48cc525790ce1e2292accf719ba323c929c141024149463ba924f90ce1c92926c61f1ab9492e37086df08de11cc6ae91451ab1492602f80af23e604a2923c8770f7d49160a78dd4a4870fa46ea52418dc21b7c91fd1451b8948f61028240a47707540ed8d0a9337050c4cd513d809644f258cc6df163a2c643248b10a47335742f28dc0a46f21cc3974dcf8bca177c6e752358dc21b7c6878d1f0bca451468d5233a44244b26b2c5dd1ac948c66e292051bcd1bee37d8c3ca45f014c04e522d810a0184104920d04ce1e1c915c8730f2547c68f88788a4530184906520588fa4812913c3e91aed489604480490139488e37186df16b2191c5aa522180ce1ba4373922100fe05ac0b481caa4431ba4373921f8092012c0e7521d87c235da388c03523d201cc120872100221c443f183b2a41711bc2398dc08e374874906878d23d21c6c64e87eb2415487637186e10dbe343c6ae861f06962d5461a83b303061c763f680af0e3a1d0a8f4c7850f1a1c4438d87210fd647a238ac71524371cf40575219815e1ce439e87110e2a1c843f391e9a3d201ca90bc0af07661cf490ac8670fcd484e3c6882b0fd5484603080631ab1483e1018274a41b0824120520b86960eca904c34b09b20eda902c6e12409481e0158274a40b139c2c151978116465a901d1451b9548063a98120a3ff03248f751fd80de47ee0008120a3f31b8c36f8ae314ae098458c51f7a3e602ba8f7d1ef015d47d64338752a3e71d4c8f8c8670e7947be39f91eda27204828f5d1eb1a4a078c67751eb83b6077c68251e9800a0eca8f3c083010a34428c8c089037a46428f2c05f055e050c17b81210f6e478e438874ea3c3017c01c80bd028e01bc0579195a32a1c828efc8550ec147762768134a3b7118405a51b5a36a1e128ecc1db0241475e0da91c6a3ab21c43c251d390e61d728c3c33f230d472643887e2a3571d748d2c8730e75461e69f91a52392461a8d2cd3f1b3e058c6f9519d815e46943a05187a35e35f48c5918705b6359c1418209058a34fc8ce91ab00c208fc8e8c1ed0f0a21c43b851cf816a11848e6c1ed239702bc8ca8770a30f462c1628d3f233a367c34b868b1a12017c0a482e9230e04843a787110ee247240f680bd04aa32b28e4c1a1238e464c69451c78dc61b848e2c08b0335464e8c981a50112334a8e1c6970d16019c03491c185d2462a8dfc7110e4201ba8dec0cb026546ee3aa88550f1546e6090806f236f1d3c8dac8710e4146ce3b991b190e61d1a8d7c6e30dbe46b60468270a35734fc0608deca30f030c0649186a267023c89951a988fa02d28d3c7570412469611f91a38e361e328d0c78d015e1c6c3a051978dc61b848cb519f8dc61b7c138519d8dc61b840e981d51a5234248cdc08b232d4666104823ea32f034c0cf519590e21ce28c9c1a1034606946768cd32323014404e518f8dc21b7c238846d231b37448a28ddea3171b8c19d51898d261a2c12685f8a30f45fc694518595061c1453f51838dce1a54341838b098d460611a8bc0a2ff1b8c370917d8116067a8bdc47d0b0545e623e8590a2ef1b1c09782a305cd1ed635283850aaa131a38fc71f0f6945d609782e8a2e705f40d547a790ea1e9a8b7c6a722dd45c635b83ab09b545be14c82be8d831b048b14213842600c23d8c8770f6145b635284a50aae03fc264516b893212f28b4c11d05a11da63b4880d90da2032410c82110ee1d9a8b3c6f10b31459643b8820a2c71a8436c516183fa16628afc4db22bb202440ac8771029456e3718315062e0a9c13745bb8b761a7a8acc2b30ed21ea643687a88b7700ac01685baa2331a4c3429118a2af1a8c2e786f1098d455627d9153892e12ea8a8c017005a0e6a8a7c319229b0234108826ea2970844136514989ce138406e51478576033c087512186ae44828a2c08f08ee0d5c21b4bc18d4e0c8c15e4bbd82ce032c0874bbb97762ef4301860f17852ef65e3860517812eee5df8bbd0c122eea8a1d1431cd60f8c7315143a28239b41f38e6086331b8c18c47c990e21f228a0c3f907c2399289fc06b079e1b0c1e6513d80ca05b403f513b8fd244e642a8754a26f0c7c14d82bc842b02c405980308427084c10a869e89df1b0c277806b08ee0f3a89ac06b08ee0f32899c479086d44c624080b4a25f1a3434c84f0a25b05ac100482790e2209a895c1672253032c088445f8aa2117a36ec6a10db9449e36f86e316b9449624791238fc621c43fe5121811e11dc21744f589ea1a3c277511f8dce166288ecc9d0a56329a11cc239046200c2271c4e302e1446e34a868722330c9488bc5590ded445610b826c906b21d441a51138aa21bda888c69d0d1e0934174510f81b60662886c4a9095600c25dcc49d0a591236244848d1771) (ReplayFast.packedGroup 6 0x34b465c80bd03da00d45a7877696a71c0c63442798d261a2c36f8278969f01c442a87269637493c3984ad181920482566c55d1895282636f86e314112afe8cb926702dd1f0643a87c0952b017405e81d503da048453ed1f50ee929e642a879683371ba404586e10dc6066c373917f019a0744048919724e633540a98cf094eb13442be8d248f33201c3e987368e6b1e64415873494e302249174a5b83fe166252ac70315a1282610b8274935334143808d0892fb02bc8ca807092ab1d0405748ef9a2e465c67e48eb99f6465c68a480b90ea202a3dbc29305651de614983068e8f018436f86e3233208fc9078d10837306e434b868b0dbe1de43db8747232e462c174824d14f2198c93a8a748e8f06e43bc86e3067606e43db87790d061a2c36f91af14f234443a3824d0db6349c53a860914f51d1e36f8d0f050648b42ec87468f7f198c8c347b78dbe29f23bcc7b71a2e1de434186970d261a2c37286df14fa0cb452a8a7905ca09441268d270ba229d43018a708f6f465c04587790dd21b8434b868b0dbe1b8c173834314fa2954196819f033633f46c080cd03f2338c0a1897c8ef31b7c3718a5a84f317e42fe81e988fe199a0dcc6970d161b7c37181b9224e09e40f4919723160ba41268b5b16aa1d1e331927483d309e48d786e30dbe06e447788eb1a2207a46878283041209a419d8795058a0c264338789233107a637486830d2e1a4c37286df0dc6094468682bd0ba207a454a4279837209e468b86df0dc623c437486830d2e09c468883091412343415e8277152a335c65943098dbe1b8c47882711a221a5c3458ae1163a2afa13cc6df0dc61a5c345919705ce2b8447688f10dc22d1c89386e90dce1a0c372834316b6067c0cd91d7016a03340fe81f9057e2d3c4d48a950abe0bbc6cb847908b6363c2458b3083d308945a941b98dd21a0c34b868b03721efc43b879b0f4a07a48e18309232e462c93382e9057e022c37086e3033606848c5824d24ce465c37486e70d061a4c37286df067e094412a81d10ba2198c04891870e8e2b3413c822518b219246304279852633cc13c82b1056e34ac645805f03aa021412e8143017a473a3a3c6df15a231941128280861307a468a8309067e348c68543098dbe1de41848955235e344412e8d150e8e343c8cc878510e21edc17d8a898e1231e23a3c6e90d061a5c34986e50dbe09443a38d0c8ef307a48d78d1104ba34548f391c306122a2413b8cb3067e02246858b1b19de48ec02f877910561e348cc8d0f04aa321c8ed91e08ef3345419f8d0b19de052402f923b01121d5c3bc926100a202740d0870703e12c6e8d78d110dc60cec16d8d0f00c246643c288710f6e2c6c691c1631a452c6e38182fa951307a48d78d1104ba345418481b90f7e21dc3d286e31a1a2a2419d82db1a1e01848cc878d10561ca419f82571a16321c0af80bd24ee01bc1498037056d2a2634b868b0dc60cec4cdc25105d10a5e14982b083d30c2414b8d17133607a46b54309852e0b14184919723162a2467e4ac7859636024cdc08b0dbe1b8c4cd4a89858a462c04586e90dbe1b8c6c082cb0686355c12891d704e2351466082771ad50c2616282970dc60cec68b429786120a5a4cdc273005645fa14bc29706521ba437086970d161b7c37188050116465c1738343033e066c13880cd03f233dc6b4899b19b906e60dc8329052e0c2c14a8293100a465c04586e90d061b8434b868b0dbe1b8c1738a89057e03340cf48058dbe1b8c8d68d10852f0ca414b8805157e1a0c34b868b0dbe345412882e50db6349c58d86d51a452afe37486830d2e1a4c34586e50dbe343413b8cb3057a47e4172824d0db6349c2e88cd7157e2b1c3028ace99af34543748cd6a3f3345437486df1512335e1a182af2322335a3a3c2bd0e8d2c7612882e4900b0a5c19688051413345412882c71a1d201634186970d261b9436f8d0d17821d1e56882250ba2319214bc29706130cb436f86830d1631e436d870918f50a5e19481e9a32e07a434b868b05ce1c148fc41e98d2e1a2c36f82e7163906e637486830d2e1b7c1838309052e0a54149825d03722b4415f82bd24ce345c12b9277190d06e63a381b9159a321c40281e9196609dc12b8d0c900b0cfc37486e70d061a5c36f880503960afc91292651411201637486830d2e1a2c36f86e30676095412b82e9057a05a44c341e981120124050843900ca0214371813d00fe0f5c93e8cef067602d416d84611a1e348403091990f1a20ac3a0880503d249fe19f8d0a83d3030405781e9091d49f693e8cd72322342c0a58d22a4fb050c68a41b99a2e32548cb8cfd24f2330491281b9036a338c69a813f232e33f491281b51a6a07540dc8ce300be04843a7875510e221543a2878b24fa46640218d5704a6351293cc27704ae35123a3c6e10dc649e468b808b232e33f493f8d35033e475c0668cc119c602dc0a08746a4ff465c67e80bd028e1d1e93d805d00de1c84391887110e61e143a391991aae49f4660827704a2351293ec08b0dc21b8c0dc8ce301da06840cd41b981161b8437181b8a4f7022c37086e3006a00dc6608ce3037303340dc819ca4f32b3493bc05d1a2a0cfc68580bd02be0bdc3de87bb10562154394878b00de466401c8d0f04a23432566d19724ce1ba434186970d161b7c371833b057e)) (q (ReplayFast.packedGroup 6 0x4bbe16d92c51b1603240a68120a5cb01748cc52e38a56377c6e983010e021b8c5b0866f1bb90cce18081df050e1c0419952b3816602c400e852b1bbe463c0ef808300ba1b7c3718a0904ea3574015820304220a2c6a380af00721ce439e887110ce1c843c4806f047e04f4162813306764b141668da6803b007423d9282803b1b7c00e86668303118c02e834b03014aa602e818187ca0eca00ec01d1bb2379c058847f1b960d2c1f292b31b5a06046bc92a925c3074c97c52a98dc60cec1f2801d1bb20d2c231805d0dbe4aa41628dd908c602fc041805d0fce1fa443388550e7a1d5405782831ac60cfc16d8d3d25264b120c0c6e306760b146f380bf0106017436f8a0904ea358c10182111a9600e4039872110e21c3c009818125e14ace00e847f1b960f941a580b108c602fc041805d0dbe07746de8d79050a02bc39e88670fce4aa61d9928f8bb2198a6dec05d0dbe1b8c50482751ac6084414492b31a952cf61f583df1b79008e047929e803b1b7c333801d00464a3c29581df01061b9c34586e30d2a11fc23d8dc11b4e4bcc27b92c5255213642af8b3d067e1652947c52b0dbe199c36f86e3016211ec664c2711ae5008e37086df0046023c972402380460a14970852b03be0074041805d0dbe4b146e980c9017e119c05787390e7621c443987210ffa1d743c981870cce374c05f80b108fe37041f2928f19920992011c52b03be020c37086df24d24b8c047847b004610da970c067003a4b8c14292e10dbe199c041852b1ba602fc0ef805d08ce02bc39e88670fce1cec43987930eba1ce443887fd0e42019c058847f1b820f9494782651992061c061800f00020ec403892e989a204f409a528f80ba4a3a664c1a10dce1b94664809d0146015422a4cc99ba6119c37386e50dc6116c6648095166a157c24752e38a56077c041926925d64b8c92f52698dbe1b8c6e98d7308ce0234504827525b6080c974401d830605f40c292ef003a341437192691b5a0cec1628a9525f30cfc69e401d8dbe007404786e125cb11ec94fc437004602d200ec01d0a564bbc0c2817d0dc64b146d3833b058a2a5419f8d38803b14ac37086df0dc60c049728021003a008c0598275253d4bbe0c281830dc6019c97792691b5a0cec16d8d6325ef1b8c19d82c500ba379c05f92f125c23762978cde70106118c8d792f11af149a604186df0dc60c046bc808d14124bac13a8d631bb2080c10882891a9600e46f3805d0dbe02fc23191a1015e176439d866b10e611fc38992691b954bbe03392e50a56060c04192ef25c24bce6e9846725e54bbe29592eea5eb11ec33352f380ba1b8c6d38dd3017e0cec16282db1aba4bc61419258a5df019c97092ed8dbe1b8c8d68d72a5cb14ac0c180830dbe1b8c18092e525720234504827504064ba4975c6e3011a1b7c13a802f0dc211ec21b52e980ba1b7c6e08dd31aba11fc05f8467051219ac973c5d923414b96180818325c711c4295808325c24b6e02e86df0dc635cc6e9808d141202fc96d52e1811e4b7e23d80b4a5bb09d46ba52db84ea0f946ae82110512351c959c0af00724aca96cd20f1b894b5e6fc84d91a114b5634a868b074a13dc3708d6b19ee35e46be84d90e02301a969cdad25a31bec6d352cf86020632966ccfd1a024a6495252cb8e7e21544148d6b1a5e35e46be8701259315bc2c48d76a58f1d0c057529b86021b7c371929aa58b34142958d00a58737e4295918ca58334242378d00a57b335c6b7920f25794afe95f8285050e368c9078db0a57f335c6b58d6f241e47f295ed25f08de35f2950d1fd2541463637086df23194aee37086df1b4636b48a2852b1b4d4ae692f852b1af14a866b582871b61368621b92a106a236824d4d1e70dc21b8c95c8b4d031a03244d452b9a3160c0467b8d790e0213642b952b78e020cda95ac0af25671ce4438872100e54ac669781a319b94abe21c848ea55b050409152a380ba4a8a955c05d006601ca954c6950ab61a2c1d284f70dc21b8c5a68b410a56136468052a7837249bc69452a58c3e107a8fec28523f94a8e05792a18e7221c4390805d00760f7c039529f886e35ca94ed24f10014a6e30f86fd16b9483e36f920ea5330a14180800f0022063420b8268a433017490c5297a28a376294ac4d9249148060a380c910ce480254ac14715294a4e0a38ad0a417482c6e8846b1bbd4a4639c80aea51f000c039528da51a0a2c1468d56a51b359c1448db0a407480c6ec48758e4221d2945c6e11ad635cc380852b18714a2630f8b46a343468412046fb8c3e1bea943c82b0f1a0902942c61f1ad521d61e783d700e5217e43a885f0cfd4a0e36f8666a4e70174939528186020cc293ec5990af949de02e8076a4eb13442c2857ca4e700e403752659afa33546a751ab80ba46aa930c58d09b22cf2907c5f30cd547f61468d7ca3f3163424951b980ba47e4415878d047e003400191b8a3f30174394875723f9463e23a918ea3c347c412251bf90aa1f32695cd2f19aa34aa8d5d1bf0e71465606481db010a0c04166818715a247d43af518ba31634a266ac21119a9462e1808d7c8ec7077404187628fbb219c3ee47ed8fa61fb2893c089233d1d8e19881870f9e20ac3b14d238e7602ba679c301015e46ac0c34cd7811a282266ac6df0dc609ce046827298cb49440f64b4f80ba) (q (ReplayFast.packedGroup 6 0x374a98dd315051a077400e808300ba1b84057873d10ce1f9c3a9931b19ae35cc97f8d6f240a11f467b858301921344091814f1aed489e02e86e10b06134491383b0a5ff335c6ba92ff03014c6e98a801d235e499298cc05d0dc23564902847d19ea160c06484d10246053c6b0530f80ba4c3a932c28d0106077402e80af0e7a219c3f386e11ae6354498b8d6f240a11f49328cf6a62f17940c08d74a62b007498a91af1af949962c180c9059a13449244a0987d237ca010c73d10ce1e2439c88710e4235f40468a091ace0ca4946805d0dbe1b8c932820524e609d411f813d004200ac16282cd0266342298ac6df26271204333530b859a46e2970c46b08ca374a957c6e10902160c26881dd01061a4c34586df0cd617f40359205016a02346b98d511aea33dc1448463066703240f9c2cd2491007637086df003a07cc19991451b964c2c95792b31b5a4b846cbcdf9050e11cc041805d0dc602bc39e88670ea64c4c6b1833b067e365c16282db1a7a34140af8ad0a6270a1c239808300ba0824987c5e523414ace957808303ba0c0495953038c9e2d6a959c6df0dc245149598df91b9611cc143805d015e1ce4438873d10ce1f9c39d88730f261ff46f39303255217746fb5303850e023c37086df068a004421a826908724c0c3238490a61707cc971d1af1af14ace36f86e1228a372c1f28de6866707cc19992af817e379a8f5cd631bf21a4c34586df0dc6372c5acc60116a317945aa4333803a07cc6fc8dd908de020c0bc805d0dc60ccc6d691af1af20a1c5a88d6306760cfc6cb82c505b634f40af91eb23fe4b125a8c01d03e637e48d78d79050e1c56041805d0dc60cfc19d8d3d058a074c92c4333803a07cc6fc833319ae4a6c6bc433784d200340c34333803a07cc6fc846f0106077402e828d015e1cec43987931ac646bc6bc861f0602082413441f3803a0ccc38a8b59066e4c4400e918f0106077c38a833316b20cdc6d8828700ba02bc39e88670ea61f9c39c88710ffa1dc437181f316a236a419d92fd058a0b6c6a7cd8f02be2b446814b518dbe1b848a286e70dc64c3c5ae8b51167f023c02e86e10dbe0f943e68645167d1f361f2808f00ba1b8436f87cc83e7020c0ef828700ba02bc39c88710ee205f40f98da925fa4c2c6c741f380ba02bc39c88710ee21b7c370914503e60174057873910e21ff439e88670fce023c37086df07ca19c459fc4930922157421c83b1068a10d219bc1df01060c0436f86e1228a0cdc05f8ded0e022cfc05f86df0dc245146e285dd1bd52cfe349868b0dc64aca19bc285066d1f3695483b5068a15749578434866f1b7c3709145066e1c049714337a31e0174057873f10aa1f3439e88670fce1ce443887fd0e4201a436f86e1228a37446f68b3f07ca0cdc16292ef0bb2093c1078d4f007201ca977c3e524312d669778b59262302f405f93079b524bf619f8d3a96b300748c7808303be1c549778db1050e0174057873d10ce1e243f3873910e21ff43b8868b0dbe1b8419991450d26180437386e3260e4c3c97e8b5916ba19149888b519b460cfc69b859516a14c461f285e523f2355c19f8d2ca5fb020c0ef828700ba02bc39c88710ee205f497e930ca61f1b7c37091450abe2cfc6d1833f1a6e07d40af8d86a60f4c1c6e252fd8e7221c43b892fd03e7368c0f9833f0b1a34da986cd57067e34b46aa930b82be07b297ec7411056215c14385e525f94c26162833aa60f0a1c02e86e31abe36a410485e506760b1412341f39b460cfc0f98d36a5df0074199871503be020c18092ef0e021b8c36f8b5d0d161b848a286930c022d643228b60a5df4bbc05f8deca5df359c142868b0dbe1b848a286930c02463c02e80af0e721cf443888670ffa1f9c36f86e1228a37448c792ef1bda2cfe02e83e5167d4bbe3718b591683178c6fd4b3f811e1b8436f85650abe0ec42478345087210d238ac6df0dc20ccc8a2801d231e077c041868b0dc61a549778db10e2a335c95c8d6b06764bec16282db067e33dc27b8d2f0192136454a924902fa2cfc3298b408e2b1c54199808f233d4c1636f86470c92488c0be8a3e9b63461c6d84715a5de1b7c3708333228a00748c781df010601746be8d511ad60a2c97d87150f120a2c371833b058a496a977c01d25f64bbc66b930125714c0e36f86e1228a4b8a980ccd71aea463c04181df00ba47f405787411056215c6be870125fa4bfe2ee8d7aa5fb19c432e52fb816e02fc979cd75224e3332977c01d0dbe0ccc04786e325de09c497952f98bca4862979c701003a463c04181df06524a3402e80af0e8220ac42b92b91aa2179432e86711ae94bbe04786df0dc609c46be52e58bba3772971c6df0dc62d74349868b16c21914959c5f716b123e66ef86930d161b8c300923916b10cce2958dd3017e00746ef918f03be020c02e86e3256621d46b98287015e1cf439f886710aa1d4c3c487cd066601a447c8da706760b1497748f99bbe1b8c180870111f202d26a3cdd30dce1b8c2ca8d3916a316345a84333850e1b8c6ae83331b4e0cec16292e490eb017436f86e3011a282413a8d5d004200bc10182110516351c05780390e72468443885d910ea48e2959c52b1ba602fc00e8ddf231e077c041805d0dc6120c1d292b31ae60a1c057873d10ce1d4c3c492e325760cec16292e51aba) (ReplayFast.packedGroup 6 0x160c26888ed01061b8c23292831b6219346d38d73067e0cec1438d39058a0b6c0e9926d1a011936476805d030a0074370858309a215fc2c2842d07ca4a0c6d8846501061b7c371834b07621f8c3f3887110ce1ff439e8493091e104c32680af030623c4970464d8dbe19344ab92e0885b0e940c288ed003a020c02e926b1b6211cc2168b31164e1f9c433873d015e074c9834b5b867e36a2593c473074a1b842c184d100ba2c9c1a2834b16ae48e492183b496af1b8436f8b35811e10da598c28b1abd2c9e23986e10b06134402e83b1076e0fa42f28d60885b23b41d2818524d636c423986e1003a15fc2c2858309a2020c02e83e5164e10b459885e516ae355c143833f015e074c6964b3180ba061400e86e10b0613442bf858511da0e949358db107ca2c9c21684730d161a4c3008083076a2cd43f1818302fa21c4057877116612d5e1d286e10dbe1b8c91c85e5011e10dc6a8802f04e92cd62399223076a448c249442d88e60e9437086df0e721cf443888670ffa1f9c24783b1076a10e41a2842d24712c9e1f288ed074a06149358db108e61a2c34986010dc200742bf85850b061344041805d06960ec43f187e710e2219c3b887fd0e7a124c2478413164e060c0be80af16630a2c9864b278dbe1b8c5ae8649165d061637188ed003a11f40c28da306760b142408db108c2020c02e833f1a6e361c0e9815f164e335c16d8d6f166233fa593c01d08fa06144768da3067e34dc0e986e306760b142408db108c2020c02e8d59051646bc05791f124b5061637188ed003a06146d4833b058a12046d884610106017419f8d3b1b1e074c0af8b2719ae0b6c6ba8d0316630a1c8ff4b27830a00744768da9067e34ec0e984811b621184041805d1abe0a2c2f291af234208246ba471b965e2cd45ae418591da00742408db1164e0a1c23c8461010605e402e86e30e3606146d3833b067e0b6c1628d8b247634040a691fe830b0614476801d090236c4593847d0dbe1b8c30f8b5d16622d5459ac64916b52cc6349868b0bed061638d801d08f223b4371817d030a2cc46d3833b067e0b1416d8d39152a3402598c461010623b400e84811b622c9c143805d030602bc39e88670fce1ce443887fd07ca1b841a583b109a215f42c2867109251c6e476801d090236c4593828707ca11e423e8461010605e402e806d0d261a2c3008b31166a48e438d4b35803a1204345847d0d2618044768db10dbe1b8c30f8b550bca3592598c8ed003a12046d88b27050e11e4230808300ba1b8c0c1817d015e1ce439e887110ce1dc43f38789261a08242f28181048e4c246d34b2f8dc6488c5ab4b27803a11e423080b111da01743718b2719ae35cc6b5834b06760cfc16282db1a5e47b46b48cf7029a032454a812103420694958874f0eaa32ec028887110aa027c3fe87e90872489a593c8ed003a12046d8847908fa1184058808300ba1a4c3458601164e2cc45979241224e35ac6a8833f05164c5c8f6871c965f1b9c3728091087a116c5974b318dbe1b8c6644b2f8dbe1b8c5988b350c9e2cba593c8ed003a12046d88461016602c4041805d030605f4593872f2482449c6b58d51067e0a2c69791cf02be35a2920d1af19752c9e00e847925d91cbe01a834b087a0264398872f10ce21cc3f387ff244d23b600e88ed016e02fc9798301199a02245938b3d25c2490459e83290ab61a5c34586df0dc637146e99231263e357c03582ed059a4aac570861f1bd92cf623e8dc4964f23b405b80bf199a0224979830100da1b84349868b0dbe1b8c1d2924525c249ac94f8ded0c0210cc6af844b0bca2cf42038b26a5c301a405a5245803a11e4922529f874a49ac5accdd31bda187c5ac526b8d261a2c36f926aa48b23b405f80b7003a49d46e98ccd224e4a6c6ba4b59874a1a4c34586df0dc62d646af48ed803a23b423c8d6c9bab0fc42474d6d811e1b8436f929e91db35b40ee801d248a118497088ed1b8248146808dd5029e4c2c9078ddf08d2374a985cd01050a4c2c6ae48ed803a35b492292e108c20c042378463082a23b496c8deca63b1dc40fa48ed8dbe1b8c47888ed08c20ca434b868b2556482c98e8d67240a0b341768ae0a5571a4c34586df0cd646a42fe52459ada0a140ee801d0106017437080af0e7a219c3a992ab26464a6c6e0920508fa34042c180c909a249140915323a55635b4142808303ba0174057873d10ce1d4c00e92e525064c8637092e50b06134402e931d0192048c0a78df2a63f48c4681531d9ba24814684433383ba020c19952e588fa12046e852ab9ada0a14955929b1ba60f9404181dd00ba02bc39e88670fce1ce4438872126364b94954531b80ba001403952ab803a1b7c95593131bbd4aae6b682850106077402e80af0e7a219c3f3873b10e61e4c3ae873910e21ff43908301003a1b8436f86e325324c541f29227076210e4209843d09a24aac478858309020284669531580ba1b8436f92750b0613441d883b707d217643358df2a4eb12046f6522780ba1b841f283b124ea123a6b6c01d262a10446b6922725d64c6c8c6846924814c6e23984651bd9489e208925f08ca35d26b6c6e108f2023c36f8437005e1b8c13a86e108f215fc2c2808f0dbe10dc1a88345086610e4208925f1ada489c1ef87e310e21ff42478d74a62b4c5498d846908de)))) (q (q (ReplayFast.packedGroup 6 0x123c21c88751b8210ce047843290eb0074041931b087a4a9466391271add1bee02e83e5135110b637086df0dc649ac035914523524abc18088e8875f0774011801d0106017423e848108f24a3405787390e761cf4438887310ce1ff43f987e7075e35646ae8d670696341c91343af8106077402e80af0e7621cc3f9847908fa02c400e86df0dc61bec1f292e51b820ebc20e861f08591bee04181dd00ba02bc39d88730fe61ce443887210d161204349847d0c0211e4059801d0df637041d7931b08311bee04181dd00ba02bc39e88670fce1cec439875d0e7221c4390801d0dc21b8c37d8301031a2d14061800f000203242f283b100e24ba468446fb8106077402e80af25f20082011c01d0106017437086df00461bec8cf88751b5a355c6d181df00d645146d39283251a36c405787390e7621c443987210fe636f41a2801126360f5c94f519f8dc21b7c2338463240521d637d8023003a1b84941928d1b6a01ac43a8d631ace37ce3808bb7926a02d243ac6df0dc2451404181dd00ba02bc39d88730fe60074371887507f64aac5db8301169a467c6f94bb78e7e2154414873b10e61fcc0ee801d01062edc01052ab87ae01ac04181dd00ba0d14008929fa5ce0f3a43ac73b10e61d7439c88710e42077400e808300ba4a7c43a9245860206340008072a33f4a9498348758dbe1b848a2873f10aa20a439d88730fe6077400e808300424ac4380856f0b0e35dc43a84190916310266dc05d015e1ce4438872100e6000c8d046fb8046007437086df0162336c6d68da3228a11fc6d38db1233e1bec6b54dbda54a10646b5843d224e330266dc46100460074041805d0dc21b7c37181dd19b64a34057873b0e7e21cc42a87f3105249148a28dbd25324aac5db8301254a2d34983c7011bb12ede37386e10dca4ac4380856f090e10645db925f224e116a958cdd91af21064893843d199d4aae011805d003a336c230808303ba4a340579299248a1cfc42a8829260e36f41fd83d70e7a219c3c480b3068a004495584d107a2176412052ab83ba11849558deea5331cec43987930eba0774041918d00424a64958530783ba11846b192db1acd36f636f86e1228a1cfc42a88290e7621cc3f981dd08c2007494f92b11b7a4b6e38092d78b1615ba6dec1dd08c202c400e80831b794ac639d88730fe61d740ee846101620074041918d004210641808439087610f40c58dbf19a6068402a809e9b7b36f46ec92a51af14aae3808572a53f1ce443887212635491600e8db58dc21a4c34586df1b9637443008701187a30e43228c4099b7077423080b101061b7c371847b08fe37046ac8289015e1cec439875d0f261fcc1d78419253210b61388d6e875f02c421c843b087a36d466380550141008e00e808300ba1b84349868b0dbe0e9423283e5085a49ac9468601004636b46ab8db103be17940578c39186a1ce439e864710e2219c3fe87e7092615844d44023874a10b4935928d07ca1194041805d0dc21b7c0ee80af0e7a219c3f389a900461cf443387e70e7621cc3f9868b074a1a4c3008465003a020c1d792a919b648e42f284191a0f4a9421e8d51224e32e266dcdf909a637ca1d7c6e106960ebc6ec8ddf16af1c0461c49a9874a0ec41da834506962d5c91c8dde885b0f9423283a5003a020c02e86e10d261a2c36f842d1b5a355c0ef89a91b624a3430085e5015e30e461a87390e7a191c43888670ffa1f9c2498561076926a6232801d0106017423d8da7069626a40c085e31b5d26a63f287e710e6219c3f9873d083202bc21e82831982449c6b5442d87ca11941d2808300ba0774683928d090602bc39c873b0e7a21c443988670e421d743f3924509a226a421691ff027a059c0388005006e4aa467685e519b510b6059801d0d2e1a2c21649a98106077402e80af0e7e2154414873b10e61d74058801d02f21b7c37189a925ae36f413a84d904064c3c67a52458e7a219c3f3873b10e61d7439c88710ffa1c840ee80b107ca119400e808300ba1b8436f83b1076a0d14002800f086a01c40c68189087204f418081a1091e00842c281eb0bca08046964d0783ba1194041805d1a0e491405782891ac635862698d60a48b11ec23286df0e761cf443988670eba1f9c0c2928f255147fe0598d658d2e1a2c17281389a0f11ec0ee80b107ca1194041805d0dbe1b8c68380af050a0a241388d509a0f017439d873d10e6219c3ae87e7030a0ec2216c42d05ca04ea476c8ed0bc6358c26c8cf491db37dc26c8d06885b077405880830dbe1b8c01580c3019609d40c6818906024ac20c2c1dd003a020c007834b031a0c0496d401d91da4c4421686e1003a06142bf88ed1ac910b60c2801d0dc215fc373925b11da061421691ff250636c423492bf248947fe00e818511da47fc6d8846924da4a34922526d8dc215fc373925b867e1662922c42d003a1b840c2858309a223b4041805d2483368c9028cfd1b5603240ed814f244702bc8f98122a3ff0614476801d22471b842bf85830dce1b9436f926b00d645148d4866b0b3202241e1833f1982116c6d78da7087a0ff447d511f868a0d2c5ab8dd2885b1b8400e81850afe23b42168d6596b6447a664c1790dc6074c91d8d3516630b6c19d464d99ae1b842c1868b0dc61a546b5833b05b613ca216c42d0dc200740c28d6d19ae) (ReplayFast.packedGroup 6 0x2d343238b488e4b35e423e8d6e831706140118cd7003a020c02e86e10dbe1b8c1f2818b03ba33243f18d6b1b6211e46d3834b0c3e36f45a387f502f6219c3978a330e4a33040de8ce31b0200dc0ac80708317008c66b818525420074041805d015e062c39d88730fe632fc6d68db108f2369c1a58dbc997f008c66b81852542020c02e80af0e7621cc3ae873910e21c840c583e5003a491465cccd71af211e4592c73d10ce1f9c66b802125fe35ca0c5c1850106062c6d892ef0bba36ba4d4cc01076a193c603418b81060174057873b10e61d7439c88710e420e942ad848307ca02c400e86e10dbe1b8c4d48301169a4a8c592818b031a1c046df81a101860004063835100e233b421a813d00b20e1408849a9a602008a0c2c02319ae007437086e3090211fc3f181851b4635bc43a8dca8fc707740ef8dac830b12040118cd7010601740c280af1352020c02e8185015e11ec36f8cb9050a369c331834b07ca0074041805d0bb206043f187e510e221cc390875d0fe601cc20f800104c6063265cc02319ae020c23d86df1ad649a46b4866307ca335c02e85d903021f8c438872100ee05946bb418588f61b7c9478184935336b41428d78885b4a4c68241858e7a219c3f3873b10e61d740c092a9030a369a011c6970d161b8c011833b05d210b42308715186249ac90289a89863461c8c7847324611c56230846524da467a216c7151abe1c54011833f197e008c21687152506461c0418cb91b1d1c562168023067e007437386e10dbe49b42ca87151a5a358c2c68c311856199c6168647230d1c5619f8b2706521b7c38a8b4f8cce36c2216c023067e2d3c2168cbf83a634ea216cb4f004610b48c380831b1e357c65cc6e306760b1402e828b015e1ce439e887110ce1c843c48cb9196f017465b4b4f8162008c8e1833f169e32fc0e98b27235234da65fcb4f004610b48c380b10d161a5c371833b05d20cfc00e808300ba1b9c37086df197e35646968d55240a057c2ca8d630b1a30c461581f50ca6472a65fc6e323860cec162808300ba0a2c05787390e7a21c443387210f1232e438a91a91b0e32de0af806f000608fa38ac28b01060174057873d10ce1e2465c86e306760b1419f86e70b2a32dc38a92e299731b8c19d82c5067e017411f9199040a34aa65bc08300ba0a2c00e86e10dbe16346188c2b0c9e29b25a7c023085a461c371833b058a0cfc02e83e5169e02a40e98d2d0bca47a41224b4f8d1610b434983a50c020f940119187067e007465b8d2d1aaa057c65f84791aba0d2c68382871aa2449c65c81a5169d341e011833f1a5a35540af842d230e02c48e1801d0106017405791cf0e7606944398cb90fe6449c9528d50997f34b437386e10dbe16546b1858d186230ac3278c28996f008c371833b058a020c02e828b0bca29b2216c0b100461b8c19d82c5067e020c02e86df090211fc593842d1abe37141d78a6d0506371a536d1e1015d10b6011833f09022c9c373859508fe02c4371801d0dc21b7c2168dcb1a6e16345a18c2b04e229b41308d6e964f077c0e98d3c885b008c19f86e70902165434586970dc60cec174801d0dc210b46b18d2d1aaa16340af89e1025e35845fd442d8902008c8e1842d25ed249e1419198885b008c23d8083124e0a0c21692ed0696060419f801d01061f8c3f2887110e61c843b887f3083210f45048cd5224e32dc65a8cbf02be49ca504cd2f1ad224a62c6815f03e9249e371833b058a0174057873d10ce1f9c3c4842d25520044123442d8dbe4a3a011c023085a36a237dc6e10dbe0234942892a8ca336c46ab86e10d261a2c1d285e50c02249c49480b4885b008c00e86e10d2e1a2c36f86fb08c228242168b271b8a451490282ed258237b492582cd160a19445814b2788e637b2504c6e10dbe26a48c78df908e611bc94b8db49353118437086df24d645146f3846d1ba51bee0ee8023003a020c02e86fb1a0e10b494680af0e7a219c3f3875313522c9c98c86fb0046341c0ee808300ba0074216928d015e1cf443387e70ea626a459386e10b0613442ad8333263d26a6370858309a201749908a091351341e00e86e10d261a2c36f847d090249d459e8d5f0c02448a37dc0231abe0774041805d00461bec941928d015e341c6f68de700d600743708df29a0f007437086930d161b7c3008db51a0e448e2f28c351872191c61b46fb8046007437086df0dc602c437d8de71bda1c045a683011b8f09c46ba4d07803a1b843718df9004221d618086ff16991bee0ee80230106017423d847f1ba6357c6e2834b051202bc39e88670fce0ebc1d983e91bc50ebe2f18dea8047008c1d786fb08c2119423484632246463237dc3af1aae008c00e808300ba1b8443a85830afe448c2688585251a36c492086e10d261a2c36f83a507ca1bec2f286010fc630e461a88710c8e1ff42494875803a020c23e848108f2368c6d88da70bca0d2c0c08dbd0fca1e4e43987f2875f008c00e83af08c211942348463085a46321d7c1dd00460074041805d0dc21b7c1d7858309a210b494680af0e761cf443988670eba1e4c3f987e70ea61bec43a9321263201ac8a2920506664b349328cc7811a02d243ac6e10b06134400e842d0106077402e80af0e7a219c3f386fb0e7621cc3f9873910e21ff4390857f0b0a1b7c6e88dc707f6)) (q (ReplayFast.packedGroup 6 0x2cf600e86e10dbe1b8c68b8d6b01162cf21d7c6df0cce4bec00e80b108f6120423f8b4b169a2d045928289010e118400e805d015e1cf443387e70e3a34842b783af232e48246814b4d803a1b8436f86e31a362cf46b74b4b803a1b8436f86e31a1e2cf46a84b41803a1b8436f86e31a3e35cc59ed207033d2c960f081e51a0a465c692471d8dbe4a3c010c05d010e1c740c0401d803a008405f80bd25f928ce6ab8db10dc21a4c34586df0c02368c2f28c349353359c5a08dd092532d046b3401d804202fc05b801d0d061b8434586e31b524bcc1808d8f0db637ac5a586d51bc521d637086df240521066e291451ba51fce9268d668df7179c42f88408b171b8436f8c411876193c61b40238b16124a010c02300d2335c0108461030a1cbc95e92d90fe636c423786fa8fe7463c00e86e10dc628cc1808dc511d246a2397c18508c211ac37dcd6d1ba50616230846508d2118c8c6920f1ada3702010c023030a00840ee8b5b199100860c2802319ae020c02e86e300421bec19f833b058a0b6c3f992d9230e1cbc6ba47f3810601746ba864d0e5f0a1c057873d10ce1d4c02e8d4f1a751bee01081850046335c00e808300ba10b496c92bf015e1cf443387531b5235846ba86e10dc61cba216cb3d085a35d43268da91466194e37086e306021c045a6464d9bda10b623f8dc48043008c66b801d01061b8437183a500420ca419d82c505b610b494191870fe6032432989a90b0619342688287249110b601080230dc60cec16d82c5067e061466b801d0106017421691870fe6194c4d484791aea374c14386fa8ca70e9434586950ab613dc32947f38042008c371833b05b6061468146fb815e341c3c9873a8ca7020c37086df019213646008c070ca64922216c3a501061b9c370868b0dbe1a54240856f0b2a13dc6ba8d031692032426c8c0104c64922010c1850046335c00e808300ba10b437d92a1015e1cec39e887310ce1fcc3f38da9004234cc6958d6d164a490c1a58d0726290086041805d0046335c0c2842d0df64a84057801d0dc21b8c010872f86022d343808dec8df7017436f866b1aea17646d4911f1bd60a141f59216885b06140118cd701060174216856f254202bc6d4873b10e61fcc0c2856f0046335c00e8083197234ac23c92751a0e374a2b7c4811bcd10b60c2802319ae007421640218e7e2154414801d0d061b8434580210e0215bc38586db188510b637086e31b5221d46ba4185804601a400e80830dc21b8c0c2842d03ba076c664833f0fc633f405a858309ce022404788e91b4633046d3817b0e5d10b60c2802319ae1b9c37086e30df60cfc19d82c505b624a49419187085a28262cc857e885b020c02e8d79085a0a1c8fb49298df6008c371833b05b60b1419f8329030a335c36f8929169d1bee0c2802300d20074041805d0dc21b7c65f92bf015e1cf4433875314124a0c6b08db11b5a368c8a291a90df6369a6b0ccd700d2007437086df0dc628cc2c193211ada35841808b4711d2187c8d48dc09ac3134402e8d6f09ce33dc6bb80c9029e048a519c6e10dbe1b8c6e58d791bf2451418092891bb128260118cbf19ae007437086df141228cc6b58db11b4645149684cbf830a008c66b801d010601741f28cbf25064a84057873b10e61fcc6998d6b1b62341c6b68da69a671cf443387e70e7621cc3f9875d0046335c00e808300ba1b84695858309a235b41d88b25001e4b3a695c01d010637e46bc92b31a0e376265fc1850046335c00e808300ba1b8436f8a09254202bc39d88730fe628cc6b58db11a0e369c0478da0946706140118cd700d200740bc86e10dc602d447489350e02462a504c1852505062e21e8904830b008c66b808300ba1b8c0c28329067e0cec66482c505b6062c519918712521c9414380af0e7a219c3a9842d08fa33fc9498d36885b01742168d3c9253020c02e8a09050e02bc39c873d10e2219c3b8875312522b440a681471a65282602e8a091a5e33dc900877494670174240847f1b9633fc69b8d87029a1634568874f94fa07d20c5c18500461b8c19d82db058a0ca419f8cc919ae0074041805d0dc20f945199187031626a423c874f050e02bc39c873b0e7a21c443988670ee21fcc3f38753197e13442be85851a0e34e4680814703e9341e1a592a4997f0ec4007834b025234023a7c0230dc60cec16d82c506520cfc6648cd700ba34bc3a78cf69353365c6bc418b87ca0e9400e808300ba1a2c34a855b031613dc14380af0e721cf443888670ee21f9c4d484d9125333c44948cfa93531b8436f89a894670f940c280230dc60cec16d82c506520cfc664805d090228cc69e8d050e9f051c568874f10e21c8403b4a338d2a061401186e306760b6c34583a5090213dc19f86e70b2a0ca46648cd7003a020c02e86e10dbe062c51980af1692098c61e8c2b0ac230025a4c6e10dc62d345a18561167528ce23d818500461b8c19d82db06520cfc664805d0e7a219c3a98a331a7234040a380c909b2048a519c73d10ce1f9c36f928f0301062e34a868b074a13dc37385950dc234bc67b858d09b22fea0c2c18b030a07743f1847d1b4506160c5802319ae061400e86e10dbe28cc6b58da31b62451423e92d29467008c66b81852542020c02e80af0e7e2154414818b003a1b8436f86e325324b6c3928301168e) (q (ReplayFast.packedGroup 6 0x1a54138919709e509c61d2920b003a01746948d0f1a3e02cc2f2834b19aa0edc68687eb040a4a1a010c68b030a1a4c1d28601251a026c00e805d0dc21b7c59280210822023c21b802d068a0d448bf8d191a52349491a83df08e61c041d9894d0fce219c39e8c37015d008604d802103e609c2010c185003a2c94946809b03e602fc1d2920b003a34a46878d1f0bca00820f9c6e10dc632fa059c01d254d026e00e81b90dc21b7c04d81f319ae02cc3268d750c3e2102059c0b3030a09c48cb86e10dc602c40cf802b16b61a4c34583a50bed1d0667b8a951a5d09c600e8d2083e7007404d8655164a02c40c286e10dbe1b8c94681f31a42465c0cf802b0186033413a923f186e09c232ac0b1003a06e437086df0dc649d423c8d211ba6067c30f802b25b907ce34581850d260e94300809b003a1a546f68d211abe379c2f291970e02340c27b84d9183d026e05980b1030a1b84349868b0dbe1b8c04d87cd0caa07cc8cb819f005603345ad8741228a17da3a0c5d919ae47f400e8b25017e11840dc805d09060f043f98085015e1ce43a0887110561c8442b8b3f0c3e21d46ee87010cde197259fc0bf00ba34246768dfb006e05041fe80708fe735f46bc8d7b0e0219bc1fe8baa8cab007404d87cd164a061494686548f9b02cc058801d03724b948d48479169a187c6e04655817e1184058805d0dc21b7c37181f3232e067c01580c3019a09d41388411228a497c6ac8cff19ca0214166814123dd09c6230801d037201741388085015e1cf443387530f9a187c6ae8d010caa339a3e6c05d1a1233b432a8d6684e31184058805d00da2d046a88cf7010e0b3405791f324a907ce058801d03721b8436f86e31a3634a48a2827124dd026e34581850f9a465c04d80b30dc21b8c058819f00561a4c1d285f716b5026e37186df01621b840cf802b04ea03340619197003a06e434b868b05da026c23c81f303c23424680871d8c3e33da0f9d1fd017e118400e81b900ba07cc4768085015e1cf443387530fe601742f28d0919da1956166925283e70e9434586930c0202fc23080b100ba00846ef8d5d168234046738209010a195204dd1970d2e1a2c17683a50d26180437186df01621b840cf802b04ea47f406680c3005a471c0d083e5017e118400e81b900ba1a54592848309ee10d421c871d03e64b5404280af0e7221c439687fd0922123c2c2858d1692098404d8b3f0c8a34fc8eb8cd2967f1b8461c856117fd1c7600e8b25074a1a2c349860123fa01746fc8d791ac6341467580850bca082432ac2cd0282195458b41f3a3fa0f9405f801d0372017438e88ed010a02bc39c873d10e2219c3fe87e7091e2cfc2ae8d0903e6359a476cd7d0bca354238ec3a50d161a4c30091fd017e017447680850e3923b66be8d5119ee1c041668b168f9b02fc230801d03720174694828d0f9a335c8f3926f08f22c9469280af0e021ce439e873f10e2219c42a87fd0fce20a459f92d68f9b0074694828d07ca0e9405f846103721b84349868b0c02343c2f2871124de11e469287cd16ad1c4600e805d224e1c4465947cd803a34a468785e5074a1a2c3498601051a02fc230805d164a120c6928701129a1c7605787390e7a21c443387fd0fce1f320c2c01d0dc21b8c61b81851a2e36a4045819f003e02d400e88ef1a2e1b84371808b033e0334671814124f60174230847b090211fc6d38dad1b460d2c5a741858dbe0614333432f8dce1b84372808b0112023c659845b0316347a0c2c185186e0074370868b0dc61a54058846108f6120423f8b2518021c74690856f1ba6465c0cf80871a0613dc06184d9180e2cec19788ec980300742408b2508fe11840588c3700ba2d340428285015e1ce4438872118751c7600e8481164a11fc23d84610162061461b86e10d161b8c34a871d1682347c6ec8085050a465c0cf8d0109ee030c26c8c07167623b619692488e3b23b466b801d09022c9423080b3016230dc02e86e10dc61c748cb819f0056030c0668b5b0bb2060401087e9050a21546bc8cf719ba1d5426c92ac96b71a5c34582e7049d1c764768cd7003a12045928461186e3444142871c91db00742408b2508f611840588c370dc21b8c4768d5d1682347c6ec8289010a3002476c01d09022c9423080b10dc21b7c3718b5b232e067c015827511da0a14664c2891aa123b61a5808707ca30dc02e8021015e1cf443387e711da0ec25adc01d09022c942308c371a1e0a2401085e31a4d061661b801d0dc21b8c0c28d171b52022c0cf801f016a00744778d170dc21b8c045819f019a338c0a0927b03720174230847b090211fc6d38dad16b6368a65fc08b033e32e600f80b4830b1b7c61b81850ccd30de00e80bd016e02fc69d8ccd23ae34820c2c01d09022c9423f847b08c202c40c28285010a017437086e3015e1ce439e887110ce1c843a98c3b186e34842b79197033e340c06180cd09b24ab46744c3b803a017437086e31a36465c0cf8cff019a339401b814100dd30de00e805d0dc21b8c38e8d1f1bb2465c0cf8d010186033426c92ad19cd30068cb819f1a02030c1d7c2cd2529061600e92fb075e335c6ba8d11030a022c970801d1a22465c67b86e10dc6022c0cf80cd19ba050401b81b900ba11ec240847f168235e45a68b5b882e2d3e1f284d900e20ec45a5d1c90e41) (ReplayFast.packedGroup 6 0x7cc2169205074a098c6d392bb1b62187c6d68d350dce1b8436f85951b5215ce2c68c2a84c748141d292a70602098c94d865310e9098e90283a5258637e43738262885b0c24216848382d6019c34b868b05ca04cc21bc025016910b637386e1085a369c6d186510a5628246d6442d8d161a4c3008301085a35746e08ddf0bca2cba216c6e70dc2282418086df0dc610b430f8b5d0e0247aa216c68b0d2618046e88df90a5610da131c5950ae637b20f9c021024e1b9c18481f304c610b423e83bf0b2248ca216c30904c605ac03380b30d2e1a4c34586e30c02120c2bc912d03420b9409980c3085a369c6ae8ddf00ee0c046e78ade885b1a2c34986010dbe10b46ab8da91b6236bc6e7861f0cde31b2216c6df0dc60c043b1842d0c3e1c6a216cd67058e367a0f9c127004210b490281f31b4e377c18086fd11f107ce34580210d26479c0938309085a481430092110ab6118405986df0dc619546ab8da303e636c41a585e5015e187c39e8a3316aa219c0be87e7147e0ecc1eb92208cab046c180865516b24c7a32ac30124224a6c23080670d2e1a2c69f80c1015e1cec439875d2326061c06180c719da05a41728132885b120c1d2842d1b4e37646ef83010ca71c046a3442d8dce16542168dad253637e2216c6e10dbe14ac21685731a6a36c42c6861f185515ce37086e30602194c5a1858d1a7d10de37086e30602194c4948b448613007437086930d161b7c3718c8d192a327465683010c3e2d1c88e92050c022d4464d427186121f2a131c16b00ce359212fcdd3018234e20f9cda9018234d20cdc01d1912030465041278166479c00e86e1191e35cc6888d5100c200846be846f024e066c0f992050b0635bc268834b11da0edc3f5882b04ae1e3491e8d4083e735f46888d731ad6019c3708d790e0214ac5db419b9ae635f42378d5100c235ac05986970d261a2c0cd80af03e6156c90287250c0235d447682e51ad235ec163866f162507ce00e8c8f02d635cc0338d790a5607cc1d2842d017632ec024807f077e47fa0f9cd7d0d261a2c6b7860111da4a2a0cdc01d191e05ac6be846f1aa201846b580670e7a1cfc43388550fce20a40cd8725069623b41d983b707ae134403f80170269066e23787010a5615cc26891fe824f35cc0108d7d08de35440308d110166479c6978127033635f42378d5100c21b8439e88670fce07cc90285831ade13441a588ed076d07ce6be846f1af214ac96541279a5e35cc6be846f1aa201840598127033702bc0608d74824f35f42378d5100c21cf443387e7024e1c941a588ed1aea48741d941278e7e21544148d2f08de35ac380852b259102ce05982850506355a059ccc91ad501de6ae82c71b15008636f82790cc500763718021024e01dc19d82c505b6007419f923b016611e40f9401d8336008403b86e306760b6c1628cd7067e07cc00e80b30902461a0cdc02100ee1b8c19d82db024e0cfc91d401d824e00740dc91ed0c3e498a059c6e10dc6022c0cf80c3238e06848cb812701662a540f18d3c816733c40ec8d0480ef049c05580a50152008400e86e10d2e1a2c371833f00ee0cec17491971a1e342c0ec8d25240a346c0c29187016609c42f2871109a20f9432a8582830b120493541278042049c61b81850dc60cec16d82c519ae023c370833f0336471c0cf843703e60684061847b0e820a1c8c3419b824e008461b8185067e1b8c19d82db058a335c36f86e1228a00740dc805d1a36479c6888d1519de3484397814d07ca066c057828704c61c54694419b80ba1ce439e887110ce1c843a991fb00e1061609380778dbe1b848a2808f0042007402e86970d161b8c19f833b058a0ba408d919711d6343c68d8d0b1a420f940af80770e4221c43c2874705060a2c68892eb1a51049e61b8021030a1b8c19d82db19ae049c37086e30e3a022c0cf80c3238e0684010833b058a00740dc806d067e066c55f874104c6097c4bc471d804200740dc86df01663444131833f0e2b199c6908d0b19de1b9c34586e30d2a120423f8d2509ee16549308d1a824f061409384378dc21b8c045819f0186471c0d0802124ce0cec16d82c519ae01a402e833f03e6066c3a08461010a473c0578cd9006e46aa093c021030a1b8c19d82db19ae007468f91e71a2a33bc0a680210dc60cec162801d00ba1b8419f8d0b1a42118c05787390e7a21c443387710ea607d409385850b1a29d20c2c0210d2e1a2c0c284370c9b465c8e04437817a008400e927e830b008434b868b0dc6061419d8437232e0ba221bc01d1a1e0a0c40241858042007402e86970d161b8c19f833b058a0ba408d919711d6347c6878d0b010e061405784610e2a4a0c61841858e721cf443888670e421e2465b409b8e3a3422010c01d0372017437086df0dc606140108d1711de36c4045819f24f600b40668ce30282026c04282870c3e369c8a284371b46118423c8c371b5236b41f281e312f9026e59e8021830a026c0108cd703e602cc04792e08043026c00e86e10dbe1b8c010864d011e451421b8d1b005a067a326c185013607cc36f86e3235a02ca010c185251a026c00e805d0dc21b7c37180210b0613443268411011e10dc017802d068a45fc6948d0f246a11cc1db87eb10561e3413a801d00ba4834688464d81361b84010858309a20e940c2928d0d16))))) (q (q (q (ReplayFast.packedGroup 6 0x91c65640b3818a04fc090409b824e465c0bc808b003a1b84371809b0372094412a8c95190a324c64580b303c20b248e3819f0366030c8f28c828167026c66b8127003a327464780b30c3e32b2131c2631af1062e01683a08167007464481d7010e335c034919701161b843718333090617645ad802b033d026e093919702f2022c00e86e90d061b8434b868b0dc60bb432a91d7238e067c0d9802b04ea02cc04d88ef192a355c6608ce31ad6095c93c8d81057e3514165832e81371a0c8cb81790372475c04586e10dc6067c01582750d16471c0d987110db61a4c12b86e50ba20ebc061802104f2026c0c5432f855e294204dc6e70dca116c04d418b875e105c6c58d0119ce050c197409b8136062a13ac6df0dc609d21d7c42d075d1c4600e86e70dc21b946468c9d190a320c64982cd03f2050c4ca841308b6263a197c1e10d261a2c2fc81210eaa1d4c42a88670f161f2c19a832f1ace46646be432f8c8e0cba32ac6e9068510b616482cd1aa9105e02f806119e9091e0438061003a1b7c3718ca10336118c057873d10ce1e2420b82470406082413a8c8e882f007436f85d90cd611fc65585e31935049e0938077003a0954643412780ee049c00e842c824f01dc093865504aa007464e929b1959049e03b801d082e01dc093865504aa1c4238ac02f07411c4618087110d2e1ba43418251057a00746498c8b01121b8437192e123221204641911d055e2a4a388c01d19421b9c37086e50dc6320422d843d11ce2cac88e848125c1195603b8cd7003a0954647465181121ba437386e10d161b9434a80a1244a11540e5865100fa0e1408a859901961952328c6e70dc21a2c34a922109e649f2093c077003a10b403b801d082e049c03b82550ca11956279857c8ca70f0c279465199ae0074656929b191d049e36f9313024d15be2b78d3b017632d22b7c0c101723332241c01d191e066c6508c9b19560a14231806306960f8c90b412780ee0074093842d84aa325220bc255193910568d28268824f01dc66b8255024d0cce23f920e824f00746478301024d0cbe36f86e3065e0cb49818b2e865f2c4c3278b18861311f430042658c8a30e2131c61f1bf10906030824084bf1cfc05741f38092022403286e90dce1a2c3728695244a02840e5922108aa032c0b4840323b9062e6f68cd31bf610f45dd418380c24652093c6e70b2a007437086e3223a329c6508c890b1a2d0a04dc09b1632193c3228b2081371b8436f8b011622104c57640938e12310203bd1af0d261a2c36f86e300ee024c95381dd03b61f8c6d38d571ad636c467e92050c3e18046d18a330bca060c5aa40938136345c0f08b25012633ba04dc1dd03b61f8c67e8093a40a061203bc0b323ce1a5c345812705da01dc953818b03e6024c6d38d571b6233f430f8ac7019201841d286e10dbe2c0c95d847d0b0613448d3812881271a5c34582ed01661b8436f86e30602024c6ae8d011bbe018410480c9059a2b9457087010c9e3764123847d0b061e34268882b0eae04a2049c6970d160bb405983a50126097c166929b1a11024e18086e10dbe1b8c46688cf15b62b8420a852b0136187c20b80c91ace37e497282090b06134419981290eaa1d4c42a88670e2e1e5c3af801304ca061c01980930342027466941f3831601dc34b868b024e0bb434986df0c0207cc6d38d571b4636c467e85e50c3e2b1c58841f38d1601dc349860103164a9c34b812705da1b8c18081f31aba34046ef9239059a2b7a0f9c18b00ee4a9c34b868b024e0bb418081f30d161a4c300826319ea0b246aa42638dbe1b8c1668cff1a12026c5a8425fa536359a0f9c68b0d26180436f86e315c22b7c30f89a8831701dc95386970d16049c17680b3003a1b846478d6b1aa233dc6be806101920b340c583a503e611f42c184d102521d5442a878b04ae3504102823e83e71b846bc92b90e022c120c5cd7d0d261a2c6b7860111da1bf458b40778d2e1a2c09382ed003a1b9c37280770372345c68f8c871a1e33bc6908065059a062c23f80b50112098c197418b9a1e33bc166868b0d2a061468d84f71a4a136437f8afe80ef1a5c345812705da1b9c37086e50dbe07cc12f806b074a11fc335818b2352160c04483c308b601dc6d38da91b5e33046d5843d07f223ea03bc6e10dbe1b8c18088cf11d223c4473841300ed062e34b868b05da1b9c37086e5016a022422d83091b4e4aec6d4818b19810c2637086df0dc60c0446788e911e2239c9628413059a357212fc6970d160bb405991e70dc21a540c284f704be369c6ab8da31b5a33f426c852b158e2bea12fc6950d16061427b926b0dc60c0412f842d258a0c246ae8dc11bb20b3426c8ad8885b1b843718adb167610b40ff89a7023a0ebe67a82c719f50c2634a868b09ee1b8c962852b1ac6372c1668ad909ae37ba12fc6950d1613dc23092110dce165421692c5061203246ae8dc11bb2097c1d7442d8dc21b8c56d8b491ac60b34682430988c21b8c29592c51ac634f42b780c9059a030456e80af0e761cf443988670eba1d4c0c381eb024107ce34b868b05da007437386e10dca1b7c6478d6b1ae6354467b8065059a07cc23f80b50112237c46b826388b6104c46841f399ee1b843458695030a35bc27b8d7909b214ac57d4127824e0084953830903e6120c0938021254e) (ReplayFast.packedGroup 6 0x46dc03748fb837e070437b48f991de1bda478c35506a61a7a477c05308a60282476c15d20fd23ae03791b70f9d23a683f83fb20f9239e3d887a4919f081c1578267044e23363bf8794915b069c432487782ca428243ac26710e71e54438d2570fc521b609a88678d8e0b92432c0c704c9218e134879505d7495c11f42e385c61a4417548618daa0bea42ec797237e0cc242dc0c70ec5216603091a090af0184536485580c647a2277c4ef09e10996142826490a702fc6ea484f88ce47e2426c46d241102ce0ea80b290970a0c916484987f64502039c05d00e501be02e806e80eb017403a407180ba01c20c3c083030d08fe030823e84cf02141334189810606220c6c08303190ece03183b2812f020404b441b810e106a1d8c06307610ede03183b6876b018c1da424380c2090a122c061048904a602f81288247017c091412580be0492090c05f024110660438418883b021c20e409981020262134c08504d1107e043841e8b171a842c547b390da1eca41bc86d106d211643388449037219c40d477f90ce1dfa3a4c8670e9120be43892908e1f21c438747f190e2214a3eac8710fe11ebe3ea87ae8f471f543d1476f8faa1dba412c82f1049204641788108edb20bc3b6434d90b60d32420c85b109d1fee42d87fa9073216c41c471990ee1c6241fc877109920c643b883e8fa71f4c42c482d8fa6212a415c7d31059207e3e9881e900f1f4c40347e18fa61f822d3c82b0b4d20a64158856903b20ac42447bd90561ef23c1c82b0f05201642a88288fef215440e47bb90aa1eea3bbc8550eed1c4e43987128fb721cc3ed477d90e61df233fc8650cfd1fce431867e8faf218433f471990ba19fa2d3c8310b4d0d363eb834c80271c6400947178e2e004a389c71300251c3e38780128e7302f402e87388fcf0c040ee828506611f8e03089268f9f032402f91d88e3b074c38e47cd80ae451a3e5c08d229510be047842e8143022405045d18d461742160c6a7058110c60478430886b023c21a46338dbe18ca127c069049d09b6046826c84df0234137479f811a445218ac6e30629132635284c88a7f1b8429f46378dbe18da2a0c6e10a81150e37085428a7b1b8429e43cf80d60f3a09cc067027104ee033813a80ff019403f409f8112027a04ec0890139028e04480a2826f019c09b413580ce04d22e7c6a30b9d175e35185d68ba71a8c2e945d58d461752267c6a5099d132e35284ca898f1a9426344cd8d4a133231ac6df0c6918e636f86388c631b7c31842bf8d4e0afa161c6a705850af635382bc86371b8c18d43178dc60c5a189c6e306251e36045910e8333022c0cc41978116065a0cec08b03391516370854487a301ac1e843d380d60f4a1e6c06b079902be20880ae8f131af48b147858d4e44da3b0c35722691d7600e8ca68eb700746514755803a32723a9c01d19251d1e00e8c888e8700746434741803a32aa39fc06523b51cf60ae90e48e7705840f7473998ca01ba397ce0d034e380a392c06702ce46f238ec083018e068c0c3471b8b6e00c2388c0cb0267019c09946e78c7a1bda36dc7ab0db3216c3cf4337866e07b235fc08904ca068404e46838c7e1bda0e4c06702d604ca0e3c1c90dea071a32ac16321411946233909e8c9b156419281ca8b171afc36c45738186032c132856f8ade06940d18e8a8adf3b1c0d38f308907058c801442da036068c7a444178c7e0e1c22a4265810a07741808265030d0f560b1907e866f02143bb877310aa21cc3cb875d066d0ebe0a890a086670bec85086d521490cbe3ba81ed05db0684912427983ba01841668ad084eb02140448269040e48bc81e427180d60f52132c26914f21d82131c82b0f9d07ce144806103ba09c494041b983b6066e16591b8830b049c7c282c920c5049e16682c71f1d02be04d86970d16193404d86e3067646bc093809b0d161a5c174833f0dd21b9c349819b039a02bc0dc81f3240a061430091870dc21b7c13182650dbe05f452493051489099636f86e30e3507ce0dc86e10d261a2c36f8257004217e48c381f30a56098e61e858b0c9230d20f9cd631af2333c6a58df7050609dc2ef922c8337026c345869705d20cfc3748683009207cc9028257057a1942057c09b0d161a5c174833f0dd21b9c37086930dca07340579205030a18048c392a70c3e35446978cbb1ade06942f28a310826116c51040af8dce026c19f86e30dca02bc6858d251a2232cc22d8d210b2a163421e8b2d04c22982057c09b067e1b7c05780b1033634bc30f8667230d066e37486e7039a1b84371819b0a56226c47481a519760984456419b81621b7c3338262815f026c19f8b272386021c05a8461033634b469e8d2f196a0184141852b0c3e461c23f856f1a7634dc057843d06961d0c20c82478fa61fda0cdc09b0d160b143708693033600842fc91870b16191c132419b867e2c9c2958d63199e018405c92f0824f46bc00e8c8d00c2321c04d833f1912074c8e182c5010e323c141812704ea022412380b5230e118413c91a90336326c05791f124b909e604d801d067e447400e8ca719121b9c37086df194216542b9427581360cfc00e8c89190e1ba437386e50dbe073464081a51942116c21e8a22824f00746478c871912074c36f81270c3e02c43338cac833f21c43ad4127803a323464782830c3e)) (q (ReplayFast.packedGroup 6 0x3b1a519c065186e0974141808500c202240248abf191e28cc0b480cb00fe489405081c5167e43a485682830fc648a416285e3026e4384275840308aa43948b1863d0daa27f2519c0491465323e61b8abf1f3628848564abf850608240428061060209940c182690186031c3ca922b24ae348c64e8ca102d21f8c91482c5058e2afc09b84e7191d328638e8f30993b1c747bc488190ba097414182091102394c180826504d2031c3cb8e0d193746fc466488190ba0974141820911023bbc1808265030609a40618ea50f2a072464ad257176d2206032885d04ba0a0c04280610112012444081bd037e32348568f55192a02845108f9b02d602d412b84610586412490d82af03be261c873863d090218d264ac0c7215a1d240768c9384ae4122646c28319170824180826504d2031c3ca8f4924ae0b1c3f1485d84ba0a0c104808500c2323461b885d1ca6380c1808c8a90bb0a0c10482ed10b9323e3f182c72196119c8634c8d834209741418209010a01844408e531c060c040ee8c8b811209a43ca922b23ea348c13c84611c36322603380b4910309741418209010a018403292251dde0c040ee82690f2a48ac8fa8d2304f21184752816b016a22041a0831698db06143f14c6583ba076c7cd4c3783ba074c81049a98342489404e8e3100a2068c706485d9dde3b8c3e4c30103ba0b1c42e826884eb0b1c0f9425d9fa2097471c82751da21f244d480b7186e40540e98c65165930de19f87c8986316742e34b2d816e00d403749a9834a0cfc80a49a7850e486a3e4c25d1c7209d476880b720b63f4483780011fa2416c12e8e3904ea3b4405b803500de069480a81a71e7641bc39087c9119b1f9c1628725030909d612e8e391fa235746ad8275202a23345968039007600dc81e90771e7629c4477c8ef135100064d3872100de00040018264934f0c04142819f0f2223a40068268919b06840d18f3b0e7f014404e427584ba416c7e888cd0f0638e413a81bd1e76031c01b88e90e7e1d7a474c30103ba061a466c25d20b63f440d082750f070cfc83742759c7229c481e8039050a0c0413a87950e7f493c47480748e3b0a142c4c301066d097682d8fd11862405412e8ed1186e02e40d281d3007e09dc4d3809684bb3f4482d8c31202a418c39f88cd04ae40f404481d300ca0bb46368287210a097479d81691f0a41fc06485891911097610380c700860abc07687450e96067c3c1871d04ba089a636c2ed011201946458f3b02d23e148ed8c6c9917074c06380ed0e920cba644d1312101321e8ed8d228e7f1cfc466c0c120f91d8e1038267119a08a239fd05b03a61d8c1439085244a0684044804900fe1cfc1eb80652262420483e858d03de1dec403848f190b10e40504c838222046406782bc987b19a433385b10c6d1d8e831804900fe095c81e905b0ec641bc044873f187a3cec91280a10342070c6368f85019604cc09a82d9057a0454640c4a50f6931b60e9808300be473261ec3d70092031c0d180ed0e9a201c050843920fe41f40608c2b8b1e123a3b1c28506021d8c76881a501720cda3b1c301050a30f46368c2b1e7605a47c2818501921d8a615cc2b186d31b618082850342068c13a8f3b0f2e05a48df81850fcd0cde0e98336987b0c041428257207a081c61582691e761e5c8df87e7058a1c440c24c3b868e0ec2618c33f1861233e01e88ce9863416c7e8906f18623b4461a8c3784ae40f261ac1dd06020a140418207007e09dc45682691e761e54915913d0efe08a484185c120ee100c83d907d00c602ec2328d229863416c7e8906f04ae40f461591911e7530ae10380c705da0992603c66f245219643e9878e9803032c09d4bbb84120a0c030804301da1d148ea870f24520d142ec83ce976f0b143f14b5da46e1dca467c277119d03b602182af01d92d6e478839e96b33d045abc15d21411f3e16587ce96ab0d343eb477d8b5618da1b3c08300c200cc028805300aa01bc7a0903f21321c8c0638205055e46c43be871301e20d9c1154b51a4260ed2446d0a500ca42342ef85e3214e426c23f80b52142458c36a888c969f05748014b4da4ee4a742474b4982d22d0a5a3c47d07992d160b18e689687032c099810f058a0aac536ca6d0fc52d06032808500c23e3c0658133058a1f8c59fd1a323b6255259ec1490296432259dc19f03111cd613b8734965f00d40d28b2d83a61ce2595c441013129f62c781ee8b13162426a81ef14fa048a593c4d902512c9625c80ee963302740d081ec962f18dc2d585b904752c461a78270960b3b8c0b28efe96073bfc1ff8f00960305948164afb8e4247543c8823f04d22bb616282ff06752b962aa86f695c3493c0394adf88fe2b6e1a783ce95b33d8c1fd8f6095a305448164ac79e6205748164abfa19a178c85f4a959c1a39240ae8e68952700ac09a4a7994f22a4c0a1815d1f5d2a4e78881511ec529e67a48f8f028a432253ad0c714423eb2536c78b0f760bda530cee314423a92528c47f016929260b48a45a03628847bc4a3f81a21ed2519d2250c9b19340504a318056035415f823a94470e1c31f91190b9d28861658a098fc646ec3e749a98386071437b49a78e661ddc0f64995a49e49da4c7d24f00dd25e60e981a312f125f61a7839e92f300dc39c4735807e081c04b873504cd24a60b2907e924f) (q (ReplayFast.packedGroup 6 0x741638289040a08fc3c587bb066500ce06380ec803b095c81f400184ba060c0008033003a3ad401a828304120cba055c70b05f900760198d1d003a3fa405583370e4249cc0378fcb007600dc5388ffb11de3c8219bc089050647543f19229067e0b2c7e18f7303b23224802848108fa40242f28ffc81570224055872124ee40041fe900681570a0c042806123aa20bc3f18461059632247b940338066074c141820901560cfc7638035065f2bec037426788fa09c2055c033067e02240ef81d301560a0c13c902f00ce3224898847d206640ac81385e507ca215491440338066099a195c467105d099e1048283075209a417f82670e42475443943038e1a256a133c06f24ee00d45814033867e02241418061010a00cc390882f08c23224393877723c6099c18189790e390c0e0288b1884cf3de40dc901a806749cc0379277006600ec01b826714e20684050855915b2070c00e830321e6376c47c430381120ffc1fe8a7500ce16248164267811221d480880670b12068404e40018306000412e82671fea3ad401a806f0e4247543f182c71fd1099e7fa830303ae3f0c195872104cd0cae141820923aa1e443f1832b04d10c0e7fa83031f863fa416387e30f16468c3bb872903da01bc0d0803301390c0e7fa8fe9058e1f8c8d1872904cf01bc01b91911e4105fe58d809882f70cdc7714001830609741418209010a0184197811b0002077461b82671dde00d403787210e4647543c8923723621f8c9148269058a1ae4181817b02fe1c9404c870f1eaa168c077849b06ca1f5c1a685e321d1099e0ee8c37050608240428061012246447aa80c7006e01bc390872323aa1e4438791b10fc648a413482670b461ae4181817b01de126c38c867f0f361c7c16880ed0501000612e8183065e0a0c104808500c200041d4826906020c0c777803500de1c84391872723aa20bc91b91b10eee1f8c91482c50d720eb47aa87252042069404c81ef090a438a1d6c19f07590ea6141808500c21e54915924f24ae348c03792772452118401d803507ae0ea42ec8ef315b63be2000c25d0306000419784a3204225e47aa8051013a0684141808500c207b439c87750ee200ec9279257105e437c93b922908c20f5c1d485d915b643823c0c63d0c6d128e04480670506021403091911eaa00dc037872123b620ba000c283041202140308301000209a40d08795245629c492792571a4649cc03792772452118401d83d7075217648258adb20990eb606381a70e1e062404c80ef0b460eb4251836516a915ce10481f3058e0b147718725066f22b47a4432f8506082419b8f9b0602000413481a10f2a493c939806f1f0200d41974337850606e463291b9059a42b2197ca711d49060e12e8183065e38a419b8f730f0202ac19f8fc303b240147f480650506095c7e590070ae644c480490010bbe301a3c0c33f1f863fa403282830412021403082571f9615cc05a858908c20684691922524563ad413b82668ae7022475a8277119e21ec0b48f20866f0cdc0ea833f1f850cde19b833f1f863fa40f682cb10b90cde0d092251d6a3fa41658572865f0cbc19f8e310f02386c03388711c0606940e98283066e07b417f877524ae21ce98487e290e3074c04489a90b111e065108e48865f0a0c1978091067e21c43c0873504ae40440e98065202216244398169038e414403e9053112a0fe48274781812206840d2856f0f02406a438c33f050621c439a8a32949316ac2e74a3384ae21d67c08a21208121c60d28a448e3b3c443e78f48865f0cfc197833f0e3a3b1c0e98065010a3b8c4388589016221cc0b481c71d163bfc063825700fa3b34780889517760f9c77c4873804a04cc16291d10fc521c60d0856f0f03012c5a4471d80ca022405a846105061c740e981df205e44c423e90332056409c2f292290f1e1f4c32c866f20611c760328089016a11840248283010a0184912921b0342495c19e85890fc60b1405085590396032c5248132865f2984044827900ca0bb419785891ef10cbe044827900ca0cba2c4c283010a01848e7432f850602140308a21239e406a13cc1d303b63de20c1c25d0506060c7fa8e2904f23f0c1978eb50e3a3dcc3c0858890bb21c43ba4781841206840d48f210096032c0b48257021e3fa47e582ab058e00fc13b822705ee1eec3c0471d859a0cbc75a85738ae60a0c104827710e90cbe13c8fc303ae3fa41638871065d09e6141827903420be475a85898e6a15ce12b8fca85f306f47908fe9058e095c7e587e3200e0abc3c587bb05f21b548014279850608249128eb504ae3f2c7f4827704ce0b1c439418384ba0a0c42e818304f215cc72985891c6115ce141873519260a0c39a82570e3a404213cc091050608240d081a50ade38c4810804b060209a43ca91f50efe09e47bc857302d2095c0879011055600fc13b822683070a0c104872f1466394c18088ad030609a47068e1b0f2a32543924a3385061cd4649828304120c04132826901861e5492b8c6d176e0722397c091050608240d081a71102394c39788cd860209a464d8796910322047aa804b02da42b45108b431f3522061418209060207741348797237e233419882c71e91217612e828304120214030885d110230dc5198e531c060c040c1808904d2386c9158067190d28ce5198eef0e3a) (ReplayFast.packedGroup 6 0x400e80ab007e02f405f80b7205601dc75a8fe9232205647904077824e4644582403f800200fc076803f01560074000813d02f6055410582eb00a2032c12b922500fe01dc099813505b209140f6415582aa0304563901a82ab431c7b08155205505ee055800102f603047d68149218d05ee00e800114f205ec7bc902d02a2406a0bdc33f030a0712055c001015605ec19943378b721c6a199c33302be2c02199d01b02c2432213cc02d019e034413882658bd217bc34f417b815600040bd8fe902ca400a0bdc0ab003a0004093828304120cfc46690ad02ca4392093c33f050609940bd813d04ca0824141830104d21e5c8df81dd06620b1416381271e9204cc06380170d7d099685681591ea902ae000803f015638c45a28e488373139c09a40ab800202ac076cfc309063fa2055c001027a0074055804b04ae03b40dc826501960ccc09940ed8002007409e80ab00ca0224076834d066e074c0ef8279016a40ac818902f019644c423e8133206640b416f866f0bbe1b548b185ff18e10cde1a6813d066e0a0c0308085019632240998461058a49621a6c13d0506406c0e98b3d168103b605580ed06850cde19b8b3d02c63eba132c28304ca0cdc1a68b3d1d4a1cd47c0434d866e2cf40d28ea4866f2b447bc42659dc6406c82081a50e6906e6025807f04ae0a0c10481b9060209a43ca92570fc60b1438881268157099405581c7009219340e342659f863c840aa8fe88157095c14192250ade02ac39a8f352022055482040ab9d163b8c0aa8ec6807f00741418209015600fc1328e28838b0a0c0e24265867e2334729403f803a0a0c12b913d04ca3f2c80391911d6a00fc13b8763109617042f18ffb08063ff2132c01d030b44f412b9191030a0cfc0dcc2831dde4124874803f04ee1d8c42585c10bc6437c20190e0830b15cc0c281f28157000454a800101563c845a78fe8815700740dc81a1067e000400e8283041202ac06382650e7a42b20dcc257244a0cfc14181b885f30d6c1ac869e803b007471c80011252418a12ec085050a33ca00ec00120c600741ea9014848b0c9c15e4033810a0a141808414803b007412b903d1fa246447688c350f0500760008f3b11da418a000c001003a00cc71f80bf213d00ce00e80010066405c060909e8067007400080331db202ec84f4033a32200747a0908d009235cc6b88341244a07040fc81c304ae40fc16180a1055e18f44c3401d8002007405f90010002007401980bf017a0cfc81540338002007405f80a7006609720e1c3410ded02ae1048f550f923d22019c20921c60c04134879524ae1f8c16390c6803b000412e801d1c5200cc7fa833f015500ce0198eb501764002019c03301573f0c060900080670be4912401d8002097400e8033038602ac025833f048a032c0b4813304ae0cce16c833d1782043c08a85570399083625284c6838700cc106805101da070c0658169026a095c099807f05b20af40f6c115094a1ed405041c3867e29140608a7481db070c912403383da00cc055ce0301720cfc7184033814a029c19f856f01da095c19980b91dc63b3415780330e9646c43de8773015607c2199cec72036233c80842eb85d602e40608efc85d73b1c05d902a848b298405c8a4483db07b4106c33f041507b619f8049244a02842ac833d0395007600e825d000201de0f68209014e0c04134879524ae1f8c163901b0182431a00ec01d04ba00040538077014e083477780bb21c50836104830104d21e5492b8c6d0fc60b14392407781be06f403b420b9c62030473340779102071200ec25d0002029c00e8077191607b681080c121c503b679880b91d1501de12e82090002029c00e80ed00ee07b412b81b982f63d5477790ad119e41220bdc209060206e40bd41ed809232346d28f55215a489405081c1037e28847cd816b04ae412416182af0dce261a076ce5310ca383200ec01d041203b418082690f2a495c3f182c7085900760e281a10e5e007491285731ddd07161048e530f9239220dcc2c710c5007600e922514c103b67aa81a3204100767298e1b059a2822000c25d00023f6c00e80ed03723b6419f8b2f202d06e610581b91e8242347ed8d731ae202240f681bd0386071480b820d24e601bc81f803b11f24262106c1d3010601843908727249e478c3bb87cf03de3e2c0338c8908c2486c14590a72262427c2c690a284173f6c0d081ed1db2069419f901683db42347ed8367013906e67ed833f12f2405a076c01d00023f6c12e90a5212a423416381dd03723d040768ed9006a01bc39387bb0da20bea076c289058e03b481f8a712322068480b873903da000c175877483730a2416380ed03723e2c0ee808300c2031c01b806f0e421c8c0cf91d5105e48dc8d8823f048a1184106820b0bc20ccc76c81a70312025c077849904f61e8c33f433380ce022405a40ed840a49cc8da823e803b000412e801d1c7e3f6c0768ed9211a0ccc7c58257207e081419f901703a606940f687750e92495c0198f4102d2032c09982c505be22341214333a14a0b2c3e787570f7a218485040ed81da4232197cb510485060e14c82bc81db38fc8528d731ae2095c81f80491fb60cf419f90171352489405081d303da15643ba81cb0dee47d431e863f08a61f3c84c8f8b0b8205a44f7401d8002425471f825d211a)))) (q (q (ReplayFast.packedGroup 6 0x1ad44b34b018112022c75780b7007a02347ec80b100520a0c104806f0e421c9c8ea87bb0fee090417e85d901d6148c1eb83e9079e3fca57dc0250276023c0be8931024e0c0a44dc0890116226c7f2872515f522fe47b8025027603a445f4adb84c20c2c31188c190821f1245fc58b11c60cb44b340e981d222fc460493f9072170a45fc3290dea009409988bf068524ee044808d01163aac7dc81a91e2d24de42086229227237c1968956922324d419688d6920f00d4199c46b0665230607e88af01d20cec460489d913a0bda460c8c10dea2c92460c02502661d0c45fc1ff03ad226e044808b16011d0e044808b11821d0a0ebc70b0e1224ea074c02502762c6407e88f703ae03a444d833b004a04ec58c88d70e5a04cc5a18089117e23040ff89111eae069c77848c196063cac0d38ec0917f02240458ff71e363abc48881a903fe3ef2074c0250266296c07448af8e0622a23a1cb051f7903a6012813b03ae1cb407e88f7026604f4044808b117e072459f817d0e86234c59e8adb1e463adc71580eb01d202dc17b806f113b1ef43944743811600940e4813b0e5a2cfc0be87430e16244c44e8323057e1a6c46086d31e3212e47f3808b011a3f5c3538029002a1cbc1d088af04c224dc31e81c29183023c044808d01163adc7ee88af04c2025449b8781120d22fe012813b03ae1cb407e88f71182224c59e817d117d2306012813b0e5a04cc08d88c0917f022404588bf1e4523060bb8b4106520d0c191889d118222645a2893e9183022c0be88c105e20b1c45e850f04aa3f4a460c08901163eec75681a91e312276045889d122623040be80eb05e23c625a0c1770d5e0a54385889d02fa0c1c3e187b305a20bc45a088c0968b0bc44488b418646095c161471f8d4e1c7a45fcfc503523ada0ebc33b004a037c09d8b1911ee046c59281d711ae0c8c45f8b4116870cb449a41d79636046c47b80fd164a2d0c0be802502661c945928169027a02240458323168a3eec7568e251fca075c05c80350e16263e0fa898f0ee92d16178870911892d0e06f832311222d0419688a8967f1c2c44e4b258e4a0d0a58cc08f011612b42a1493f8a1e2c6207ec02502662cfc49f8025026623dc08d808901160ca419281f9164a071c06f80fd16861c2c46c4b4396821c2c4604b418d5e0a5417888e78566239c16849119222143c4924b3f864a07e41a14b3d91a6143c46c4b258112022c2a981fb03992c6e38188e4963302340458fed211e0c04857493f864a009409981f9004a04ec044808b039a154c2c58303860624fa47bc0250276162c479c8f70e1223ca582cf1b03523aba581c1a3034a3a12580cfe51dbe069c7a24afb9dbe069480c4adb9e9a3fb40d38ee695b3015405042198432086c34f4ad181922252563c431166a152c4174abf8512079490d4a958b0e15c253cca790b0e163c8124a79a1f216348114a75a1760fc486843d388fe0f4a530c04d00fd28ce3818a32948b184c3078b9c94671c246394a218c1218343028b9494131c244f7c703175526a638189d085ab019c16a49878b3e171a4bcc43d08763a1a4a6ce8f029e39da16ac06b09e9082e23283e504160ed2167c2cf0cee0b524a5c035125310f404c48f98a561062477c3fb07e23e9a476c0570229233e2f9824e919b011459248ad87ea12e4038927101dd225602f9222911b016c018488188e617741d9487b81a604ea3cdc4770f3521de14c8327057d21d61308647212d21ce19c82a1062521c6240866890cb07fc431c54f0b31218683382c91f0d20ce2ce85c4906320c4419485d8aa6164a426c105057d212e2a784c6905f12b429f4119819a065a089c119002e044a406c6990b9d1f3e25387b48f93129c263479b86ae0f3a1eac3d50dba252a1d1c67b0b8d0e661cc801b07451e5e34685d08f2b1ebc15847918aea16423c5c549094e13223c1c425024d1df614d83188ee7202c41a85c30cf212ea3b1c4a7099913de36384f68e971b1c173473d87161ce625284ca8e6b0e2c267472f864608d4161472d894a132238fc3230ded1c7619182be8e370e442ea46bf8d8e04bc17346558b5618c2328c1fd068519362a584250a7917a603e840e8bc31b1c09784f08b730e2c8ab45898b5e00c22b9c823101a12f22b7c5af0b5a00c2251c0ff0991126e36c87c4890b03ac0d744838f4609fa216c293061510560438085075d0f56381894c875f167c31243ad893214c21d4c3110675002603087eb242a468c90d800904810d9e2a5854286cb015404f435b86ca076c1ad436586ca3dc40f18ff886cb07840ee81e51ee9007600e8f7486b7077c0ee8f9e869b48dc3f2433386960fac175c3b304172d2c039412980be1364426913b025102ce01e805f0172082c05991e30e59082e0d4809683db16c431841c58aa607420dcc03b07be0ecc5a58070830b012404f417b81a6065a0aac5390f19049e25685470aea14f2076c0cd0366065a055c34f09ce2d1a03bc3f90daa186201fc63b0ef900760cb91c501b614f2000c001003a416c01f8e3f10ee423201fc03f202e1954846403fa13e00fc05d8ed923222d64846403f84ae40fc1028fdb213e42345ab8f41007e0ebc7c58725058a01dc19f909480ef020c030828903ba467201fc065027a118432884652146426c05a90a1004a05440dc8f8a803b) (ReplayFast.packedGroup 6 0x2d56212863096a30d2c20c4ad183b62b42175c2250b91000e008800305d52d1e3ed8722964b125c8b8434d869a026258dc70d092106e61a381b8963338540a88e2e962f04fc70c4ae195c2057c0a381531e1d2b865708f29029a3c32570c14102b23dda4abc0e70f6e1eb4408889a92a707243db494f80d601a44a1c5a90bf92506316862f0bed066e0a6819a90ab215412049358a9a0742498c34707b60ec2496c20512570a2c1204925891e248e5708800923f012403f47f588c610ec20c83710fba1fd248ec6610b6217da48dc44b122b0d442174911818e069c0c445398a7245f2487c321222d2426295818c91e7079414692b691cb06d404e416782ce04d246fc21704dd236e1cb80570ba92366066917c91a720fc3d24873863a21ca2dfc7a50f5e1c6443785bf0dad2316033843702691af604a86bc917b1b8c18e86f691731294459c6c70d3d0ad61b684c1101e204c41c87af0b8e19ec15a48b186da170e2cf85c28cef19d433b87b28f7f1b7c3df477386da1dca455c1cd03960144050489f8f9600fa44bc5a90b9d21d636384ec8f2b0df41c780308d7b06c43b484be8317005c0c54303a0ae418c30f906c83af167c2e287951079007600e86dd11e5007600e830303ae234c43a916311b222cc30e80e901621af4458866b067622e4327832d1f4242d4165907490eb234c44c80e9011a225c46d889f04c20cec454832d10e9225e469858b01d202c404588970a5205f48b188d90676160c45588bd04c2247c2b28956917b02340458fd71f9a0b1c7ec4897917a225c13088c511b7458c46cc0b1011e023434686bd167d2316047808b118a24aa45ec9110a8e023c04588bc912f234c074808d067621d2449c0e5113521d682c8f890596422a0ebc303113200740eb80b1011a22dc45388930aa2256c44b833b12ce199c43a895291a3154444b489381d2023c044808d0116243404a889304c2254c01f88d911a224c246cc947121a0224014801501fa24641d0833b12ce0dbc1968eec912703a4044808d112523460be8e971d5a0b2419d8eae911f232407588a68607075c447830291273b4c74e82c906763b52447c58b111e24743838922911f224c447855b11a2235e047808b0a9a150246ac8d51d4e10ec75148d5887a10fc7d2488f9126007419284d111a603a4058833b0b020d0c0fc888e91a7009c3c4824e911f023404588ab11a60cb4180888f023a3e32449c4d1003a03a405880270116224c2bd91630d7a093c19d88d11156234c196891102fa22a2469d0b11f3e0b2c83948d191a224942b0893491a315742b2894091573fbc7ba82cb1fa9224e26891630162023c045868f0b02151200ec01d11b21c1c472401d83ae238c07480b1011e00a404588991126235c294817d0b162354455854f22c61af413888e50b06159400e900b09ae3ffa455c899112605f4455808f011200a400a808d0116234c484855111a20254755826111be00fc46d83a116b124262c58899112622ac472817d0a5202c4044808d011623542c185651fbe3ae4130809511be225c46848d7811e022c46b88c58a8e22f62a187438d1e458a0ebcb1b117a2c6438581d7168e22bc38180fd0d4a23143a1854f12811d0e3a186f6918b1c2407e8089011624b40be890f04c2253c31e88c51211243e046808b16a1231604a89148e871bcc191890f0e1223143a1491596ae3ab2462c08f01120054046808b125a23144a7817d05e22c5c75682771f911d0e384808d01161d0a487c709011a022c1308743918a0bc47eb817d1259075e58c870b168e075c4578703122a2504381808f004a0054046808b121e049c2a0854312460cec2ad84950d321f0c44781ff06861bcc1918637022e1d0a487c703128624d4487817d1235250e384808d0116225c496894f02fa2d5248dc08901162c9248ac7031235225e04780890c7a116a43ac32d10e9075e58c8b4703ae151c2a88915115e0984046808b1286225c5a849438112023404a8ed30da23b7248acb19168e075c2a88547011e02240148015011a022c38488a3129e24544968909007e05f404a83a112862d661b78eb0964b02545928b578da23aea5aac26116a33f5c3688fe0969f1fcc5a4c81109752d1e44c81d6968b09848474b4390221fca5a0c55908b52cfe3348638881701f41e1840a967b3ca478c81a51d052c96047808901163ab47f4843d1fd52c6638188b8960b1714581c8390f552c0614880e305652bee14882b291330c94044808b1131194e36186529277153c39649058cba20a44aa4897912e05f44824913811e022422d48f78b3e17123a1c8f704c20cec489874291ef023449d88f7034a069c79348f7927602240468e8103463af245ec08f0676026a44cc55303fa0732448c4130c41221e2cf82610c4521f6209852c81fb023c045854901f921e643c889110fa03ac443489181ca038c45e487990f222440738898917f1aec8b4489b892e13fc25e47c38d76047427f80e509ba457425e47b3897a0b5e15981c98f5e204a07ec4a70a8503a647b80fd01d222fc19d8025026604f409d8089011a022c2c588a711c60a5444d8afb1fb23abc18387c30f521ecc0e480df0e4a05a47de8e27017200d40378727116e1eec13b82b705f9072604588e3004a04cc09e813b09a2046c3a18f1b03923fdc7138b0105ae)) (q (ReplayFast.packedGroup 6 0xf342fd4df9937e1c0c4de4ab7971a13ec6084ab397ae14045ba4aad955a2adc2ae8ab2955b15842af8aac9bef0c5418b808d054d37ce045808d062d37be28e85030a3226c24dac9b50a16147c5bd49b5936a141c4ea42a7854e0aa401841cf811602240e74ded846e174a6f5c39106a210c266ec2f519b936b607f8dac9bcf1b1412685a90bf1378e19c8d009bbf17f42fc8ddd88fe0f3244bc63f112d376e351863f121d35ee912840898c321cc19c8d7a902f1e9c40b4ba386a210d25c9cba30c1e18545c94ba398c2184c5d14dd98366066268ec0e31a393756581883297fb157c5fe47c98a921f226e9c391098d37462a785909b9f15942af8c109b97237c1894dc784de0c624ccc2f105ea2662604c5651811371614880e305de45640d74dc18e06283a6dfc5af045e17426dec6c30d3d33963628ce49b6b015c266483b9076170a5a4c36d116220ee5a4883a9b471bd42a98da29b630dbc6c74daf892e30126d6c1f903a136ae3858c4a921f1b8c4874da9975a1c1c5c64da780b60e7a6b3c24d1acd369603e840c9b47066418c4da181ca26326cbc6810d0a17da15ac51505690b5e16b84c09b1f03ac33e89869ac3358441d4aa395461c0c55045898bae17441ca85889b170a441584d8796060ae250dc5130a1e286a6c0c6c505d135f62568874946b28dc51a4d7b91be34026bcc2d719fd35de36885c49aeb1b0c1e184ec9ae71a448b14d7183fe164a6b7c5a10c9e18826b6c095088933563858cd4946f1c2c51b4d6b8f5e0ada624cc6b0e0e31226b4c31d05420ce418a4d678d8a34026b2c053013d358e58182b68cfb20ec41e87af10220adc33e84be9ac320442604cd999b21c1c3858bf8946b293c3838a349abf1e9c68e4d5d8d8617da6adc35708ee10c2410c821075933f667e84f49ab31b0c3004bfd8ac22ff26abc60f0c222e926a8c2f116193506066810e9a7b34f44288d409a9f352c382870317e9352e5fb870917f1351e36e8d459a7a350669f87050e06314a69fcd3d18aa1c2462b4d3d8e0e1c343858c7c9a7715442c84d39805a006c08a4d37895e00c269ac12f09e934ce408883a9a5f143c2898b8a9a5b1a6434684ec912f0e1c44b4d2b85ce34a606981989a4f087c2ea4d2590d61e9c40582b30cfa12f25cec6470c9e2e72691c55f0ac22f324bbc0eb01ce25da5b5c5030a322daa5dbc4b10d3d21265db88489817159460544f7896204c427b4a7594ea3932411c7a91045208641084849a431a0437b4c01980205d25a1c2931685347e1b6915497372e6c5d14d1d85e22bea68dcf451ea61c047a74a8995121c143818c7695132a2463d4d198e061c2456a4d1795ae1c145694d159a163446382870915ad343e286850f1439324e64984c0842f085c1394d0d8e062932685cad50e062b4a684c017032d341e06681169a0b143428784f91701270628189c099b32f943818be6946f1c0c51b4cd58e062aea64ec7031319323e286850f153d249605f892484bb077412e403383ba00ca518c0cb146103c602280f0986b11ec66a47f586921fd255fc061157d1cee05e873a952b119c54a420b817e082a094c1e3025109e623f8278965730d4647490983be242245cc6a5117129163028a4492b302ec59547c3892e1f0a427c0c1109d24e62318cd891c300f464e484d86462132461c6031065195631d86549143014c11d4433886610c425383510999222e2f288548907020c042842c835b230c24186f11a0a256404180811a0e24e42cc81e70d8207f40ff88e11142222c14882ef035a038c8ac4d078e0e257a682c70312bd340e112827e90a307f442e44838e121c1436e8964882b1054112848310a1340615082e499ff039c44d48cb86c6212a461c8cb118533f643a872491971c1446540f1897203c2001c003048533ee34d85fc99ef16ac31d85d099eb1a741744cf385360c7c18a4c01827230040bb485580062152678c057022d33be2a784c899db1adc35686b318e933ae0ae8e0698bb1844305861518b931b65cd8ba10c8a2e9a5cdc6490c8e2e6a5dbcb9f228521265cf8e6d109239c25cfcc6d176d2e4630186110c1e2e7a510cb9714422e4229cc0db0a7108fe1028289047d33a602580cb02d20442673c4a70a7d339634f88f119c716d40184cdd934226341788a0299b30d2421d841899af0cec18e831899ab18b45634cd385120b1c42b4373808e0fbc2e08372999f11e429d857e999b083c1274cc99c12095c7994cc180aa027265fce11029a3c5265dc4ff0a0a142c5f2492b8bca24aa65bc555099932d60da809e996706d40cc44bb893212ea656c53b033132ae0f184d90245329e3c5839a99470fdc6d94ca18a96116a64ec1a90172026264dc5cf192b1a64266482b8ada20ac3ac4c9390261ebc15c45718eb220ac2b84c8f991e43bc1ff90f0991f0fd41fb9100986b0f7c1f583e921f5301e6038c6d1869323610488589917089415c8c8796061722636c3e907d60f948824c35986a301a632c283245130de01a88ea986b01ac5db4c0780d601948a18e6500d601948a18e7100d601948a183e11cd91d567318e5d07ba39c2057c0af0ea92eee733843f1c092ede5db83fb07fa44025dbd0fd07fe43fa5cac5a90ba117fe34c868d09e517ee2ff868d0bf52d662aa872c96af2d5c7e081a71d892d5e0d481a31d65) (q (ReplayFast.packedGroup 6 0x29963818a6486bf1a6429f854306be3892820c479085d40fe34e869109e140f688684c68f2f1e5c8b150338646060a818c323205f08d40c1442b885614f251ac6dd146940b625884f2921f016c3e8432186420c543448317011a243c31e915aa057017495a502788760dca812c1e309aa3ee2498c4711261408e23284d712614086235834b0761406e06381d30311086e8d6826d043618c280cc0d3195922b601b88ac964f078c5935017868e0f6c80ac4b906e14046316866699cf152467347ef90161fba804c2cd215d30de05b8c36a00f1a6c34682e8a00b0a4c38c5003843209ba800c5510b31128e2ab84a28e3718fc38d482f8a8e20ba0c8c54d03213f0618f8fc082cf032c0b3445980be47ba22bc4590de2115a11fc2c7047d3ffe1f8803b00e13ff62d983cc9ff7173c6df87949ff303ac3db4ff780b20e6a7fac13b1fe70a7c15f47698932039425e876922e537b60978172929f0a9415186c5129e16a476387951bda348a7f5ccbf1e9a39340a08f92965718cc3cf860088bb0224047845c8eab2cac3aa4fe9826213cc1e784f09fcf04c41744fe588da14ac5a84fe19a463e6a7efc12b05d13f76347869101b93f6e362824d1bbd241e2d683830b9d23fe6128bad09f62fe2444c0b7120d221644485190a3a2212444c8890a3e23fa7ecc1c710f605ba5e9c69b0d1a0b9a5b8c32517a5274e5b8870313a53cee3548f3a8be317c434f41c5864a07f40e24fd7893212fa573c6c50bf92a965738aa49fab1a5c1724fd380b20452617c2a522f930166e78c05185d38ae3638e2a9ee733b47b94e2f84c209ea417c575105d2c5e8228ee904ee4242570cae11c5e2c5c70448d391a6188a729c5a10526394a7e8c3ab18493f363d7886f0dad3f2e2ba85929f930e0c25484cc976f1b0c5db43198116023418c47d1811e1f427bcc5fb16fa1d820c8c1911ef122ce25688b29bf72df46fd4fc584c20c124acc04112b13f0e10882729f830a6c15f4cbf997e05640a18e1e9f7b034c09947d186a200c232dc65b0fa61f427dcc0c502452bd609a82e895cf2bd428c8ae69e7733b479d485b850a0c0442d43cf88fa0f3a7cfcf9f15052b4626c8ad09b5f13d45594bdd853222ca436c86d05c52ba67128542950f2a1c6d78bdc95cf2b9c574850f15d53ebe3628d230d3d3e9e01b80709bdf0d3c7c549b59bde26d27d0c2e901ae1a7a7cfcc7b04c22d8a723c3e307fa391a7cdc6c7176d3e3e2e8869b05793e3607b80309f170a7414f80309a470a8c1528030980b158460249e19a4627827c4c55d17b13ace36384b1054a1a7a5edc557221a00c407c84c8954b2a9457c49e1979e15945ed49d59d6627842b289d493cb27942ae89de9f0b033c068869e9de71aa47794f81854a0b9256ec29305222b72019c20900653dc62438f709ef312d429f4f738d56307a7b8c3690a1a43d25e9c5530ded274e4e98bd30a2a13ec4ef49d397b227442848b769387270c27e851713a52f4e5c184ff137d2f3623e840c9397142c4e649c39386142c5e649b99372272a5b8cf731ee2145427f8b8093b32fd44ff84ff184126e65b889d909f626e25bec6c30bf12dc628a84ff16f9272e5e989cb0a122dc27bac9bb0e0a26fa7b9cbd7139e14245ba4f71937a13ec4ee43bb87761032643cc8705613d8e381898c951f1c24590498d951e0bcc4c64f57826613ca7aac6a90d5a308a7a9c6a90d5e2c827a0c87b03952b26302860f15913cee3588c1c9e6b07ec2cc4f31869e0f42795c60718e1240660389009e4f1b2c5444f2390d61b5a790c1fd06420ce41a14f1b823a3e4a5a7c59f169d075e14881d69e2f01f40bb4f119d9a0af2776c36f1dd93c3653f822515a53c065d6870517513bf677e8c429dff1c146104efd8e0a30fa77cc55b0b253abe75782809de71acc35a8afc8fff1e4c3ff483b86da184441d4ef19a8e3bbe2a991609ddb0db45b44a87893212745eb49998aae13224c2c999150e0bcc4c24d3f8dba34fa76fc3c90bed3b7634c84a91bbd3b66361869f19c716cc6714b4f8d5e2d3a76ac5b5049617f2769c21f17813b461bf84cc9d9b08b411980309d8f1b1412685b3077a17f2762c3c10bf93b061e184049d7b1b1c8ba47998f32123a5a7c29105e21c645a785bf10d20ac42e086d69d77145c27e89d48a5f14bc3d24b6786de0db45b34dcb85220bbc6bc48178566205c26e42b581ce0ad2680c2a11b96340275cc36d169d3ade0bc81ca9d6b155c1064c038abe15846014eb38abe15844e94ab7956e150a757c7a31079075e11281d69d5711e42bd4ea780d62942699c4bf1a66170a751cd330b913a7614d91809d2f13c4279857f88fa15fa3d9c29109321eca733c0510229399635b8e53892e2d3a724c6bb09b938fe240857a9c73035c09b4e31846a174a715c4af0d3d38a68d887e48a5f45942974e27871e174a6bcc0e71af1389623c84309c370da48aa4e078b52381a70ac3c3081938362d485d29c0f0f0c6ae4e058d8a0f0c2fe4d3f8e0634fa38bd1df0e2d341600c802f0735323e11b85d697cb16bc11785d496d72f9c28e89d0954b2c1c2868aea95332a6454f8ab90a1a2aa254ccaa5191e146454c4aa5953a144c5524af595ea144c5744ab788f21602559cab71a0a2dac5594ab797ca381455b4be5979e2f942838b6c9c0b13f42898b7a9bf7) (ReplayFast.packedGroup 6 0x15ce24c85730a5945d606c8196a2e712e41ed89aea2e31c7c19281128a67111c29990b091231684448431b892e13f425e4317811e0234045831706361bd434e854288bb18fc22e51698112022c2ab90be8efb1df44b0c70912c111762aa839108b925863be870312c145861c5820c8e6b153c39a4cd7863a0c62221c44307de11123bed15d011a022c36091630efa1a4466b46db8db638ba8afc31f003945764ad870512cd2d5e34d85d291532d5c454515984aa33ee3488cfa8b0316048abc5470a852cfe058808f011a2cfa8a5c1a503dd1df600e808d01160c7418b431f811a022c18f877c8b1318fc2c4504b8d1a1a4482551278c7e173a64ac5550722325438d511d806206546fb4421884215dc29e4ded811a023c01f4aa599522a946f44d4d811602d268bc70315a92b263818a00957b18144fb4aa587ca373254ccac9157a182456049a9877e13ca092c0c5024925a623c84810c61073e3838b22832719ec158415d832635a2074c15d039e03a44b480e713521c0c0ae81cf01d225a407388af13531a848a589a894572d2c81049a98d421bb48b089e892d31a843538d170a2e2a620aec6a10d4a353a074c0e902ba073c54c81cf12d21a9407589a9145525a635286a70d4225bc4ba89690e0625da54cc6a70d4232744c5415d82ba36624dbc70517f1073e0e780df00fa05dc0ff82af8d4235120e7c0e9055e26dc51a80790a1a09546dd84b9039d28d63768a5a839f366434486a10d4a1a9c54c8ab31d7a37a455283ed039d26de06f911d02ee07fc4db42af81d2366407486ed0d421a9435382af22ae095c2cc91271a990abe42480df0d421a9435382af223a05dc51a81ff15322acc1788ded15490abe0748257055e35328abc6810d421a9434381ff02d613cc55942af8dda1a8435286a7055e296c54c5127855e2a62892cb4b00e9447e8e487d8a02f11947ffd12520410d3605d9021087a0d3279ac1e11f71336605f8ffe946b1a8435286a716ea2a7c0758a1c938f03ac51749b7936e1a9c35086a5153203ac51a49b78d421a9466c41cf85e22dd2074c0e9039d143635186a512f9073e36781cf0d423c020e7c6cf136e073c35186a10a1a271c5b7cc6713cb1c1463549c7936e1bb435086a70c222b4c62980eb1e6a292a4dbc6a30d421a9480b41cf8d46073c4e385130a2e26ec30789b6938f1a8c35289e50a3e184c4e349e58d461a945b7860f16e5073e35186a10d4a27940e7901797da2fd43088b74839f039c0e749e58d461a844f989ff0c2226f20e7c6a10d4e262c28a8a9e81d3405c35186a10d4e073c074911f22a6449c4f251538d461a843529134a2971c1c50151478af2164288fc6a32246145c88f89ed228718244f85127a24e2b0c3018ad2a283262c11289f294571a8435286a71552273c0718a2aa26f28ac0738a0ca23f448c3078605223d44d65f68bf50c062fc2893c6a30d42279407389ff0c0627ca88fc51713ed03a688f86850d021a1c1e185f70bfa13cc276824d090203a20e7d01700fa223c36781cea2471a8c35291230c12183c5f451238d461a9448ccbeb0c0a2fba447c3bf0819073e0e79017223e02d20e7c0df0dda1bbc35086a50d4e073c447891881d302d434486ef01d1447e340868700ce01ac27940e9863203a2521ca430c06292a80bc0df0d421a9435386cf15622f5c07380eb13ba28bc80b807d223b07e40bb50178d421bb43528f351565279635086a713f2039c56549d5808a405a29bc9d513ca27aa185c29304c20c2a1aec35d0a6e2cd288bc6a505d23e8445c8134a22b014404f4dd38aaa374a7f0cfe10061443e240847903d9440635188fb08a62b627bec1db03a6077c7be4a398c1e28e287fc4a521f31b1c09784f2a1e71a9437085490ded43c62a38553033140f62ab903ca1d3012405045e1894a178282cc93b0a9e3efe02c84c69f77454c24b915e9e5b0cb414a830491933cb446481a71f753cbe31f85d69e5b06a44644f1f8e0a280a78ecc1d13f213fc5f84ec38d863b548248030911711cc4454ebf84ee10fc82c4eb1816e01ca756c555099d251e4a381a703463b0a4a3ceb103523efa454c9471d11228e454870511452d7678e81a51e59251e79781a51e3d232675f81a31d5922de4a388b7044a2322470c0b9035223845ae81f69c3f43a470f814b0292393270fd0e91c32058c70f50e982c2057c0a38f92a1cf00ac08750e580520e72871c703115f1c2450048a7915e229a870c70321bf1c2452650cd8192048a865cf85021d43260648188a17f0c940e650bb843209b285ac4790a762452858c4791229164e2a78592a15f14a40cc50ad89ae1482853c03500e1429638489baa147280c38289fea13f005c84f50a185e2262284fc02d0739426e4ba870912e51d3e0ea813f0e9e048209fc13f1d3f05247414e9b9d360b1c74f50998a9e079c2cc50978fc21cda53ec0c114f942560698134a11b012c08a435788ee0d5c138508b80120ecc842c00b2107004442c4c2b87c230aa840c4750cbd41fe2128366a0fb032c09b507b8aee164283bc0eb15f541d60978174a0e70a441788d7894cb2994531506f88c6124282dc05b0475416653286dd14c51e5e11a8d73057a1bcc3cb50539f1600c407982bea0a30a6c34f504f863e0b02826c07d1c29412e15e86f30ba141262d983c90bf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b416d8e8503ba035406b8cb1195e0b8434f8131058a020c053802d0bda0ebc1ab82711d2a3a2c230847d1d1a3a442a2883f0a561c04499895504c60cd2056c0d701aa00ac6588caf049e02b474481298bda17d434f40ad995e32c406b80d50056093c2f580d31cf2029c1d28437024202b40ef8e9108f204a47454121907e3a3206ec41f05fe46e2056ccaf196217ac06e8dfd1d2a11cc2ec8083015903761d291ca815b463c90c40a7814e3a543a7825104aa39f46fe91d11d19029e06e8e890e9e02b4053802b0c860a3474281211d160d2c09482db1cee3a0c12a8dfd1d2605342ee8b4a82533a2412782510bb2472c73e8dfd234e3a4a090c2871d020a34742864301ba3a24094874f004a00ac090824f04a2472c73e8dfd1d2625041d48fdd1d1a008c644412182520a1c740862f051a3a143a780a7196232bc16282a505b60b7434f8e771d06036c73c825104aa39f46fe8039029a23aa06ec025003e47643a780a9014e030c15382c5054a1d4474282db0be239dc74180dd1d2a0a1c74087cb1cfa09546fe814d0072249c09040dd805a17cc1d784b109ee03723a8c2a502521d3c0168cb1195e0a341428e951d0217cc3158f9b075d17c617f82a7058a1d3c05480c305b639dc2f88dfd00ee39ec09f81210ea2474c21b847f08fa3a54748828712123a041888e788be33a3405482a70e9e0b6c73b82c501863a0c0a6812122721c9c7e082dd054a1044016801f0be23a542f983af2376452425884f08be304a400b802b0c861954892823b10390a9e20881290e9e00b400b801f004a00ac6588caf049e233c2d881ed0bea3a5432a86390c7a3a4c13682a71eee094412a869f1d1a39f46fe910d07fa00e449183a11d0d04a63a781291d2a0a1c46f8e8082531d3c061802b086e11fc240847b1d1a3a247488e8b0252093c16291950be239dc26c8b27227640822f8c02b0e9e04a41278cb1195e035c17082db1d0a400c8eb4129886e11fc744847b1d160d2c2408e911d1a1d3c05680c3005a005c00f8025196232bc2ec8e9307c60ecc3f291d302520bfc15389090bd6036c73c4129886e176423d8e8b09023a4423f8e890e9e030c01582731d020a14742833b16620b140948e76886f007c21b45eb8bd617c23a7c025197239fc74682831d020a24742828b1d2a029c061802b196232bc2408e910ebe0cec19f8273058a0a9473d862b0b1a3e8416f874f1ced1d7e1458e9508f63a2c23f8e89069612047488e8d05063a041448e85015a030c17f83111cf224243af9215232a46a2314c47b0c522b1a3e9ce8f02ca3a0a2b1c5df051609043c788070fa6158a8ecce8b08ee02d28e8ce930efa474497051d7850a3a028e8c47f00463a22892c83f224a01c28e7c469051a486a8e1c47f238519967468e8f107e39fc744820512561e3c40380771cf619948c551cd817a058403851cb84aa17ea8e3ce93004639f28e1c77d235d3a7e03b8e9f1cf544961fd8e8ea057006c03f483f817e030441f4c3b87b230ea528c21904e525364a68dfc907f39ec03b8dfc903b00e473e47f98eb21fb41da47f18a9e1332394c2c91d05197626a8e8e8ac70a2c230847d08ee19747488e8d1d160ff405f8cdb0ac6124a32bc5dd07d644941da4445817e40aa1d7c47f04e1000e1f585e30005008e232803907fa08fc39588070e52207439087f1239202fc0118e950cde177444084930922185c1058181068e3a2c22284790ff23a4441f85610cae197414383ae8047119401c83fd047e1cac40380bf09023a443398022905b118c1a4841a8ccb19bc749461988fe199203bc2551d1e3a3430c8e930efa019403b8a511d1118667498e8f0c320fe474646199d263a3c74186d51cfe3a542ef82571cfa24b43c7882d1eee1862813c349204d47063be85e30bbe3a245288e94a37f0c040c651bd827a051c0998e76a34b134426c91a489ef32c4657802b01b213dc34f8f9b0d86093a27bc02b011601a42f5824f237644c427b51bb811629420cdc19b1d0546e630e8272a36b177c74951af80ca02d25a5c3eb07662d2c93b51ab810a0a1490d488d91e222328d4c3b30bc63a4a8d3c0390665469609d8e76918b135c747423f817e01ca03bc0771d0e0d1c11f40778efa019411f834b1d164b7c11f834b1d16465423283a51d2a177474186d500ee0ed426884d709a639dc748816b027204d429986c104aa035c26485fb1e3901de741866f0bba1fac40e8076847f465411f8e950bba220433787eb103a01dc741423fa32a119411f83b109a2135c2698e771d2205ac24088c4847f1fac8d18e8304ae39f412a8e7f047e468619f8e8486bb11e41ae519f80c24b1c42c82470022107a646c08519194676008892aa33311a47464cdb810e118c66d51978926161c747519587c23a3a8c9ce8f07ce3a4a8c7c3e91d1d3dee2328e8c9eef19bc7464e339c6639741f290f49c670f641ef8e6a967b0af48b78057022123264648b3c96332c64719901d029a3dea58ccb19029e05947bb518d92ee27427adc4eb0d3d25e64bc8f5a9ec346347b0843f1d194636220843b1d15248e05f892320dd462e232858f07c2124a8c3c059022d41be21d906e8e2b1a8c35280190e29368605f83fb09264a74038450d80aa1432552caa507c60ff464c4a0f801e0ec229ac535238925de4bb8da1141d) (ReplayFast.packedGroup 6 0x3a4c73f85df0c86021c1ea8e8b08ee17ea019c47b235d007e0198e9108ce20fc1288e7d0072007c23f8e951d260ff433780730e56201c8cb403388fa007e3be92e0801716ac2ea400984be3a247bd8025003e002474a800b22623a42004ce8d04be3a2406e8e7f0bca048406d80331cee029c00481d51cf601dc05640dd9d1a09546fe825f1d12007c0128251238e02d206dc25f1d1200cc4628e768017066c73c80db01b2097c74480331cee00ac6588caf09b204fc73f800b058a093c2f58e9504a209547418e7d1d2637f401c814d0cad002e09f8e7f01ba00cc73b81e304be3a2426c819b1cf2036c06c80a7018600ac6588caf164e1d643f6812124920214043800b1d023a2c1db83110bb2085c127862f05ba1a7a06ec1211d0a097c74480c3006639dc06e8b270eb21fb409f8e7f03c613640cd8e7901b2029c015924900160edc2ec8269049e3a543a58701124104fe090825f1d1204fc74a85e5006639dc0f184d9014e002209fc0331cee078c12f8e8909b2029c061812104d2492409f82cd234239ea134c19b1cf200b40158085010e3a041348e8a827f04840198e7703c6097c74484d9014e030c09f889484d311ec3168273032a2cd2004c009210a0eda0cdc2691cfe00cc73b81db014e00940908271235e066c6fe427184e23a540198e7703b6020c12f8e8900be029c230847b09024b1c7458e911d1a1fb41a584d9232a0ec2138c121006639dc1348e7f04c6097c7448473006639dc0ed80a7010609a473f85e510ad09a609080331cee076c041825f1d12029c7468251050e095473e8e9523a237f2132c3a91cf1098e1658e8284bf10dc0198e77014e030c230847d08ee3a447458e8d03c6021c41f8263112a097c73b4263806639dc23e865d1d21097e74f894c81bb00cc3948e768067007c0128033016902b68ca888b1bf900ce0568e7f02420374740820908c2034c73c8083014e00cc744847d08fe3a4474a81df236a2162019ce8d015a39fc09080dd1d0211840198e8500c2034c73c8083014e030c1318e95090211ec7488e8b03be097c4aa91df2346242457687e284c7082423080d31cf2029c49585e50f1e32343f681df04c63a441a584791d15063619f8e7a81bb11840568e7f01a639e405380dd03be074c7488e7b090211f403b8e951d123a346fe85e5232a215206ec461015a39fc03080d31cf2020c053825f12aa486c96391df2346485412380dd1d2a063423b8e891d1a17948ce826388c246541d9418d81a639e404180a708c202b473f806104be477c963824701ba3a5490d9215018600ac745818d04e60bfc4848e9108fa3a242f2834b23260eca0c6ce8b1d2a118404180a700c24b1c123921b249e48544aa88290c3a19540c6852b1d2211f47448e8d0bca0d2c32c83b30912106a0c6c461005a005c20f841d06960d2421c8e891d0e0e741eb84031bfa1f4c93b40dd88c2030c015847f090211ec7448e911d1614ac484834b01b900ce0568e7f00c2034c73c8083014e030c01581dd04c6048415391df0066118423f848108f64b1c7448e911d16091c295890906960c04138841e80670a9c8ef82630242034c73c81dd015a39fc04180d701aa029c0158cb1195e00cc2ec82651d120634740826f05b618743168e911d1611c4295919e831b077405380c3005a08241808c8d18ca063423587870a523a2c9158b350c3a09a216dc26f0c5618b434f86c30b020e92019c2a723be098c09080d31cf207740568e7f01ae0354061802d00560b8419a80331d160cc413791331d0214a48df4033805a098c19a82db1d1204840698e790106029c0ee80ad1cfe018406a80d705c24b1c123834b0cd601846588caf0c3a107c29483a50d3e18ac01943a589d2160a19ac2630242034c73c8083014e07740568e7f00c200b406a80d705c24b1c12382a723be030c0158cb1195e3a4419a8e8b0a5624241808e8104de18ac30e869f083e0d2c74484eb075d0cd673c8331166a10c42a5853e8663018430e862d006700cc74042e1996232bc1708e9108e211b47448e8b075e18a47ad42e185b63dec74442db89ce0eba153c2630242034c73c81dd015a39fc030808301ae03540538cb1195e097c1538e911d1a11942318e891d16139c1328356854f119c74642638242098a138c61d04de3a02131ce9501a639e40ee80ad1cfe018404180a704e20a9c12f921b100a485413184d105b63a242f29083076d0b6e26880d31cf207742738e911d1e1c0454a8e8c84c7034c73c8083014e07740568e7f00c20a9c4aa882905b63a448da8701014e420430e826285b702b473f80d31cf2020c0ee82a7005a099c74485e519a63a0a153c0d501a611d4239846f1d223a24745914906ad09c674a80ad1cfe018406985d904e21a3413191990c3a176474a8e7903ba0ca404180a7005a005c00f802b12aa20a432f87011d2210dc23c910f0c721bcc6fb826c84c7034c73c81dd015a39fc053802b04c509c62ec8e9501a639e40ee80ad1cfe035c06a80a7005632c4657869f0b62098e1378e8123323232056c12104e23a2403180d31cf202b416d8e8503ba035406b8cb1195e0b8434f82c50106029c1538e951d1a11944aa826303ba029c01587e706623a0417f862b04e50a9e0ee8083014e3a34143c47304aa37f41f292190bba3a4a138c0d31cf2)) (q (ReplayFast.packedGroup 6 0x15ce34285729363119461d43d58d860f5230cc5f30c3100ce047803292db155476844218a8e10824aad12322a5253605b90a6929300d475849418d86412249fc47b202124ce0a290249263134c49841a38346406a474c6cb11d124b60de9114925718ec5244927894a4162491c54f099d24862388ad092130a947d049058a8e368a47cc017146123ae3538bdc91671b8445948e98d523dca1acc34f06b213322b0cb79170e15845c2482b90563ee246ec76108b5233e18e8df68427015c10948c58172452a460c10f022601643e448ad83b6433244ac33d0ded222e3478cf491070794380890484c7098c71983e907c20f6c72d426384c6220c1fa83ed1cc1220e87683fb1cad098e13190ee8ae71a3434d86930ae5042608480f919c5105e2a88416837706ec650487f881e2c4420645f78b524c4c2fb481d903a347a42cc37b098d215e06f8eb690ab0934171483f8a163c6a414ca550dba2b3a40ec93f101d1af61b7849701ca1af2131c26321f906ae07581aa900b1714581875c8fd731040be8a4c8fcf1f9c638864f18ed1f9e323864918dd1f4e63a8c7d0c8a31ea3c7c86d02651d965ec851713bd13be334863085ab155426340fd894e03f437086a5127615d4417812720b2033416a835109de165c392817b19fa0a84672879a8ebf13cc0658f568ebb0a4c15b47519b0e230a3a7c3230e6735cc15e46bf86720a8435f400b8c76002a394c29510bd1c5e0208371212e02620c9c225106a1e9c0c985c48dab18443078bac8cd72d9c5b9836b175d19960ea81ee8cbf167435b867e8cbb0a4c6434659870e3cba32bc06b1bdd194672d843d1cb118be46a8fa28c5b0be41e6462b803200ac0884629805600bc6828589073d03de08380f719c5188e02c8b5a8be303ac64942078106081c38b88e886eb170403a8b4706e917b60ab8a7d236623322f5c0c71159179623688f88b73034469b45818af2165a182c62311820c122b9c2f907a1158e6028c56815302a462e85630c26183462d456398ba158c633456d8c7a2d522b1c5bd18ba3caa2a2ceaf0b89144625284a91fb5143e7fd8dbf0ade1e5464744f796ae4602275c5d30bae1a6c37982c087270e4c65b44e986460b0a237c5a91c4d1166191903300ae45ba223c3c3083b09342fd43d58b663b7a180d0b321220c047f843b78786250a1d9c299163a40ca1d7c3c309e90e96016801b021d0cd619a80e501ce282a19aca2901c62a9a145ccbb0516145c28e8bce80d3023c03492de8663023c23c80b48657292c0718ad2851732ec6088cbb0a222f5a12fc25f05160b34143415986563c4c7c881591c390cae1958e0f029a3d2a195c1430282392a188c55d1845097e12f819885cf2ffc2b08c28833303340cc42dd985a300c620428b8516033416e819885c30c741a142dd8516097e192825e85170b8c12a828a859b095417142a78d823512145c6c1082209a414582a709960b341328199238a0a947e082e70d8a0d5c2078849137e26cc4de89b1135e25b44c1856509fa0b6e0758572859b09a415384cb05161b041628eab0a6e0b6c166427184e227a44e784f913b90b6e230847b08ee10144248daf110639bc7da90eb22123d9c88180c503c20a3405f8458859b0b8c03482cd05163aac3ae917d238a00b41528325085e2cd417385590c7a3482153c2a705170a2c3a542cd998e21ca153c6c1054e448416642a7888e112422586c1054e0b9c3628357059b10344248df8854f1a5c34482a1054a070c0ce832503a10a2e1508c2e850f3fac09082871e1e056c70c4287829e0514704427184e23aec4e242718a1e2702134c68f0d3a0b9a132c3250ca1098e71983f11cc5097e0d98342848f0a0c64642439c3e2c6211fc0eb12a6130210bc3851d590826346868f0b71066e1308f2c831b3d040b74181884a1e020a8c0cd1bb104fe34d868d05c9048665f815102ca33aa06ec13d02262b82002c467017610f429581890eca477c12387330832001404c40db81820caa056c32322dd02a65108a4517222ea2053c6630cd211ec31b40778846019e31e81ec80470a6c827401f80760fc411f400987ca08fa001ce9300ee37f43be800900061df42ef85e31d2a3a9c74440038006019c0348e771cfe007c011826311b9008e001801f0d82252474186d51d1d007e001806b00d2019c67d8d81000601a403b8dfd1cfe019c73b8e83029a0b2c0b9887e80071df403b8dfd0006002673f92e104a239f40048e89003e3a32004c0771bfa008c746400380063a543be80b5051601dc6fe846102420024744847d08ee3a347488e8b0cde0ff466d856303be07941048e791d0a3a0418887cb040a39f2004c3eb10a9000e3be80771bfa3a3405a883f07fa118423f847b09023a247458e910302021c3f592150fda468c3958333007239f41288e7f00ee37f40048abf000649dc74282c5237a063203bc12104ae39f412a8e7f040a3a4c3be80771cf6019400491af08c2029c054828b05120a0c7468e951d0a3a048e18033090247047448e8b1d220f8c1a5858d07661fa43f588052346090c16291a50ada14ac13240a79d261df48d7846104aa39fc03b8e7b014e3a548e184811d1a3a2474883e30bc6076484540a79d261df48d7846104aa39fc03082571cfa01dc73d85df125a495c053921b03b23a4423e8664814f) (q (ReplayFast.packedGroup 6 0x1b2c10986d4883b38743078d3f1a1a387430986cb0efa107436a49e785420ce46958d688a3b1474607850b13cd147628e850313b535f603e81ff20e934b605a83bf1b49111e1e18e05088e16c49898d2c962315d46be4ae781f600c2133c1ff0bd236942cb826707722c42170c33905c1084e362824d1c3e07fc3be8ec715ce01f434c86930d0a0964109817686bf151c37086a50f9e1e2c46080cd1f0a16c41af4e1f854a3f7a70ec70916a5107605a83c110a232e420e4e138aee2142084c5570efa0422573c24d1c262b9a084ce0502121cb26b3c3391acd380e14c80ad1c06032c1744ae78d8a17e457383c10ccd38664848af49c0b09347024e138d8a09342fc86611c1d2a9e24b80eb154e12f2707c77d0169380e65d903281ef3f0414d8bc1045a08cc35386e30b7236f468280f70b6203ec0798df69b7b16e46de4e018de2131a257c4af1a0937f618f80b49bef0a6c18e8bc10466453c7e08df3819a04426f7c1ff200112b62ba84ac9bb30cec1324b7b8ac2157c2b28b7a9b5f15d46b846d58e061b525ccca091e011b565cc86d5175536ae33080b4923b198448e847703d932c665881ec886710cc7124ae181c62b826d1cf990ce23e426c3c69d109535de65b84c89ae705340a18e12866702fc199481785de205a328c62f0ca205345ddcd73177610f421d8ee0977742dc2208ee28ca319445dd843b0882380a6b9cee5218e10fc85c4d579ce205347db4a9ba2fa42fa4c1ca9f1306142c54d4d4d8152435a69dc07f04b134de12c804f00fd144634c8510970b46bc12c42c18c560b02032c06517092d560328b549a4701946a644b380ca12ca145c06505152b460328ad0842701941094a3180ca28c2467c065119d0426032810886630194198462980ca18a22dcc0650b71338e0328ce29a0b019476c40f780ca03da446c0651119243e032890e99eb01947d74ceb80ca44722b7c0650add3396032903c99b701947614cd380ca414a287c0650a1d1f4603287d097b701945ed4cc780ca3e2a65fc0651a4532ee0328ecc8b1301942c4479580ca1e5265cc065226108e60328238816b019405a403180ca00c265bc06522190c6e408831a99631d84300465f8f5e197a657c22501d645ac407881310721ebc15b82b90cf635da650c2f31e452cae2d88b2a993705f404a81ae91b70e5c46d84cc9927027c1b2805300152e5e5ba8eed172d10ae03284b3085600c219bc065066d14e60328f108a0b141429c4c8f8de645c251fc37f05a924b649681bd021e28fc0894c8d80ca041c7c64c87819604d2328c6511c01057e710815f1efd31960a681491c69318e1a3837098bb0c8c62dc1ff068507de31f81f6980f18f40fbc5510e3d07c60fb80a503e1240e74d8ea0903b0db42ce881c920302541404065980e1b74480870300ca240a40bc11d0522205a480c06512011d8e2a4876280d711941d8406580d601942064c4b83b207ba623c69d057d213626b90668f1b129c3c64105820a213434e8cef0d2230ee8b18d44985f42ec31b4c2d8c7e0e442aa8c9a9727155c2674b298e0636aa55acb5f0c222ca2557cb9318c6355c63b4aad955a2abc55a4be398a634bc5f14c29812a000a604c39f073618fc5ca4bff8e062ea23fcc7f902452f765c88705179f25844ad4b9192c2259a5c3c70b188d11ce23983b48d531ab43544b85a21a1332145ce2b1fc109c614582709243020c49044b58e061c245e444b3896a12cc01848d58de21652317c8d50c5e3a942208fac96f3046c0ea8f7d03c63f1a494c03d034e24a25b3c45106c92d5e28f850713b522a61d588a8957b19bc4f88abd13fd01ce0398949006e000a482c9050b29272e27e89ca96ab02348984b5189aa22b2187c30f22e92abe55d8565155d2d2e6048c4a968f157c2ae8b8295cb1a945724313863a0c4a2ffc5ff225d262602783a0895b12b42784973866a25cc075898895e7293c3828a4a933f30844c9c705184926464c88af3133e13f44c94af389fe145c57e499193222bcc2858af894e731d463e860318d51f9e53b8a7f0c0629ca0e3c7e7038d24d60e381d10a9a45f2037c037017a054c03747e7926a466a282c4d1136a2e3428289bc8fa71f9c3e94539936a27745c0851b182114d629c81190a6a132259cc6910d3617e23f7c45b19821152219c3a50865100627d91550fde100259ac47b12292c9e0b38598963b212c26785e9163312ac0874aff9ba61a6438d41c9839245aa2f0c4a50bc12b867e687b68bc3131c87f8ae10bc12bb603e907495c30d3c1e74ad1894a1cb487f8a31069e131a555c01521c928b623d842e92ef25dc8c68a2d01c62aaa54bc025021d2a46016801b022d17fe1e785fe8a5f05f424c852f0f6d286654b8a1901d62ce2103c347040d26068a8918692d72a444b589809523038c0728a90959f12944254a178c22292a4a9c95322d525d64ba913701ca038c5544975939e25d4075898a86570cac4ff496b959e285c073896a959f03ac07189a2958f15d469d4abf898207243ae4aa783920ada54ac70b0e12303a06ac0d502751abe0cb854281b303640ce46a98d5e1aa457f4a558c26311a524cef30d762c8a522cc05188528c607a8103006128866f9915a918b074c46244f7846a13da505c0c1231527160ff81769383151c83d49b388d62d42416c43b1059) (ReplayFast.packedGroup 6 0x1c245208ec313b610cc1c483791a7e1df475d86c307863b5401884b11aea2f562bc80b493b737bc69f49cb93962f5428b89da9d8710cc2f48ec11d7703645a7c70316422b6e5fb8c2320e62802520c43301b229040c5918715b634fc219807d13892b6e5a7818b1c2a1b0c1e18adb131129062198ec1169d28ee520860514752c4e06c8b0d0c0a2c4a75bc7030427084c3028c689d57129c8ab878b019a23025a7c7091a2e1b3c06c86cb0e06353c5448eab18d2308c24b8b4e95c705dc065817490b30a445714065996e2164087803106f6019242cc4c910b228c266dc3c319b5302e5fe8b4a95b70d4c7ab455f8b422b6a173c2e70abe302a43ec49910f935ee1ab8d7a861f0c3c08c82be9d67155c8b68eb18d860f0c252875f0e59323656c81d0820f041c119822d19193a962dc875e848b1a7414f8f56820f0c9c12282c3020e331a646c327191a331c15f488388ea220a160c29d0581371633c85c6876f1b0c1db4b53844a0254764480d8aea3742219c4331411183631f880c8be303ac16b44338c1a185421982128947128c282443388662822221ce350f15092e69b8e0c843b092c8d6821c886734fc7778ea50be21a9469f854f16a622f432088651d42185406c86cb1d561c0c3688d15151229345008bc915022c0404a87ab1b8a1fec0bc8433088631025a9cd3f1dde2d4a757c0d91d571c0c5904b538be22d4c75085f10c2a34fc752886501b21b2c3818d15164229345408bc9012a28046e2817908661fae3f58b609d4b17c45a98a8b8b5207a24ceca8b05ea2672750c77d09d61cbc8c08e9b87060a744f14e479c8e392c1f590c09d0f30cc2ae8c18971703d474045bf927616fc1e4875e8887104c22144338a9e129c67385430aee10ca2f8ce7f0e1217c474382351d3617c474380d90e162e2c7778b950c7e38348a88ea09d373a1c2f882351d353a8670683230f0a0b0c02c81111d3f0cec62e4e9b9c1a0c8c3be82bd0586016432b8cfb04aa212274bc179012242fa74ac9731d27044c00145f18d9e2824749821f1d0e16a436586151a2a1c0c6a286d11d2a17c47778a4c9d2b0d8c1b4912717913a4e5048e871c1a2e5431f86151d262e5431f8e0d06c603643658d150e0635143688b2105220b5c06f8ad903893a4e30a898106ca3a463658d150e062a045e48a4d012a03ac0014e8f85262a9a745c5470d5d0c6e7fc80eb06361eb2743ca0916a7184c30a8b529b7b1a9c371829b0f0a3f04116823301e6338c6de4d5183fa351a560cd5115813a0e1c0912697c73e1408849ef8b52250c1a78dde920f12c45e841e98722449a06cc0d90d9607a4327423f8716153c11f44eb846a13aa0f4c70903d108fe3be85af1d0e131a0f4c0d903d224ac11f838b13de03640f4877d125608fc31d89070dbe36fc5f1821283d308fc06c86cb1d0607a47458e8d9dde3512745c38b027a0aac365877d1a8a1cd442583a51d0a16ba6b7c4111add3a2642585af1d0f12a4742c4ab1d013a0e0f480d9047e2b241c585e883d327bc10981e901b108fe36580d90c9e1c2411f41e99bce1b1412681e9128508fe11f8e7f8d96353a11fce7f047e34fc3818c2301ce0bd444d895710262d843b783391ad20b84132817903ce06ac5264e7f9cfe08fc69f8703140231cc3068267175539fe06c877d17431b141268de71d4e250a4a0d1670b9d2236130817d1fc508fe36580d9047e193e8188d14847f1c2411f435f824e356c588423f9a7e0364446835f1282198c10986cf0556193c17a870317ee039c777823e8c9f273450089fb0c9e3bbc08989731ed5223636386a30efa1b7c2d5863b19ee24ac7378dbf1d02243c4468353054230ba1afc35f01b225045d0821313df18344f74ba18c1218545d049418d8e1a8c2d4824d1bce250c4a0802107963acc73f863b0ccd3a0611b822f006139fe3be8b951b7e08dc0184e79996e39e273ec387082e24ac8a284049cf703447e94cf5a2ce2e522d7c5d30bae1a6470044eb8efa174c27585ad0b5e278a5f1c5a9072e33d228cc51917c539e65188cee9cef070c2ca4549841a152474b4e6f8d461b7c2d58eb2986f090c29b8f071cde3ed461b900a9cc33c1c80581a520692f463638fe8901b0e444068dd28bff16b42ff49d786ca43a420749c993ae2f4428589c893af145c27e89d697b70dec5ed4e598a8e1bda6d6c0170141309e1928dac96972d2c6134ba18e062e8272bcce708f238d210dc21b0c6938d625385490d5e03342a14e3395ce0ba2715cfd3211a103a67ac6a5196e33d2713c38d081e012c2674d2b8a7a1bb434f4ae7853204d406582be93c7043457347658bf617e423e8ffc8dab3efc26445bf924e0e7456744478eca13f428589d0883b01e412c40d99c3a181430780d904250d7e3be8d2c81b31b2c06c8e1d0c26111c36a40d99c3a183c30280d904271c0c63940d99c3a184c36586d50efa036412686c50d963b1c7018d1481b3387430780d90e06308a06cce1d0c261b2c36a82131ace0aac20e81a10d8a38743078d3f01b2142c17a80e30b7e0d7c7a68703135706745b087eb1fd90676066819c8b7f0bd428582ab047f044c7a640d98d9e084c70e860f1ace10741268d3f0da226ac15581a10d8a3d5411f89cd06be278c0be8fed212a0364174423f8526125c7fc85bf047d084e69f8e1d0c26)))) (q (q (ReplayFast.packedGroup 6 0x38bc5af419b94fe2c7c0cd8e9d16bd0a3e1b68817130e0a3c769473386461b0439982570c2d121e2438bc6902f167c75c42dd981e31542b282dc8623300c18882dc857b0af415f805722511ba63e986e8901b40cc12b9074861f3f04161830f14e223223cacba70e0e2e22386c70d0c22182c62c470d8e1a30345f08c4d103a31123c3c36d1d46347a3b9cba518ee0c8c557860b1d4213dc637475f9b0e2f02397cc510e0e31e2394d0d31c960fdc85c44eb89d60b0a244cb9b174d1006305848906d210020e6cd2f039912b6363812f095907360e68b7286bf0e2c74442458ade32fc45c40fd86be1f3c49d8acf105e15d412280fc8e27129c38983510a85166e2cd8d2688bb087c13f4103a322166207ac45d192a1c6c07a81030add1c7604a8f088e27129c5748ce689fb25bc27e8970866b25cc19a89cc8dd3198c86c45bf8d8612942df43938d3a0e4a2ffc5a90bfd03de18f80f68d9b02ec49446ad8d5a29222dac0270b691a4e3748c8e8a3b030428e458985b21622314cb291891188e2618e7a8bef1b7c60345ad85de2c0216cc5ad1d05035616c80d48bd712a44b6437580720dd22e1c299167916d600c86288b4b056c2f540db83b2036a002c1df00090c5e18b8cea8a3f272478e451d88ca30aa28cd0bd21860f6486944f78b5208d4718872f09d7016464144a1a0fa04dc14f871c888f18fc2e84433886613f428b89a48867268c2858b36884338d421881191cad087602c83a0808f1b2c0238235172a1bcc817821d0f0a0cec62e8d44843b011c74e8047046a2e54379902f0dca16a471886a70d961cbc8c0915f20963e1402c821d0cae0e0c2fb8d3d19050876663821d00610f26169884a86f3144c28f89d082171c0c2234047855607c43848047027a042c1628299049a3af48198d67020a3f0c1e182418d961c0c6a784fd1845073636585188217011c191915f093a0c9c0168d3f086607fc62e813b02ea095c083c7850675011e02386c5053209341748323206623e414c86c5049a0ba41918ae712c20f22023c709008e07344e58f5303e21b2c69f870322be353c544810b1402308c5908c690b3e282424b82f30dae041c435884710bd0736023870903e20734504810b89d63d4c36587031a9e280459084f718d1011e8af83bd06461b2c023829b1f821e14085914f033235148798dfd08421902023c5a522be0ef43848f530bb207c436583790e062a245008c2316c225745908c6912be167c14a82f30dae21ac43488350e5223dc2e184a1008e09021bcc6cb0a3a2d5c4258379173116968af87090d9603dc3af8a090e0635145008b21101a24ec28f82f31dde26aa27bc773194113ae289851f139913a6381849f893e2e0c27e8b76879340cc1168459015a16e422c86c5049a380c67183c910ea4c4c6ac449f8a0e144c5ec44339d3e0c7c6de402385361a9c5ad86230466008a1c9c29d13c60e4c66343c3a156435c5369088839b457c1e186c31daa0732193ccc7064d0ef6191869d095612a429c4379871a0dec66382d30b6a08b410e42d3871a0dec4f18cb719dd0a260fe8553038a033485f418d831a156421941f18e1207c2122c1b30b2d063619281f9031909063d8811d117e0b4c102828904821e1c38985a5093e1c620e6c24517821c741198ea4820f07340fe810710ba0ef41bc931323961022219c1f901423f621ddc07d0bd236941dd8657064f334c015853883e334fc0f8870308660c9c40b8212886710cc36787030da21a4c77789d7150229345208bc883e33bbc0f843279a7e3bbc27441cd864e154c0fe8107005a006c32080a10e3e45fc0e644e9886607c427484eb09ee13a2349c387224e154431f86930e3d13de0f884330efa13da275c38b09d513de397918109ee18ac14f879489d31c0c27480d9164113a638186cd03e210cc69f80d90efa13a4500884318460bcc41f4843826e41f42558cee8ebf129475886c307861bd4122875f057d13a6191893b124e2b3c07d837b09d11fce60a860518351b3638186cb149a353c38180d916421c0c50080e5042607c43818a010d9a1b3c368843301b21df44218c690e061b2c611889b092e20444238a890b3e1fca423c2951bee2d82421c6c307863d3476a82450ebe2f0411985b8902f10cc69f80d900fa413430bc1ff180113a66638538893b08cc08084e883e307c468c43899476182451c41f18e120e2469f81f1086608fc75b446f82da16621c4cd3f086607c406c8f530a9e389c58e838506f60e247588eaf0e061b3c6e8855b1c4a3aac6118a0108de2934071881688df308c24e8c40871307c416bc8651a7d07c63848d0d1cfe07c469f897305ae154475782f120ee1eb440887030d9e45ac56d85910aea310216bc1f1022610cc4eb8e9083e334fc219807d0bd20d8c75782f1052207c436782d701be27120f8c4331a7e17a403e81f117de18145f5838f03fe0e220f8c70903e10e264e28ae3022d07c6367843307ae17641c485bd0c2e211c3bb8843246e225c06c8d3f08de027c38186d103e2044c4ed8a29142225cc74a829105ae25647b249db8226225c237809f13b627345d78a67066a30a2237c23708dd276e08988970e06276c1b18e0d046e027c74841f18b0a04f42f489d706c635d40f881ff203935d64ed8baf14ce290604a8ee693b717c41488b208713) (ReplayFast.packedGroup 6 0x93c12c417b8f12274c3aa8b9880cf1d846ee8638804703540bd82ab046a29c412886dd13a6008c0548d4d0e1a3edc844865105962272011c0d5064e457c12880470b62008c05a8dab0bf63de40f683c70de20be2011c04701aa1b740bd82431bf2008c2cc8547109245ec2cb4023848637e412182510b62274c538822d046608d436f86a70556426c424876100460e643978a7500ce0a6c7e080af17c60444318868f005a03343788dfb0a8611f429b8e6080cf1e5c13685b30c5a0fbc73540238b6208d436f80670f02115c2f780230f950cde19b85df0bc6431219bd0610bba41b2193c251045a08d406a817b05560b143608459107e0b8c4e980a904da0cfc12183c281ab127406a903317820a7414f869b0f0a011c1368337064e09643a7824f1732098c3b085f30c710cde00587d1007d0c9e1cc87d10f01040621380b481ab08d424e832304a21b7419b81ff067e2acc08082bb02ce1dcc06a915f064e205c5048aea902f21244b68f31015216ca3b9c235102e02a43b9433795c608b424e804718020b841368d4714b6165c3788547066e18d4330858290c30f4c31c485d817e49da423c48d178e2fd47b88c528f7741841f29064815f02bc1e940a7814e18ca31ac3370cd2029c2db8214866f18cc31a808f066d1e5e87d90f507fa39723cac05917c51cce2f983d285f30f348bc8200815f1d846ee85ef015e0be2316c62d059623bc7d8472f8e5e38ea080d16f02011cbe83c83f1210d18b653682f70f761c9c5968ed707e23b6a163d03b1d9e09dc82b40d581aa0b1c8048f92858f0b2c1638f9c81ab218483840478646011c06a8a61108d011e02380d513721b74397862c82bf31940af40d5808e1ccc02380d515111dce86b849d027a0aac16282f70f761c9c04e865081ab011c3c4879701a91cce3998a888c5b1c34316472f83e21dca386c17b1aae435a316c9fd0e1227ea080cff502e503563ca870d0e5d011e19186a70202011c5308bc105861a5c348869b00962f8a023c0d50d9604044e981f1008e05ec86b8d570c5a3cc44248f748c5b1b2c4e985b32149116605684591be635a22d9ce7121f60fc4882430f8e121c0c540410181aa040419182570586060c3c28169027a07c436582ab04aa46b40cd8e9f1565066e2d990d68203035436588b10202066a17ec1ff1a7d040609e80d503e21b2c19182ab020207fc55990d7008e08cc116809d0ca21c9c3dd82f7058a457c193802d02763edc165824f2111040606a813d03e20aac0ba84e91ce240dc53882511e12453459783c3201a0b1443d40f384c62e6206ac3230dba03545e0878505861a6c06f81011906274c0bd8059009601442e982fd01e5040619180d50dba04047c786f114b635120cdc3231135040619180d50f0a060c74f819b01aa2f0414e8323058604040c1830f0f0a457c66981690dba04f455986910d2e1a7435382ab04aa29442b080a90b673edc84482cb0785158659c8cfb078e199a187c32301aa060c36e8b99058604045e0829d04b2457c9708cd312ba093a06ac23504ae1b7406a80f3033605ec4e982430242037c02b8111005a0e7c6fb919105fb2e643aa87610ac105ee19184a105320af2079c9d3061e26f206ac235027a1b7419186a7046608b417e8c5d03fe027412b825101aa0aec079861702ea0b8416f885d02f616cc05487d320723c2c73a8b2f201d16ce4b791890b6618b24b7c215079a199c2fd42fd827a0aac0cd82fd0f761c9c36e82331b52027412b8ab3046604f419186510efa02a4193896d816a25761e38848925316cc2fd92f506c118b631685fc902f1b1417246519ce22cb478445618ca2115c5d88bc7102e1582458c1ff1a89226e0c18c00907f0c8c41f430f861e27fa41fc2990d8a38ca316c2f9042a18b22b0cbb1178e20fc512416f96f615845a38b8e81ab0afc06a816e90bf3904739861f1cd107de63681f6908f0b0c0258c829077016402d82c2906b2cb441a83f107fa3bda41acf0507ee3bd2394c705179514e6394853907fa0fbc72245399c9e0fc485e451b984230fc2b28c7c8a03298403f810d05850c46723831087270e4c28d850113b90e4e4f4850918210b562aa8323077a0b54264837f01f60e4c29c462b8c7e2b92188ce4f21a60f9486142dd86220b72147c9e3057d066e0cd828f0dba274a147c6dd051e2e6227bc70516450a3e31586dd0dd20c8c27b828f05321b141268e32851f12847c9828f0c22305c4f9811d161d0a3e187828f17ae047457c430f861e273a147c28f023a20d2147ca13051e2c3a41aca2f051e305a315c6dd17ea27fc52580e51e9a18ac6fb8a7f16be09cc5a2430f861e125c41d870513e90c3e38289de851f03941b68d61116107de5ce8baa8337351c3998b9903fe3174191885d0e66066c1478835136e13ec6128a2f0c8e0c3c6cf810103ee027c5d98eeb012a29aa41ac1ff06463174399819b051e21746c990d903ee191c4db8a4f184a0c3c06f8846851f353c41a84fb1325066e0ff8c5d06461ccc5258c2117ea31f4187849709f61acc06f84bd101e202441c86d9248e0a3c0cd8c6690bb4c4c2cb4847892e12f440786d9107e1e1410f870517962404541483f897a203c36c870517962a0c7cf809504f920d66a788171076279240bc4971325066e63e81ff14fe066c81982e1043e)) (q (ReplayFast.packedGroup 6 0x351c000807d093a457c1dd86168427084c304860f18bd08b65668c3281ef03dc16e418b84da029a0c1c18306460b0c11980ad057e00048af8cc7016a095c1dc840c8307351c777828f03060aec1918d47053e0af414e818b067e40020c5c323051e0a7c2e180250002351c0c180b50d8208d411682630316270420283bf08fa165c0f3829902160a6a131c31f04c6116214fcd4703060a3c360822d17ba098a14cd18521460a643828bc717ea292c63386bd18410a6e384829b15910a7612882e2851f351c777818304ae0a3a14dc70316c22934620876917ed0a666128bcb18d62fe435e8a4e851f060c1198d47045a457c1318111046a00041478bcd01690a3e016840f0b2215441d04275816a0f0420642638002153c16983bd098d060e00086a717821a6c6a3869d053a1e141918183003a0f2434886971bb22f8c03d8795081d08c612b874083db1c2c28b89ea83372adc29f415f86de2fd2082c15f1c9e407c0a38f9681ef03dc082860317fa3a1a082c2e71872157460f40f781ee180c5a540f785ce313a06acc050ac629142ae8c24800308c406a8001064603dc0ff825704aa20348af8581170903de530807f00960b0a06acef101a903ce016890681ab000406a86c701e60cfc1d940f381aa08c4000886320ea1b1c14c903306460af44cd40d5a2be0354000823106460afc082829f197603cc7e0833a81e71a4434e832318ba0d0c05a819b078a13ca06ac1050576457c1188001046a08b40f6833f10c603cc1cc80d5067503ce082915f03da0cfc191822d00ae00042c580f719a605d464483c501e503de118915f020a07b419f8863064608d402b82bb14e20944000858b09a20aac15e81110186033413180f7016a02a42bc8b990a72011c0af8b7902461d5c89c87bd0e4e0bdc41a82cb1c79098e8af8105067607b61918231046a015c53882510002162c62e83430e4a02d42bc8dd1022200b406180cd073e33cc1ad87cb173213d426883cb0a7202a40f68047029a048c8db8834820b041419182c31782457c348869d00020d0c39284f3016a0f2c1e283cf207d08c66a2858b000107b67218e3d1c5a09d472a419b8e4a3fcc099410d861e4612080c10d02020ffc1f983f91cb5011e0238e2082f71b7c2d88bb7095e00c2094cf6112f23d6206ac5f701a90436080810d07ea0fb4736410d9cbe0fec87b40d5864603546e3826f0aea03344824107805a0e7a082d033020d000636e8e8d000104063cb810107de0fc473841019cd60fdc88240fb97522da42458b8c81ab0a6c19180af8332371a023cfb307e23ea2000c001020a0c8c28083230dba02bc41d804720662f048af86570461011e0578047000208d411680fb22be2aac056863d01a903ee1918001015e08b441d86dd02f60d3c11840af8dba011c0008323015e40cc5e082c304b2457c34e829d173204340bd824f01f61d8413140fb8b621b7c3538361025217d4399829b217618e2057c22d0466011c0008323015e023c080817a815f094411682330dba011c36f800106461a9c07d915f077a05ec2db8361015e0a3c0cd826c815f16dc1b08e010d4e07b431b80af053609b207dc105064602b441f80fb05aa1f2c09a829905d2222c3468b3f051e0d840bd42d59ad20ce4160d09505c50a3e3b0886082df1d841e98654808f0004191816f0a9e011c8198bc10586457c34b829d021a1c7c0bd828f06fe3a6c320428f800205bc023875e842b13dc58f420f8f7638da0fbcbb3179615945da404780020c8c023805b041e457c0fb820f22be00040b7804700b6153c191822d05aa05ec32083510e3e026c84c833f0e8d083e0238001015a03ec10783830efa08e2107c001008e02b426180fb02de016c360854f020a08b4137890f10e63a2c10780a90e821c7c320837f1ba208542c1420f849a20fa023c00102de212c023915f0779011e425868f09521a6434a87c90646153c02382bb01f6043408286a71c32083c10a85830b21090e4ff861113e508c64248b9882df0c8c000816f17820a74161810d20661e1400e817b0d2e08c474d84c506fe190438f423182de2f0414e878504e61a6c34e8001020a1d3c26380230de217545cc82630ec209643cb86190b662abc1fb885e83371b24828416f8002041411886dd004608d4054816f1ce2066c7988b9e846300040828789004608b411982350eb61e2408283230d4e094441f915f09420ef416a817b0c82158415f8231069e131442481c3048637e2118c929078e02d2011c0230a0907de118838302f5066e2828663221607dc244416f8f9205bc01185b282df14140b7857d220d05ee663828e81ab13141bf891313c5011e62384cc804726d41c9400186461a9c15580470dbe008c06a8bc10f0a0b0c348869b053e0a740258ce9227a2f8c09e86dd000205ec136863482f71bc431d8599015209541368ab30335000601180d5178200043b091588003008c912832301aa0b0c3538bc10d36012c02386df0d222f8c36e813d0f0a44f4674829d053e1a7430e82ab185e1bc431d863d0d5e065c5cc839904aa09b42cc857d00022acc0cd817b108e0fbc53c861514a905ee82a90f51e063afc85440d584ae008a033c06720ce053c7c1406782ca05347c3402381aa011c191802320660b042758bc10f0a0b0c34d826d1906006c033817b05f3) (q (ReplayFast.packedGroup 6 0x275c421860f0d9e1c0c5008bc9184629345908a81023a0254754448d8d9613ac31a4335872e03fc36583350b6607fc24686151412158432046158c26185456045b38b66183c4c2464183fe01f4600448d891a02a219ac3350c7303fc70e46358e06084a19ac3970c26282424683348ac301f478b856108150cd61cb860f02260cd43678f4c872f0e5c432863489d7153c2754635872e1c24316c1831a2e1c0c3168a011792293454087ad01c602543b6909903610e5e0c1839701fe18d41cb85af05e21c2457b8aef1422295c1b780eb044a19f417546358e122b021cbc0ff1c3a16bc384870317ee2f245268a8106de0e5a2d9c99d05e616ca316ca0115aa293468e8b208c331c242d9d0a1133912360c181ff00fa27145718175230e16cc2468c0088871c0c38484428c2f1c0c28545ff89921b54263909f021d179e26886ac8bc31bd434944a9895228fa2e9c54f1639152625285488b871b7c61744a389462aca133cd7d04cd15be14688828ac71b84695410982123aca215c05112590d6e1ad842a8a0b06844b5437587ee0dd227ac27121ad074646c81d08843353c155836f0b9220f43d78d8b0842158c15c44a19132384c05a444389422802210c297057225dc50c81ff05c10e5e0758c8a86f3144c6a7435b8116023c2a042d78e120cd2160c5470f21092e2a785e10be103fe07f82459dde34fa106c6c7058103fe07f8d3e832b045c0bb40ff81fe0d6c10684f5032a03fc1068d7d04831c24120420d814613343818709061e12d438e8a4c839b09341db40ff84960b5c3658eef032a07342ab80ff110a26d4106872d072e03e4122856f0dca1742122c3970706091217ec4430f161f241a8842085af34fc17e824b19ee06540c1854f10ca0b5c2f3850485fb092c1bc824b039a092c0c1819509d2170c18b89810ba503fe07f81f905fa43a40bb45fb8a9e35a43c68cef0daa35022f9c6f50b31092e365824b1a890bf62ab8c268497092c2f98cf7032a226443282fd0bef17d405a8e13051345f46d682888be733dc0ca85f305af1b141268e0d05ae27ba2f9c6cb049633dc0ca8d45113202d42f9857910a117ce0fe82e10be517d60fe8553064a22aa2f9c8e90d961c0c384864f1512353c5cc84b518e6308c5b083691ca5092e365824b1a890b5e362824d1bce250c1e5866684970b5c0ca85b9049a092a2dfc7030d9616fa2dcc1ff19e90bf637182a1063a0ce468085ad0d1a22e216bc6cb1a8a33dc0ca82d703060bf42f885ad099a23a4365870321be1c2432785f3115d16b6150831d067221cc46f82c085af0b5c17ec19505fa060c26690e30d961c243278d4f066a0bd42dc42fd9a7e0bf40ff91670bad0bf669f82fd03fe16b217ec2fd0b5b060c0518703061e1c2425a85ad012a293217ec1950306260418b915105fa028c0cb8f3113021c0c3848c731846437c4548baa8b7f1c2468a8d4f0b7e293217eccf7032a0a8419c887304de237c01582e105fa21b22f9cb6105ea2b822f3c4a50e5a1b542f345f19276249c25285e7874a2f44087428983fa154c1448a9a8b8704bc2ff431783fe04bc0b8426b863a0ce4439826b062d065669f8eef032912ee62084bb17ed16fe07585b98cee349436b45b78a8e36ba2d9c1ff0b2d158657191868abb151c7e54507874a10820cacd3f0a0e06540c184cd0e123d4c2d78e7f0ac2145c2ae8ac88ac31c0c2b08a4d164221ac0758d5e8b5f060c68c45ad82260cd4001455d83fe01f42ae8c008ac703ac50a455d83fe01f478b8ae31c2a0be400c81168a0f141c0ca86cb1cfe144c5cc4507832a060c384870317ee2f245268b2115aa2eac1b4829105e217c20cac6cb1a8a060c384855d06b633dc0ca84b501461b2c3818b99061e2a243698a4d1882141c04a841318462b3c5d18ee2832b153c253878b13821f2436a8deb0e2638d40ca8865021d15763658d45099a060c384855c8ac31c0c36b8b2105e22b522aecf530d961c0c68a8a4d16420bc436b886b0f4e16b443290e28a7f2aec1788b088a171b2c66e898c8a0b1c245ab8b7f0a1626ea0e6c7090399140621287ee89eb1c0c457851709e90de6381837916ee145c4df44f58e122fda275ceb10b7d133667b81f0895f078c41544a18a16308a24ecd09013d12362738406891716c465844898a961a0a22cc095178d109e02980a0880b104401f4393872637421e4c3c915fa1adc58a43c98d721aec60e43c78a9e3f221e2ca6b012a2eca1e1c425113d0ef649581f0857b1adc15e43bb9fa22eb21dcd16517710ece1ca85d487272f3443f42bd87560af21b0cbd717e20eac5ba435b871616ba14dc29b172d0cee124818a82bf057c5e3433389fe2fb2193c94716ba000a191c0310b72032c278431589021652160c2c106290c7e2be8c3685ef120427742e7961a182458542358c7a08d216ec9cb13b10b4e3cd8adf0c610b2e6128a03023a2c8a161c4c90e5a1a3c76e420d841a008a15fd13d0b310af62ce85e71062171215dc03906650a765fa864717f10a6e14d829d17d90a7e48c8bf4853b0da41b68bbe85370dac1b68bb081f7123407d4213842629ca14cc63d08bd098e30189fe8487098c121428f8dbe1b9a13ac6e11cb1098e30a861313e108d636f8ae48467180c53b41838002060c03e8d4703fe08cc83a877d04ea099a119c3230306) (ReplayFast.packedGroup 6 0x12a457f8e851ba50e064fa82f518d50d66130909c860f15cc79885ce85d71564341427b87020e5465f41cb8fa2116a0e3cc87038d065e1d2835880e71df41538183070a1b0403981fd04ca0b8419483250aa607f468a91850486089414981970eba037c0e281cb012205e4140849b060d065e3d587a50db2491c1408e970ef101ee394815e80e71b040cb8183070a01cc16e8d1500f609ea16ecc610d8e16b213dcd15230a089454482430db61d72121cb630e0a2d7a119c6c70582279a0d5c23314fd01ce360819703060e1468a807300f70cac3828a0301c6293a039c183032e0a9c3608d15070a461411285bd058a15540898d4f03561b141268d67048613ac29f826d00e60b743828a0309fe3092039c3d703063cdc7a18f3d047622843f1807b000647547088721016e01ca121c2250b7a2e641b6867d05d62ad41218515157d06ae6a781831a2a0e148c282250ac221cc6b482e104b605e40f3827b0f3a1e843d488370eda0adc0d5867b148617122b0cd4f1a2a461411285bd0ac2084c3828b5f18e21d74149859d0d621eac3d7867f1072125c24c85c7184230fc563815e8aab1b7c2a783170bf61b1412685b10aaa445c34e85f50bfa184c6ef45fb862e060c2fd8d15230a08942de856104263cec3828b5f18e21d74149859d0f561e9438c8839092a232c2e345619a2a461411286570e0a2d7c638859d0ac1195e5b1865d18e919361268183091623b484682588c930a947f34639822625d42be80d51ecd17e66b188c28be30e941e845eb874a17aa2aacec70d8a14fc2aa8cb70062122c26441eb94de25fc0f58a048ac32b4c7868804862f060c18b893b124e122c08745118c7a108c3f7423583fa0c94170823503ad0c5e77783170be10b0e34c869d1c310af628886c50a7e093416182bd098e122c57a8031069e33ea2aac24d0d8a005c03d838d15ea096434e8db489170a940658656857b005c36a869d15e9065e3be82a70bf20e140cb82bd083b07fc0c18aed1dde01e215ec3850bf20a9c0cb81ff0d82060c15e83279dde01f40bbc5610c7205da15ec38503060af42de80a91a2a2e6434882250c9a1e1c77f42bd8b7a02a45fc8bf117ea2dd432482bc832f065c14dc6c5025e15520cbc6c5049a387c2de866703fe0b843608d4f091602d40cb85510b2a12043b2419783fe060c2de839905363bbc0cb868d01460c9c678841d022d122e6f7848a8c0315440ff85830b29122e362824d0b7a199c36081ff03060a6c77780b50d262a1c2458d1517322a2433589c71a65122e2d886610c02122c23e88d48d27151c2bb8594857b2fc45548a69057a2f5a348ca5f14d6207453b468d942e2872345cad30c062b2a335c49709f62d22333c07d03061b1419a80b507823b5482d84088cbb1674402464d975a309463a86070f0d0af611282bc8bf3219415344878b6217e207dc0fb18a6121c5d4456d8c9a15b45aa818087770eec63a463597660eac5e144b58c7a193421282f6870b060c31a4217870a12d410b805105320d7231ac6350919195e1268d808c6b060c1228d3f10ca07fc52d85510646095c31a4555a2221552328c3230c6b18e44e246319a9e29346118e8f16c117e6362824d1b5617e2316c2a30c69184e3e683588beb34dc12c8d3b00961fc22aac4f3079602d21bdc24d0d8a0dea29fc02b0546092457a450b97b6339225ac7b51632085a17bc2f70c6107b638181ec86b715340c8835a83db07b45b544a183fa4002210c4211ede078c7f7442183b6077c7ca436b8d163482144c7b710ae1de2081c6cb020635120ebc4a1051217d2081ceef0306040c38181d70e1614fa0ebc36b02061c0c6f7850a8207060c08181d70c1e1c0c3858c5482070dac0eb81f10c7a184c2a8842114120e14081442183ae183c1b58def0e06293421086cf15aa2a046208caf17ed10860f8860f06d61e0c5a78ad483af060c0eb435d8aa20e146e8884b124616641ae919108ad075e68c84210e061c2459081d71501108669f84211a323c9c1b585550d4a1c0c31e88bd06d60c3c31e8555044a1c245b0865d06c6040e756810308bd108669f8d19061e064c384886b1ea61b5c384870306d639fc28b8def140106be3b681ae86d7060c25a84210da20dac21083230d9e3594520830e88431c0c21085c99a320bc454744218e0634642108d3e899f0a4c42c442188421c24432862c88430c8c10f86cb08410dae381836b0c1e29321b5cdc10e06195c6e087030ca228dc191821f142a0a4415883230a9e087c3d588390b920d8c1b58acf1096133c2558057021e190450f46518ca2195e1788a148ca30c8c10f8a151b161c243d588390b920dbc514463995c633c231ac2491d7917ce1b784be89d716c470242e781b20b9a191c3231a7d0cd6126861486470c8c07f83350ac213ac70e456183fe0b8403e81750be62cc430a44eb8646219427580a301fe0e643818709096a0c3c526866b0ac1185603e82588be707fc2d9c5f30685158611280951d9513ae19a90331a310c8e19a90330646123668c82f521c50e5e093879b16210c8e191863886f721547c0813486470cd481980a31a321c0c38484b5061e2d4c52643178a9e1b1c56789270e5a0dec087802b004a2f54191407983fe0c5c83a80f300f2045a19ac183066a219407f8397066a18e424686131412))))) (q (q (q (ReplayFast.packedGroup 6 0x934360807301660ce45988eef050e0b0c085c2d702163d32161c97513f2273c4d689f31316277424b82930cbe1eda059c0730166036408590d68167099412686c100e625d47a6851f04a227647a88f330c0602cc1998c1680cb0a9c00486a50a9e3bbc03282c300ba1b5408780cb05c60cfc43142c384aa0a9c004824d072501962a78cef12461a3c255838d0a7e019215ec1c7050b036486b419b8a9a066a0f5c57d21aa14dc55680e713c22f7c7c48be6838f15f406a90d4820b2a4c13640b3a28225fa02ec68f05850146331857d01aa1f4c86d401980e60b1485990911ea2216c7f8400980321b14028805d049a02d400490070b2e1204184400980320934004833d026a005c47c8d3a80c34384579401980120ce402886c100e60b1402e8061123e095c054807f203e3ba400c8017009609b409a8f51162e02cc7cb4061820a0ce403982c5016a02a4230906b04b2393c80f80610f9602f484880850fc60a0c92b921b03aa074c7cb90951fe1041612a83391662161403982510152407c7278f97020a411405e803903aa263a02ec33f001301442d9837b001201fc00b81350599002602882650d8201cc1a08d4d0152274c859805d0a9e00246b4838f0f1a17fa004c0b508c2153c2c880090a6a07747f8406fa0c211c4834405d85c6096447c81348013393c02e90d3017e1e7c1289091208a021414291ab0072493c004844521863cc429c40518d8201cc0118051064a01bc19c8d4d0bb21b14126853f067e07ac48f81c71b020a9449a908d0aae0af20f5c073203a07ac8338e4d017a09b405a908f08c2091a0f5c1d503a63e4c84a8fec80a31b04011807300a2247c773831f0672080480e835d0d8a14fc039826d211e095c82190d704ee03640f5435d8046353218fc02300df01cc1bd8d4c80a31b0401180731a9a01cc3628d670a7e0144136908e80a301cc12690671ace393416287e323aa1c84100901d00de3d342458c870232043c4608051063d01ce3be818300e50d667778270864f1f4c331918515e6090c544888d1df9026e194809a85831a8c175426b85ae25d2118c6c70c9105be23c859480f3153c73c8cb70706131a039c26b054e07fc0398eef15da18b414d817700f101ce153826b02de01cc118835f058108c603982a704d607fc170816f01b20c9c0eb83250d4618fc175911904621742193c2a704d605bc0398865064e13a407f821f03fe0b8443286cb0c9e1c0c3848630864f0a9c6f7826a858307fc7778def00fa1942039c0731c3a05ba135c48d02dd08ce2a88dd106ba14442c141cda28e02d20bbc54f15a105be153816f0b163bbc193824b06be08cc0e6826b0582107473e897502263bf44eb800315e61f4c8c28095166605f40bb424b8d463bbc2c586c71742092c20e897502260d641b082a105ba126c4f3436195e60e5c1dc8003192612743e986631dfa0d8479243b9a30a02541c0c729178d0d667778ba104961074089858b12ea1a8c2a8863f117a0e5c1ac87d30cc647147928efd15e60d860be824286b31544777851101690c9e0b7858b06b10bee44b82fa846b07f4170832504ca1b0411a857282ef2a845998bc314c62f14149855e82df0a9c0b7817706be00840ff832680430d7c01083610aa6288c2d685f680431a8c01043618d8225d408982fb06c22a0c5278bcb012a028c001436185f61b0479d836105ba1c1461089ff15a631c45fa8b5f0ac231da1b0c6c112ea044c6498003230a1c1422c8af285f7105c31f83871af6117a0bbc16f0d820a9c0398c6705f607fc777807d10ca05da17dc6c100e61c14275416f854e0b140b7813d0d8207fc17d82e10f721e4c1b086a3174221941c083b907771b7c31d8b7087031b044328ba103fe0b841c083bb175229fc6108ad3149631f46388bc717ea2d7c35983ab06d213ec70d82931f76399440785650ace16842d187fb083e35b21ddc705175a309463a8bf917960eec20043818d8207fc170838107731f4c1dc87d318fa2eb456b8c2518ea2fe45b18c7b077633b430584970526168437d43b99e761c1453f8c2115a631c463b8bf516be16841308497052624dc3eb43818c7e154428885010c010d86360835980e62dba0b7c2a707021b045d083591dde044c4e9897509de05bc7ae83bb06c20ee46498003230a2e6457980950c6913be3e986631ed50ee631f85510b56144428084ef150e104425e87051012308461f851b07710d661c08ba1054e1b042a785ad06b208d413283250ae7075c3e987bf0c550d663608d15054e0e0413980a317421b042b98bad150630945018c75149e2f2c1d5850901c60d622d6c6a3117a18ec2d6457384e6028c3608ba10e0a2ea453f8c2113fe292c1958c71178e0eac2848359812a000c1d283d11df509ce3608ba10c7e0e441c785eb17ca0f442b987d30cc609cc1ac8705175a309463a8f9f075642721accba914fe30846388b5f18ee0eac1ac45738c7e0e445f2838f0b56062a2b0ccff092e16845a1438180e61b045618c670e0a0e021c7c54f0d4a22f431e85ac831f24ac1c5818e84d724ac67b8e6f06fa3a02010c6c5129e09342d48de7004238620c7c6a30dbe24ac67b85ab0c760e3c1be822f0a1e063c0c586c5049a24220c7c2711ad209ac0c786388aab16ac05344eb87022b1207ac0f501fd126e2d588b2872b) (ReplayFast.packedGroup 6 0xa9e832906705370fe4835428787fe41aa142ccad1f9d0a0e0b090668377109431e84b505ee1a1c2a081bb051d09de36d829684e70b64740858884d713ec5924269892a150c543425f997e219a12dc6a30775092e12d84050a610926638870518e9091e35185d50dca1a7a10dc6b90d622c8a0bbc53b2081011e02381771c2e177c711417787fa0fdc7d2416f8d162b0a09fc085134d049e3378490811b2c7c0818b0c807f14a42be40298d8200646a2402780321b1c61d401983061b7c00c80270052002419f8581016900a60138019030600540128899021e02240458073067e23244514027830606dc360803f004e005404788991bda08ec014821b0c7a0c8c8ae40299bda02c404780890052005404680730cd230f419a863d073a0c8c5dd890c807f02d401f81ff036e049c10d84810b2d049e3788a5a807f07fc05a84790b2d00660db8019007e316c0ff86f30dea1df405a831502de086a01fc1830dbe0024012813517a6215459f40198d8e05dc0938019007e09a427980a788ee02d201fc177024e00fc0988177024e00640c18265062e044c363858b036e01cc05a833108ee108c23d8b2b014e0c8c4ba82471a363ccc2878ad71506089463540a784a21f2c09f80a6848f060c0bb8265062e044c2c58073049625d40548f5082ef04bc0ff82cd02e9049e0c180271bda005411d80250b160994039831710f2043c4688f33064622da00cc01922ee0a6c0bb841c80331b1c0db80190d3a1a2434d85c3007f1bc40e640198306099418b8113024e1b1c0db874b05ca466c3cf80b5007e09342c5818300e6095444780a91ea20c042828018836f1b7c150831d0672335c0c181b7054e099462d80090d8e049c4f341b790e624fc313861d0662092418e8339068635a417f8073058a06dc45e8d9d1b2a36346bf8d990cde091a124c339063a0d0c6b482a119ae02d421481511a520b8c12f825502e5091e146847511e61c0432d420d86720c74150820d1bc508d636e8b98845b2eac36e8bfe840b0cb418241f384c2234c3db41eb97061b740f541ed8b52111c07f41eb8e062e020a1c9a10e0e265a094cbbb0252050c31740fb81b2040a06ac0d5020603ec6058c1883d3152c31e850083af03ac0be875d10460eb20cec2250339071e1128c3080cb1a8c032419d83062a320cbc55d03d9063e0ae87ff1271062e24f88fe82bb118c21d8852821745b45ac8364820f478c8e484d908e2283c65540fb981608b206ec017020d019631f911280a340ac1e84023832e0f42010c2a50b750026004805105aa008c1eb82a700420364032825700db196407f406580e641ac35182c504b2393c3e590910fc6475439089491dd229c4213832505d5008e039802300da0374777806481bb01b4004802300a203ec530807300a2008c06c800905aa01b42a78ba101f641ac1628e4f0f9642443f191d50e4203740eb80a31dd2252408589230be21462085c54f0d46173484c81c3203d0376351863f01ba07a207dc54f0d4603fc31f871b01bb225409f406d80e61b0401180d901f50196089810a80470024351805100ba008c03986c100ca01b453085f480cb274c777811312ea3d32011c6c100461b040398ba100ca071c37485ab0ad901b600486a300a2017416a86c100e601b42a78259046e2e8411a809d04e62bcc06e83a502ba0f4428386630fa610d4728906d21ba3bac86290cf0bc6222206ec54f0d46017403987f10b9a03720aec5ab0c76062c46d90e681bb22540e182e3212a2322028c25500121b04039805101ba063c089815d01b23bbc27a415d8d820d640ae418f86be0a9a06ec05100121b0403980dd13a6044c777815d01b213d20aeceef049a1b0403981c70dd205742d5863b0675037600480dd04a2041657f80fe81f7008c86b40dd849a00240368235001201b42a785ad0f3e1b04028824d04a233dc1398507033a0c9a059c63b0aa901b6360807300460e54032c0fb21a1014612680090d8201cc032805100da036427a80b303fa288c17085f6816701cc36080d909ea0bec12880fe80db0084360807304e2063c374405180120194028825101b901461c5876312560d7c12686c100e60142032c0090d8201cc03289d31e9a0a1436089d3049a092403989751dde07ac374815d0b5618ec0c5406584920024032854f016601b406ecc9501fd02ce0048065049a08d400480650a9e16b43cf824d078e0f44360807304a230b467b80a30cc61f4c72890dd208e4314775909307d609dc52f406d846e35da032c6c100e6008c3c582bc80130a9c0328287054e3bbc0828009054e019405980dd067e0b543608073244a042c05a846100da0f5c03982c512ea337c79c8cc91e963d44001805d040a02ec0f985d90d8a121c1e090bb23963d1c79f8cb9065e091c7cf85691e9d07ce7a685970a3e32e423e8336820b02cc16a8065054e1b04132826b05c6425408281f281bb0a9c7778009054e01940598309016a0cf419f82d50d8201cc06e80d905ae3d4206ec46107ae01cc4ba8cdf1e7238247a58f2900ba0a0c80380dd05861b14762428380e6337c84a82df026a23e478c90bb1e66020c0e98f3f00720a0c22243098d8209941719095061209ac0f9c073058a3ce47a28f1903e63cfa184c2d504da00ac151886c8167019415380b3050f3bbc08940b384aa)) (q (ReplayFast.packedGroup 6 0x206440d91c91002408483183330aea0afa199ccfd0b2d0afe23c9041123610e476780bb091d097615f8e3708060c7c778825d1a8e44f484c9012857f419415f8ecf05ae10f483180a7811e029a197d06d064f19bc83542d78022419c1fd894d0e56201c05b814b9a8e16140a5848e857f419c0089065057e38dc05f83fb05ae0c8215fcd4708060afa18fcef1063e0c8e39f8ece86433bc4832911520ce351c2c280bf07f60b7a16ac01107ae100c71b80bf05a90c7e0658f83019a3f3c012834f20ce004409183d7080638dc4a6872123c62d4418ad069050f11f405a412381963e0c0668fcf03b6030c8338d470b0a0044118812323ea44e43ba8727118a404c89e8e37050e2532147c28f10010c267788d470b0a00441388cd9253a214a182c3f520cd0b7e21c844b05be123a01ac0b70022253401a872720d21ddc625430183aa199426b82eb0ee105fe4a680b702fd052e2319063011e052a17bc43d1d9d0bae8e491e30762003c09142e38182004488a82d58872112c8318463169900d60608011006a25343918727246e1ddc04c894b118a10e416a42d7932a2002151c0cb009605a417b428f9c6e00444ca427188721104131d1151d9d097e1f9906a84bb060c8c3423189a213541e6847d20d105160088cd90e56201c39387f70a420574268814480cf161c834847d0af50136008894d0e4e1cac3bb8807009a134c26b90691f06059c809858f118a14747e7843d02ee418a026c011129a1c9c3fb872123c6013429090630b1e161c809906902ce05dc0338f828457489422b42078b1e404a0dec1bd228627ca0dec60504c505163b09062828300442be853720d101361f4804c82130f9c8354067915a3f3a026ca2b1299004600890648087044c08780d1098d0046033858500860134830846500220424809813d244a38dc10780bf2322028c04e8f390872005c02a8141091e417c7c18801068e04d490a84d10761019e0218109202604f410040438022042480981bd1e7208ac00880490212404c0de8f39036a3f3c06381bf03820684026906100c6354c6aa81c3067e095c050905d20760c84229828f008646b482f820720ad017e65c803320d214ac831404d80220424809813d009a247c0c1842b1e72419c0a28f83244a100c5c9808903fa1b7413883bf191101360088109202608ac8c88f38802301347c1801120be3b3c084901320ce019c0a28e371e7244f483583d70806017c0f0c33f20b9017e83084d70efa052c02f80bb010207841189069197241b419b91cf242a11ca118d061017602042c382310066418c21e8ffe846341b419b866f0add0136026813d026a00946aa815b827204560c18008809b004482f813d009a04cc38880171e720454833815b1c6e100c03f41159d9e04f40268133004a052c05d906100c60424809813d0e223ce47de8fcf034e04cc061802d002e00ac19f905d04ba415c467826c809b0424809833f0efa3b3c008905f009a04540d08f39007a08c4268813d0f1e0a8c16b834f04be419c027815b1c6d0b5e835877d20c20f8c1a690630fa2013c71b820b066e0a0e23d8c8884570bac71b41159e720424809813d0402162c49d80ad12ea039606c906a809b004482f805904623b3c0849013027a3554835877d01b20134017835306aa0d441a788eb20c641845de8fd3087a0f8c2c5850b06fe2da2026c059067e097a020c3fb20cd0046008801f87de41aa008cecf088201041b18011009a007c047906308ae0d241b88183096e009400a813d117604540738f38803f38dc22080410176052c00f89250e56201c58d404d802238dc76787e105ad00467678011002a0134025903b1e7241ac2e084410082052c07287dd06ee12e483340e5888202ec0849013027a1cc44008959091e06842c2820080233b3c2208041017641ac12b903b0b820044836866f024e20043ee884506ee186c28b9066802341ac3be813d00fe052c7678257207603942e08183088201046a98d5519720a0c3bf87dd06e6409c1bb834500220d1c83184b7045208ac83082c701ce30d479c82791c550a0e22080bb100219cc248414b88d2119c8368cb920d103963be80e508c202d2072c109202641ac2e08441008202ec09e80e505c625642c2873104021dfc3ee81b306e60ddc79c801101ce08aa072c1092026060c1b1813d034208042c285d3091e341c4008f390fba03941bb41098212052a0abc4410e2d0426835813d02123ef406c90950d8e034c04582831c6e354c6aa90670b16055c79c804b030601fc66d810f022a092418084a5066e32e42764137a0da00cc831410982123ce40ab906682130a0c71b813d1aa6355402580cb030601fc846810f060204dc09981350d8241ac3be80d90212092465c8336826f35546a9813d050638dc025807f0306032c846810f060241840f3906919ce0c14311906520d6419c2cb858d09a604dc43a8710826f04dc5fd86c101b2373c62b4305819604f41418e370096060c087908d1d6a321a180c5570806131c75a805d1c710bee0c1811285ef060c08a42d78e5625220d2c1a505ad0bae0ad906685c711043cc89588297419c0a58f8285c3060c08b41f58eea07d216fc46320c50b6626b8f8302d2321a16bc1991f9d0b567e790b520c50b362689020824f11a409342c38b0e419a15ec4d320cd) (q (ReplayFast.packedGroup 6 0x11940f1810702222064381852480b7406489680d321e21642025c0331e7201060d48006807b38dc05b800fa0ce418c0198f391c6e00dc008906507f6161c23380711b421c848e48035001e417c25c89310096418201ad06308f60cba007d06720ca161c71b83fb08ce00440198f39006e01c43958807091e10e448a85291c6e419c83283fb00663ce4008803700e21c843958807104e161c2338da1001e418426987050ad5003e037906a801b28ac0384007801e38dc8328041001e38dc091800d00b600cc79c8099018e3f3c04580c51f06001c0619065017600f4008817f129a10e421e924f20c60d443e88177042241a482b8467006a404c141833f20da41740f2813e801f095c006c0331e7202640628f83018e3f3c061812320ca024412c800d058e003c03e90950266083401391ac801f41ac0198f39002234dc0b5906720260fe42c7822d11c219bc21e8136801b41ac12c903b00663ce404c80c71f9e03147c1800d001e048c83280bb007a004404b8731242a1dfc40d8227045203840538d3720ce0fe4116860f02d6081c29340a787ae100c03e9061212a13440354099824600cc79c803d002205141a882a7013238dc0bf894d08721c8c8d880ef096e029c12c805b081a0e6a053c0a70289026609181450066013c04c84030ec21e6c0aa844916b225f412b8b9482ab0d446539120813341940919067028a0a9c0198f39007a004483080990872055407787450e9a067c40f815d20d2134c2c3852082bb0d440198f3902ee42c47e785290346244480981dd03c105568309067028a023c0aa84d302af41a423c80b482ab41940a2812306a2026421c84b702aa41ac4c481570cde41b423d843104ae33da0abd06520c2119483382a701760044249880110361b3c292415582aa419a04cd06520c211948338145054e02ec0198f39007a026439b8807091e05562c38151866241a20a2d06720ca02ec0198f39007a0044831843d01321cc43a480ef0536048c00880331e7200f4832906720c610f40a28e37009e12dc05d80990e6e201c2318091091e161c27c9069069a41841a78403079e0e7c1cd87890c7e2d04687414587f605fa091d06520be007c832905f002200cc79c906712b21cc43a480bb0972233400781568233112c56c403580663ce40d4858d0069045e1f090668223031426c8571195503964988e2911990346027839f20d64194116866f20da095c6048cf70cc502f621c843d0736015476740b9864e3682037c77d092619bc753906c809b336494e815c8097103c0a2403ba0ce00cc79c84b9002207ec09c86c101ca273a019cd471de200cc82f803b1f064194138804b19d202f2025c54f159e2c9a01dd065009638dc01d80cd1f9e0134830803320be00446a98d5506123364234872120da478c13c84d11159012e01d8d47006603444258ef105f601f402690611a8e00cc068884b1de20bec0b6859708fa0334067802d002e00940158d5302460f3c1e68ecf02f620bc88a9145045500ee019905f20ce097c7788d4700de3f3c05c803b1c6e012c0c18863022d00ee809803320be419c7788d470b0a004401d87270eee231419140b98066417c778906504e202e405ece3705ae0c8a05cc04b02da060c087406f80de3bc4076803302a21f2402c81ff1a8d01be03785971a8d01be08d80331de2351c656815502320664831884b0a520164037817500960b82037c03320be351c2c2816d20ca063c71b40598226044402b8784807700ec8e6404d8066417c8338ef11a8e161400883db009a12dc2a784c701a201647c184d7215a20648e491e3020e40844569069050a418a02ccd47009a153c01984c701a21f2456784b720be419c1ed8ef10b0a00440b38d2920263f3c09a81691c6e00ec05e80710e461c9c3ed877718c6231421c8262809b3bc4191906520ce00cc82f83db1de2351c2c2846504e202ec184848f1c6e2004151921520463e0a019d0671de2351c2c2801100b200cc5b384c50aa2151c767804d20c2069405c90630a662cd483290690b2e01bc83680bb09a605448958fcf08423e0c49080c905d61fe43fe864b092506966a380330aa2131477883d703062602026cd470066154426286f50de20164778834f063e0e848c38f8f0efa013205ccef100662d9c7678d470a8e13148338585002211ac0ea8e3705460bec7c1816d202602e40d2830083ab11ac778803316ce3b3c008894d0e56201c1479064806700cc83241098212419a026c239022d00ce12e906120ce3bc4008846507c200cc15f88010ffa493c0269063059a3b3c4a68e3705460bec0b68f832026135c0ea82ea859b112c88a42bf84ba418401982bf20ce0f842328d470b0a0b3471b80bf091e10e42068ff6859b09740198ef11a8e11bc17d42bf9de2060c548428f9a8e161405f832105ee123a026d06707c23bc46a3858500224854927902109a2135c16c8f831c6e059c4a6901305c63b3a019d06120ce0f842328ef11a8e161402683510952418c1b28ecf017610f416b848f1c6e200401992150599013625b906120ce0f8415f80331c6e02fc14780bf20ce0f842328d470b0a0c842478ecf08720132019c4b720c2419c1f084651a8e161400882d90a42206483591c920420ed48318033066d0afe26184b720c2419c1f084651a8e161400884d10a42) (ReplayFast.packedGroup 6 0x31c0df81c101124194024803d20c2003c83180111aa6355481087e523a600d405280bf031238dc0b5921f00be070c8e5815b20da02842c5906b0c7e2af201ac00f20c6012483090210fda1cac006801f202606840038ecf037e07040da80331e7200447d38e37243e321400f9013001e418c0249061204200340d080071d9e485440087e50f2606d47e7906508d63f942489069006a41aa006c049007a418400f9013001e418c0198f3900224194025912d1c6e083c01b80bf0019012e8328049003e404c01e9061001e418c2c2804b244a3b3c05d843d202e0f5c04b404ba0ca003c831906108d638dc1078062809341948309067007a007c809804b00a644b471b83e900663ce401b84d1001e418c00880bf00e21c8c91b8049027621ec00b8fcf0d9a02747674049a0c2419c01e801f2026012c029912d1c6e0fa400880331e7200dc05f80710e421c8c91b87d509a641a4268804920be0804095805d19823b3a02ed061001e418c0198f390d9a10f47e790af1365014e83090670096134400f9013007a003c831846b1aa635542c2906507c2018c71b816b027201740294063801e418c0198f39002200dc05f804d00e2417c3958807091e10e421e83651d9d014e0198cef20ce003c79c8011027242546b486c1015a3f3c8ab897509fa270c0be84328097012c71b81a109a2007c809803d20c2419c1f484d320d2014c00b813503f641840038ecf20ca0154024905e80a7418483384d320d2012c71b84d1003e404c01e80331aa63554029806303f604e402e86c11332274a031d06120ce0fa4035803d01ae00cc79c80370342007c809800f20c641841a58063010e00440038ecf011206d47e79065018e02fc024807120be1c841a9870f040600c2035d0670dba128a02dc1b51d9d014e02584d1003e404c01e8d531aaa014c0fc8139212a01740cd814080a7068400f9013007a00cc6a98d5503f6154c09c8135000e101c02e802d1d9e132488088fb08a60e82025c4d1003e404c01e80331aaa05ac09c813510ee0094004403da0c23e0c426803d1f06003c831906100960424810404b80663ce4062800f20c60d2c23580110fca1fa43c991390836049465588ad1e6a0b148348fcf20ba022c65c83a906050126007906308d6004466c80bf0e421cac0dc87d5100e20b449c906f0c8a14a471f906c807b419421c800f20c610f421d8ecf15b2417a00fc049007a41942c6855b03ce007c8338597053623f200fc03d20ca1634060800f20c607640438011003e036c98e401f80963b3c044805300b63a9c00f906c80b741948308117001e418c1a5921520ca016c0354053807a41942c680c103b200440fa401f80963b3c00f905f00aa354c6aa828d20ba028422984511129007e0258ecf007a41942c6800f20c611b40ec80110876013471b801f0182123c401877705da07ba024c03d20ca1634060800f20c611b40198f3907ae012482f8045069210ec24788010fba40548334049809241841eb804b1d9e00f4832858d03b200cc79c840320ce38dc02982d5011d01261eb804b1d9e00f4832858d01820764007906300220d2c04c905f20ce134c03587e9242a1ddc400804914f902660079063069600f4832858d018211b421d848f1002016c90a806a811f06841b2405b857a00f2029c037239a494439d404983420b7c1b240418876419201fc0c71f9d00f6833800f20c600cc79c801120ca012c060858f1d9e00f471b8037009a0fec8e6905f0e56015440382df014100f6833906520d2012c7678089197241b40f3803d007e41840079063069641ac3378881242a2004505403f81120a1a01ed06700660f5c1f683e1123e417c83080ab02e100ee3c9803f127100d63be866f197241b2007c033007a3b3c0078049008200d482f844b0806055201ac05b034200d47e7805320d2077c0198f39018e419c0088363097223345c987450e9a478c0cf881f126606247c1906507da161c2f68521202613442b2803b17cd016e01e8ecf244a003a020c03d1d9e003c024805320d2419c0198f3920c2134c020809f0872112c832905f1362447c4ea404180a641a4833906100663ce401a8fcf018e00f4767801103420394020400f80a641a4208800f20c9014e0198f39007a3b3c02d844b20be4194756844f087200d47e780c71aa63554029809d0342023c47d901280a700cc79c9067097201141f680110092014c71b903b19b21c8c3ed91b106ee03c4112897b0c2a297202dc47900663ce401a8fcf018e00f476790670022016c82f80a3014243a40d0801b1c6e23342d2842f0e8a02942948b3a811f00cc79c9067006a3f3c06381d30bda419202dc03d15b23b3a020c11920bd00d6047815720ca00f47679067082200442c3804100b606d480981d9018207bc3bd8807054e213c01a808f0169016e020803d1d9e1044832800f20ce161c2ad80331e720614225844d20be3ab425c8591144d0106832803d1d9e06842089225001f38dc05f800e807b00cc79c803d0082404a01ec41100b600f40a8405b80b611dc0198f39000e069c6918fce80b7419c830906507c2016a04bd06700663ce4008816b00fe005c027813520be1ce48b9405ba0c2419c0198f390022419400381a1034e3f3c02d8f830132333c8348587012d02660198f39002216140a8809789ae)))) (q (q (ReplayFast.packedGroup 6 0x2043b68825090a0eb4463892f0d4e09d2053c081010a1052052ceef013102860c188c681331b7404c409d830606b204cc9650e0e24f2016c363010e02040428d03128a35b41c8890a802b005454b4017802e043a013c2b11a1500963198a2d0c6d00861588054802f009409886c7205a100c2588653002e01cc0c181130d4a0e2c3a980270041009624580f2802f00ac012802d146202748a880dd002e18fc5ca80f2802f0a9400b8025005601cc04c8ebd04a61d4a04ec4b102621b1c4d4843681331a8c13d85cb0515025e66f8ce10ded023e77985e7184902363018607045901fe120807f10ca110a03fca950a061c243818c5480eb00ac07c80cf015d012e0258071030600440718e8d00e9012e03881830022038c1c4804b0e1203ec0fe8b8680ef01fc3078077162501fe03f82e7023a304a03fc6050c120b9c03bc11d0fe5012e03881830022039c02580fb10c62ca203aca431479012e025829f226a040c3048be880e306f44fb89ed00df183c1244059819a03b40d9805880d706dc16e4067836e3182031c1db2191017e3308076806b04f401a801e80bb2b3c2a4405b894a24ec2c9892710a22ef427840578ab609aa02accd50dba2ae2029c293044a0a5c3d587a51082491c44386fd1f89008e640802280a30f14517404d995237341ef8dba8097036489a40498a9e073201bc03714b1011e1c583bc808b06ec0f44043993a1b744c5403d8716153c39a8057008500de0ce8b0e800300042a791830e3d007e00f8073006e00f402286dd160d011603982f503062a12020c0730206261201ec1830dba01cc01e870b151900f601b807305ea073a01bc0730286007e01b801f0dba27fc36e803c807f1e8c480403d806e007c78f40378306007c0398618803f01cc00f81830c2d007e0c1801f006e162c68a4037803e162c1778036807725d47494033812a294a00fc183003d008e3e78232803f008c36e803b05de294c01d80230dba0bbc558811d1dde01cc00f8aa912ea044c27f81391e29007e0198eef0dba00ec17780231562007c28482171305007e36e803b05de008c569801f15162b0c558811d1dde01cc4218fb70c22085c54f40338076008c36e82ef15620474777803300e62a8404a80a3007a01cc0b18165108637fc74c8255067e240a01ec8431d5100ee01186dd006f01cc10a402383060bd40398f62803f060c03986170dba092403983c9030600d45468eef0066038c011899102262bf457c84971126202440a88130ede007c01b80731ed2176c2f187191e7a0ab46668f36806f060c0398a8d01c62bf41e484df023605240d880911eba0d5c09084030252115c578401f80e6264457e824915d60eac00f8f5c80473bbc36e8033030601cc01a8a8d01c62bf4124854f006e2bac01183ab00763d7c3058b1e80771b74124803500e62bf401b8aeb07561424777854f0306008c83e8fab029a0524731913d205100de36e8073006a238c1af84f7011900d60c182ef0dba3452019c03305de0bcc0c18a0c806701cc50982f50306281a00fc0731e6201441e883d3005e04e41278159008e05346b983ef1c15006e017801b0475004654c816e801f098414a8204801b1aac10d4007803e404c01e84390076417c003803520ca003c831843d1d9e0d946aa834f00aa00440068e3707ae00cc79c8037017e01c439191b1034232d47e780c701de12dc88083a0807b00440068e37006a0f5c0198f39006e419405f80710e56201c0a5403b806a0f5c0198f39001a38dc01b801100761c8c03a403b80663ce483384b90022003471b800f20c60d2401a803707ae41ac1ba903b003e404c3ed91b106e210e421f8ecf1aca06840da803f119900d60068e37006a417c182803520be003c83180410076004401980350e723ce482f9067097226bc0068173025a003c831803d20d211b41a48e37006e007c80983710fb21f843ea872b083217944a685291f9e32cc767403d807600d482f800d1c6e001c0198f390022139c270817320ce132c25c83f5135d00ee832800f20c600d482f800d1c6e00441f88cd9009a1c8439185850faa00ec49c8b4720d100d60198f39001a38dc01b800700220d3c01a84d1079a3774832846108fa41b483490670b0e02e201ad06520d600cc79c800d1c6e00dc003800f20c6004423180bf07fa01c43958807006a3e0c055806f058641a201ac011001a38dc83583fd00663ce401b80bf00e21c848f1877d000e3ee40f18314801b001c00f9013001e418c019906520ce0034027834f080601fc0b58f83046241ac1fc81eb006a10f405e810b1d9d00d68338007001a100c1a7801f2026013c03f816b1f0608c401981eb006a24ec0684035800e00342019067069e007c809804f00fe05ac7c1823103d6003c019803d20d2138401a878b073625f41b3854b0c7e239422d403d800e00342019067069e007c809804f00fe05ac7c1823103d6060c007906320ca118c0198f390022161c4998a9d095e2d943ac8b590a56201c40f8b6d1f9e123c29280eb0176016c50d40358afe001a006d06720ca001c007906300663ce4008905f008a0d241f6843b09720dc43fa87d90fbe14a43ea87f7105a187483581f10a4e148c2c284d100cd001e003801f202600f483083d7012e083a003c0331e72003400f90130342001c76781b51f9e) (q (ReplayFast.packedGroup 6 0xdbc6e285f280971b7461f870300a9010e50080e717ed00e6301806e80370a745f94005800a08d401c86a30d0a1a0435286a70086006c12b8da704a2377c1e8804d0096328c64c404b87ba0fac64b40438086001401c86ed0dd6012c027805904aa43a40318de9000a1a8c34286810d4217f40544059809e010c0258005046a01a464f80591b85013e021804b000a08d40278aa500d3001411a850d0201013e00280390dda1bac874804f00c71d842868454809f095400286a30d0a1a0435085fd009e02a46e6404f800a08d41f183e11be1012e002823500721bb435186a50dd6332c0258cc30732237422d8cc506a20f941cf804f18fd012e002823507de3342021c6a30d4a001437680390dd602440258063008623741cc823500d20fcc1f78de080d336dc1fc8db8808708d437686a30d4a1bac6e183ef07fa36cc0218c9880c7012c0488005046a00e437686a30d4a1bac6f48dcd11ba0e646dd83ed1be1012e002823500960f9402cc3e91bc1012e048804b000a08d437686a30d4a1bac6f48ca907b2010c6dd404b8122001411a86ed0d461a9437583dd07c636dc64f8043873203742da804f0395001e0818e1c800b1df43508043003e3664002803900b2018c0258255000e01c41248069016901c601c80430d42007c6cc805900c61a8c06c813900ee33e2031c0430d461a840384059800a1a84021801f1b3200e434086eb00b2012c85181f1123a02d202cc6850d02095476291ae809734c437686ef0dd632440568153190e025a002c6a10086007c34286811b3202d400285d9078236142fe8d9704a2095423d8d431922363415d8d88800b010c350801f1b3200140f880b521460f5c1248069000e095464880390dda1a8c37786a10d4a1bac35380110096255404b919100b2059c0898cbd1a2633e40d081db019225240a78721033e061c4a9806280d3178c2ef8d8508fe3672002c6eb0d421a9c021801f1b3200e437686a30d021bbc35280b5123a026c034804b00e236546c68097232201640b381131a7232f46898cf90342032403b80051b12108c0fb821d0882360a04dc6850dd625a2034c6850d021a2434384290ac5019e1648e48808702d43768a5b00d2366403e813d00721a8c34286810d421bac021866700ce036405282491b0a17742f18d9d000e0cec33140439b3200e4021809b014b1bb4351868706ae11f429e80f71b29026e64883d71b1a217439588070e4202fc6cc8d850812026c0158715027610e467c8127020e36742408d9480d300e4034409b8d461a9c82d82f880d301cc32082ae808700e437686850d021a1c2ec83c10bfa365c128848100d214f40218ca51bea37246a48de50576375a021c6a30d42035201cc6a101561a043448039014e0b940578043014a3242021c03906720cfc0578131025e34c426886ed0d421a943538d91008605840898e672146065c04d40af814e00e4340868905d1029e01c824d014d02b60578cf88073029c05c80ad04a2350c64880390efa4b842ec84d1079636141058d8c815b029c3428681016e1a2437780ad016902e605386850d0209542fe83cb1c1d02de1e585fc815b0c6400e40a78d461a8435286eb0d4e1df40538249015a02dc05480111a5a012c3f380bb05721eac41c86d90502024405c8603038e0d8c0af845f1a8902e605b80a7017102ee35386a30d4202dc00880a70fce089405cc6a10d46319c3828212816f02b46cc40af9922051c69840ad8d4202ae00f8a351a89029e51986a31c3a181408180731b31029626886a50546010a03ac23700e902866338a4b1e1a2a9a04ecae30329009e36b886b0f4e1c24365802681370c940e890be804f009c68c40999d0201f4571401f806a007a049ce8103d9021e2138ad90bad01d61d980fe80631e9c3db80df0ab21f041928065038a07f4225809b0511005e3658d4500621c2406c80730e06005c03a84ad1dde47143f58ff080eb1c2406c807300e9005e38480d900e6005c03acf5500fe1b5a00bc7030e12280400b85171dde0c5c5fb401781b201cc381870914021b5c0c18d19010e2fdc49d8927159e3bbc00b403185421c2c38480d900e61c0c36581b7063a335c62a80310dae1aac7aa8c730d7e280403a8d4f0b5e021e073867680eb0a8437186a5094a24ec49380fd00ea3412018c2a119ae21cc18e81b70dc601fc36386bf1402145c5fb86a5094a24ec4938acf01fa23c410c80750061004e69a84e321f1000600080128087010c6c84085a48e45940be824b0859020e07581c9056d0206382805480431c2c010405581261b74621404381d2337a00fc01f21460bc40c180428043015456e8020804f133c01340339496291c3238a4e805b2a840198a0c80030004381870912bd000636e80a5114a22d400089170142020c0408085090a1dac36c827c8003029445288b50156254404c80a7128a1a8c04e8083010e0204042854f000222f446388f506161f1436c87fb108200b413f859b0c49029e0558951116a029c05040ab8142029445288b50106020404282ab035a02ac18e88f509061f143e386d90ff61db46818485128a245c016845d001502ae45a80ab0dbe029445280990106021c04086f704ea153c4978821122d02ae04080850d4e1bac35286ef0d46231c48b894501561e8468140ab814a229404c8083010e) (ReplayFast.packedGroup 6 0x12603c87b70e0a024c57d80a70035008e36e81831a29001e36e80ad030602bc01a8005000e34540c186dd015e00d403c805900461eac03b810c804720e4419870500fd001e0488005015a01e43be80b10022084c0548039044a01dc062802300921eac3d2836300aa212c03586d922ca125400382810aca10fc2964091800a02b403c80cf016200441098039044a01dc062807d0f560d8c36c88410502024414c84571ade2a22067c0791a2a001408682251baa01da02cc04300b2010203cc6dd03063454777807901d60182066c02101d6004a03cc0791a9d032e2ad80c990fa2a22063c0bd1ae101e62a785991dde060c0ff86dd00f202bc382802101c6004a062c0771606071a061c3a70469030628a8234817f0eac11a404b8aee012a05ec575009502ee2a3804a817319f47eb85c7102619ec6b540b7954608945324005800a2dba013c005004d02c600287e681430014050402d800a00b2057c0052145023e002808e806f001401b4051800a014201dc005007502b60028248814b00141c0409f800a09a204ec0050355024e002824280ff0014786407d800a057a03dc005059501e6002832a80eb00143e9406d800a258a035c005184101760028bb080af00145784055800a2f1a023c005149501160028a7e808700145414041800a31f201ec005179500ce0028b6280630014612402f800a2c8a012c00516bd00860028ad6803f001452c401b800a2c7a009c005149d00260028a12800700140c18009004a1f4c00d800316de089400980412146039c15a8077046a1eac3d68a89107220444c388f719fe0d8c3368ec11841004e0028183001200940018b6f044a351400d8eef006600145448db11b1e37bc03d4003800a190c3e98d45003e00f40ff801b002616a401281831dde00bc019895b0042028c5e380950062000a01ecde71c0e1902018c981128100be38280051a8a007c0ff87d3004a259c77780330cda19c401080a31796025478240218c7e09cc5ca825715c5007e002801b0026428c00f8020804b001453f8a7b0c8e2a0a010c0050fa6190c6f385a90036060c0048a89003a005c70383d516fa357412888df172a383431f8ff71e7e356c30f8f48803b00146e58214802f00144cf4013800a1f4c3218de70b52060c00480df01d6039c01990a3064a07e4009823704ae09445be818c80272e5470686f10c7e3232004c00515ae01546854007894e012a002c00500120294009800b000e35446a3916906bd004e0528009000a004c00381b710e601ac8a680f480270294002838b0bd20294002818300da00f469f400b9e42351a004cd3f001600640028183070a3bbc6e888650026005c03f82fd1b26160c0588008802f001430680a480270c5c002400b800a001c005801d06be0292005c01d000a001c04e800b000a0e2c8b0873d0de2082428780cb00b9002e1c286a9000a001c04e804700fe1b5c43587a700da087c0c18020800b34fc381800b03e2001473f80a50b5e060c1c2870912c2029c0188b211ea6087c11782371b161ebc43786d70a26145c11a8a011dde01f403c400b800a39fc05285af070a18ec0058709002601a405380eb0a8e2c843d9804a80271c2412d8a4c801702946f68e7f0a26145c11a806d12560df438480991401001638480a5001600c410f85af070a2a045b0800504ee31e2002c0a516c22a040058031046e087c73f85af070a1b7c31d889f0822096c52680eb03ae0c6c0258c23004a00142db8bc9013e1784614400b9cfe02942d78385002e21ac43487a7101620543848b6105263fe414b87b7149a087c06f804300da07b407f81fb046a31cc31f8513008a16ac00582d306c6004c25d8c2300ae00ba022ca810f8231e47e2832904c900c60368030805f064446b85530c7616ac03a835b005e08bc049804501fd02960528e1c813b1b2c052862880f307fc03c809c813307fc04c40a5814a0c3a055c53d0095029e19c831d18b601aa052c10301b201cc00b886b032616ba04dc3690469025e27d823481030d8c1b6840b046901de11282b8800b001413a4071800a2dc2037c0051ced01a600288bc80c700140e1402380461d0c3da40239a8a008c2508d448083010401a90a2804f2d8c56b8c6b1506009c63d4059844a1d42013c7b70f561b641128e2e804b00142d58ded091206041e1830d042212cc83f40079a7e21940038a610061001e0028245006201640c1800700c601bc01386df0b5618ec69f854f00e222f411b8077021e432c0668069105e009203bc005000e00c403780271a7e153c0c1824500c601c431d88bd0f16009631d85ab004901c61d283c680d318ec11a831100d20c1a013c6cb1a8a016401385390469009e002803100b2018c0f88d9b000e08dc1228183046a172c013893b1ba2432c2728310804f001401880070a9e173445e818300b207c410f807f0d52009a037c60d000d018e0318d3e80d344fc2f784770ca9018e002854f000e00c403183830b9a22f44e2801d1715018e08082348063001c07f8aff000e018c02c8183046a0c9407f85590c7e133436587030e1234546a28d4f1bb60b041b5911922363d4c2898b610d2e091c36b803110d5018e0038105000e133402c8183046a1b2c1bc85be80b3060c38185c880ab191c414404f8c1608d2012c7cb0049012e040804a809b))) (q (ReplayFast.packedGroup 6 0x1eb400391650eda009400a8c9b00c2096c0658850801735140ff80030cf619e4685801300f2353c02a8bcf0016087c15b87ad102212fc04d8f171dde2a4404c400b8b7202b42d08cf71511000e0228d0b0026351403c8bcf0016087c0038025000601cc0148ba1151201d40f94003808a010400d8cf71512000c007400b9a16351403c802b05260a44012801b001601cc6b4804702f20032015c0551a9e011468580131a8a01e402082b70f4a1eb48b2876d005601ac0038015004a126464d900500c21be412d80c88057125c3598718802b02ec05e8d7110a2028c00a40139a8a01e46a78055000a01f40c18d0b00fe004c33e83a2803b03ac00e401386de0adc33e87ad10220132003cd45000e07fc0098596804f03346a5401f86162a2200ec497097d00660038d44802b005401d4009801200466f78006801302b4002859d00f2060c0038009011a004401c809d04ce01fc00d82910d720adc3d587a510721c640e3849506c6212c03e4009830602b40028079004e0024022807f10663bbc41e803f008d00260c180ad1a2a01e4002859d001200640864009800a16740398eef005600dc00f8009003a1512015c07905221c142fc82250085009e2ce8a6500aa02dc551801900e617e4148805680271b74371831d014e2f7465c80b5009611e42bc8023000e1b740c188651a2a004c14880b080271b74778855b0056010c0098d4b0316020c16d8225004e0012015c1830dba3bc42ad870500c2353c035809701420b6c013c0650caa02942098a8880471904003402190ca001a000c08f00da010c0198d4b052a125c3e180af00f2060c3208021012e12f45538809102608941118221248e205438c87af09ba136c57d811f017e030c03380011f8a169a006c2b90f5a00340d7401d803e025402b4019844a2c1403b401580c2003608680950149001e0c186dd1a2a1b740068007015e00d403c801505222bec3d287b1058a003436e80af006a00643828bcf016a15e4240806b0272047445f86fd1f31006600686dd015e00d45c88041016a15e4240813900f6368a00ac10d0162359c00c809315124c4c13b8de7044a0012006c6dd001a001c0c180af006a01e400e86c300b600540fe833f0146044c01d8f4f1e8a043403086ff012a00f200ac007003a1b0c0c1805b0dba353c00686dd014a01e436e80af000e0074361818300b60054015802302360ebc01388130f5e00d468a807915f60124017402b830600d403c8d6700322e840868a8900063454002859f00b1008e0c186dd00463452013c0c101361302011c0230dba02bc01387050035009e01a80790d6a0a4457d87a50f620b44194832d06860c7438280248047001c00e86c30306016c00686dd015e00d403c8021008600bc01e8d4b00460ca413280a300760254009402395f61eb440887a50f620a4416882cf0cea19dc11e85f301820edc002401d83061b74057803500f2007418e80a7011e008c1a18329004e0084017807b0522239a013c023001a060c36e80af006a01e42c9859510a202ec051811300763d3c2b28050802b1b740c188990029008e0138dd10045009e0c186dd015e00d45ee80b5001a07f4051801d014e04e4003807907823744089803b1e9e3c3c7a384d900a10076006800703061b7401381fd067e2f740158dd1003900ae12686c51faa0452011c6dd030601e44288022804f001c36e80af006a01e42c980270c9a33843be8114804f003436e81831bb2007605180af0076353c016801d00a1008e05780350226274c7a6400d8aa2496c0064015815e00d40458089114e0054464400d8aa2164400381830dba2f7405a805f0aa201e4025847904ca02bc01a87ef0de618fc0068a21215e00ac154826f0625003600280271a2a2a2408680530125001e36e80af006a001c031800d009e008c02e810c809f02b42a88069009e19641c3845f144629c202ec6dd014a018c0068007010e1b740c180af006a01bc02e86e300e200ec04a806080bb003400386dd1b7e02bc01a80ad00f209b40598a8900ea168402c400d8dba060c0578035000e02b403c863b151201d42d0800d021a345402cc1f30125003636e810d0dba02b4053800d015e018c0c18035000e01bc31f863b1512168402c8d15015a029c00680a9015a18ec54485a100ea18fc378807915f60a443d587a50e32210424a862108220244055849911220172048c63b0dca027a02cc1830dba02bc01a80791a16353c00d8afb0522372c3d2871900d6016424c80bc80df1df4056818300f2153c11f804f1a16011402086b100d218ec31f8a8900ea01542d081f3004a029c00d8afb05221eac3d28719108212543108891082202ac02580b480d301140c18d0b015a01e40348dbf004a09b40598a8900ea16840f94063800e1b74048854f00de03140318074818b1b74057803521b9018e36f863b00c61662037c66310e21b7c31d806e8123001c36e8183015e00d403c809104b6044c7a840918dba02bc01a866300ea367c36e80750cc6001c01180af006a0244086809f815a2a242d0807500f207cc04980ad1512168403a8079063a029c032800d014a02c457d82910f561e9438c88410c42224420880bb017a012c691809e8163006c054c705005d02460c1807910a2044c7b640598dba04340c1885100aa018405180950075) (q (ReplayFast.packedGroup 3 0x353c030802703fe0434000800b001a00140048225010202e2006c00d0ece326c800803c801700040018d4500161c140868e8d0556009c0308d4f00e60a4c018802303162a9c8b58225101200340024001800635140058705003207fc039802f1d1a018417f80bb001e00c477c80008017000c38280191d1a0aac6a78d4500c2009c0868ff90f5a1db4408800b014a326c0078017003a0d8c2f4809a801f02ec063400b8aa2002c0188d710ab614bc05e400380063512006d247093205f4042801e80070044001400b92ae37bc05740038306342c0098d4500f2353c02a8045000619ec00580af006a35e4159806b0f4a) (ReplayFast.packedGroup 1 0x1b7400080211a8900060c180011a22000a000c001000e024a000c0030e0a006474682ab1a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36993 : (runProg 6 (evenMask 217) (s36993,get4 s36993 0) p36993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h88 h92 h96 h104 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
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
  have good : Claims4 f s36993 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7383 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z806 u72 72) u79 79),(R (R Z4902 u120 120) u127 127),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1839,Z5792,Z1839,Z1839⟩,⟨Z2665,Z6723,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3996,Z7620,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z5311 u86 86) u120 120) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z6889,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z480,Z4506,(R (R Z7828 u108 108) u116 116),Z480⟩,⟨Z1461,Z5483,Z1461,Z1461⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨Z3231,(R Z7025 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z612,Z4785,Z612,Z612⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6536 u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3493,Z7209,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7455,(R u65 Z26 65)⟩,⟨Z869,Z5007,Z869,Z869⟩,⟨Z1899,(R Z5814 u120 120),Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6762 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4111 u120 120),(R Z7674 u108 108),(R (R Z296 u72 72) u86 86)⟩,⟨(R u121 Z1274 121),Z5371,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),(R Z6012 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6908,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z514,(R Z4619 u127 127),Z514,Z514⟩,⟨(R u126 Z1536 126),(R (R Z5507 u120 120) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2264,(R Z6276 u104 104),Z2264,Z2264⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4812 u127 127),Z652,Z652⟩,⟨Z1763,(R Z5701 u127 127),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,Z7264,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R Z7525 u92 92),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5048 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R (R Z5836 u120 120) u127 127),Z1937,Z1937⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6825 u108 108),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4288,(R (R Z7749 u92 92) u104 104),(R u7 Z343 7)⟩,⟨Z1339,(R Z5405 u120 120),Z1339,Z1339⟩,⟨(R (R Z2162 u46 46) u58 58),Z6068,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6937,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4672 u127 127),Z548,Z548⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5558 u127 127),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2345,Z6356,Z2345,Z2345⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨Z693,Z4859,Z693,Z693⟩,⟨Z1797,(R Z5744 u120 120),Z1797,Z1797⟩,⟨Z2576,Z6632,Z2576,Z2576⟩,⟨Z3591,Z7300,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7590 u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5261 u86 86),Z1032,Z1032⟩,⟨Z1977,(R Z5857 u120 120),Z1977,Z1977⟩,⟨Z2863,(R Z6864 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z450,(R Z4359 u120 120),Z7776,Z450⟩,⟨Z1387,Z5427,Z1387,Z1387⟩,⟨Z2226,(R Z6132 u92 92),Z2226,Z2226⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6993 u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z564,(R (R Z4728 u120 120) u127 127),Z564,Z564⟩,⟨Z1706,(R (R Z5585 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2407,(R Z6436 u108 108),Z2407,Z2407⟩,⟨Z3446,(R Z7158 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4876,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,Z5770,Z1823,Z1823⟩,⟨Z2622,(R (R Z6674 u104 104) u108 108),Z2622,Z2622⟩,⟨Z3641,(R Z7341 u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7387,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4948,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5796,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2671,(R Z6738 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R (R Z7628 u108 108) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5323,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5972,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R Z4544 u120 120),(R Z7850 u108 108),Z484⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5493 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2251,Z6232,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7032 u108 108) u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z621,(R Z4796 u120 120),Z621,Z621⟩,⟨Z1751,Z5689,Z1751,Z1751⟩,⟨Z2461,(R Z6546 u92 92),Z2461,Z2461⟩,⟨Z3501,Z7229,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7470 u108 108),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z5018 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,Z5818,Z1911,Z1911⟩,⟨Z2757,Z6773,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),(R Z4120 u127 127),(R (R Z7678 u104 104) u108 108),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z6022 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6913 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,Z4632,Z519,Z519⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3357,(R Z7072 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z663,Z4822,Z663,Z663⟩,⟨Z1771,(R Z5705 u120 120),Z1771,Z1771⟩,⟨(R u121 Z2535 121),(R Z6584 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7270 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7533,(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5053 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,Z5841,Z1956,Z1956⟩,⟨Z2830,(R Z6842 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R (R Z7755 u92 92) u108 108),(R u1 Z398 1)⟩,⟨Z1347,(R Z5409 u120 120),Z1347,Z1347⟩,⟨(R Z2185 u108 108),Z6080,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3069 u127 127),(R Z6949 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z552,Z4702,Z552,Z552⟩,⟨(R u1 Z1666 1),(R Z5563 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z6390,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7131 u92 92),Z3415,Z3415⟩⟩,⟨⟨Z700,Z4863,Z700,Z700⟩,⟨Z1805,(R (R Z5751 u120 120) u127 127),Z1805,Z1805⟩,⟨(R (R Z2586 u54 54) u58 58),Z6642,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3606,(R Z7310 u92 92),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7594 u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5275 u86 86),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R Z5861 u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6870 u108 108),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z458,Z4392,(R Z7785 u116 116),Z458⟩,⟨(R Z1391 u92 92),Z5447,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2234,(R Z6152 u104 104),Z2234,Z2234⟩,⟨(R u126 Z3199 126),(R (R Z6999 u92 92) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,Z4735,Z574,Z574⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨Z2420,(R Z6456 u92 92),Z2420,Z2420⟩,⟨Z3454,(R (R Z7168 u108 108) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z765,Z4887,Z765,Z765⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨Z2651,(R (R Z6682 u104 104) u116 116),Z2651,Z2651⟩,⟨Z3647,(R Z7356 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7405,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4963 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨Z2678,(R Z6744 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z247,Z4060,(R (R Z7650 u92 92) u116 116),Z247⟩,⟨(R u57 Z1239 57),Z5330,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R Z5990 u92 92),Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z488,Z4560,Z488,Z488⟩,⟨Z1487,Z5499,Z1487,Z1487⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨Z3318,Z7047,Z3318,Z3318⟩⟩,⟨⟨Z632,Z4803,Z632,Z632⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z6554 u92 92) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3517,(R (R Z7252 u92 92) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R Z7477 u116 116),(R u65 Z34 65)⟩,⟨Z899,Z5031,Z899,Z899⟩,⟨Z1920,(R Z5822 u127 127),Z1920,Z1920⟩,⟨Z2766,Z6787,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z326 71),(R Z4236 u86 86),(R Z7738 u92 92),(R u71 Z326 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5388,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6032,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6924,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,Z4644,Z535,Z535⟩,⟨(R Z1574 u32 32),Z5538,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6310 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4840,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1787,Z5715,Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z6600,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R (R Z7283 u104 104) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z7553 u108 108),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5193 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1968,(R Z5847 u120 120),Z1968,Z1968⟩,⟨Z2839,(R Z6847 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4328,(R (R (R Z7759 u92 92) u104 104) u108 108),(R u65 Z422 65)⟩,⟨Z1364,(R Z5414 u127 127),Z1364,Z1364⟩,⟨Z2189,(R Z6094 u116 116),Z2189,Z2189⟩,⟨(R u64 Z3089 64),Z6965,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z556,Z4715,Z556,Z556⟩,⟨(R u65 Z1692 65),(R Z5571 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z6404,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R (R Z7135 u92 92) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z704,(R Z4867 u127 127),Z704,Z704⟩,⟨Z1815,Z5756,Z1815,Z1815⟩,⟨(R Z2608 u116 116),Z6652,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3612,Z7326,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z163,Z3866,(R Z7601 u108 108),Z163⟩,⟨(R (R Z1073 u86 86) u87 87),(R Z5299 u86 86),(R (R Z1073 u86 86) u87 87),(R (R Z1073 u86 86) u87 87)⟩,⟨(R u7 Z1995 7),(R Z5866 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2886 64),(R (R Z6879 u108 108) u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z464,Z4408,(R Z7801 u116 116),Z464⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨(R Z2238 u108 108),Z6176,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3207 126),(R Z7005 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4742,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1734,Z5668,Z1734,Z1734⟩,⟨Z2426,Z6470,Z2426,Z2426⟩,⟨Z3469,Z7179,Z3469,Z3469⟩⟩,⟨⟨(R Z781 u32 32),(R Z4891 u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨Z2657,(R (R Z6694 u108 108) u116 116),Z2657,Z2657⟩,⟨Z3661,(R (R Z7360 u92 92) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7444 u92 92),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4978 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5806 u127 127),Z1893,Z1893⟩,⟨(R Z2691 u20 20),(R Z6754 u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z269,Z4084,Z7661,Z269⟩,⟨(R u121 Z1265 121),Z5353,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6902,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z492,Z4584,Z492,Z492⟩,⟨Z1498,(R Z5503 u120 120),Z1498,Z1498⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨Z3325,(R Z7058 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z647 u79 79),Z4807,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1759,(R Z5697 u127 127),Z1759,Z1759⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R Z6562 u92 92) u116 116),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3524,(R Z7256 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7488 u116 116),(R u1 Z38 1)⟩,⟨Z910,Z5042,Z910,Z910⟩,⟨Z1924,(R Z5831 u127 127),Z1924,Z1924⟩,⟨Z2771,Z6812,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4252 u86 86) u127 127),(R (R Z7743 u92 92) u104 104),(R u7 Z336 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5401,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6929,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4663 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1580 96),(R Z5550 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,⟨Z3382,(R Z7097 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z683,Z4845,Z683,Z683⟩,⟨Z1792,Z5736,Z1792,Z1792⟩,⟨(R u121 Z2551 121),(R Z6614 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3582,Z7295,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z7569,(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5220 u86 86),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z1973 u104 104),Z5853,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2848,Z6857,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4344,(R (R Z7765 u92 92) u108 108),(R u65 Z430 65)⟩,⟨Z1379,Z5422,Z1379,Z1379⟩,⟨Z2207,Z6112,Z2207,Z2207⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6976,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z560,(R Z4723 u120 120),Z560,Z560⟩,⟨(R u65 Z1700 65),(R Z5580 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z6424,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7146,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),Z4872,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z5760 u127 127),Z1819,Z1819⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨Z3632,Z7334,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3976,(R Z7608 u108 108),(R u84 Z181 84)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5307 u86 86) u120 120),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5870 u120 120) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4420 u127 127),(R Z7812 u108 108),Z473⟩,⟨(R Z1418 u20 20),Z5471,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2243,(R Z6194 u92 92),Z2243,Z2243⟩,⟨(R u64 Z3217 64),Z7016,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z599,(R Z4770 u86 86),Z599,Z599⟩,⟨Z1739,Z5672,Z1739,Z1739⟩,⟨Z2432,Z6484,Z2432,Z2432⟩,⟨Z3473,Z7196,Z3473,Z3473⟩⟩,⟨⟨(R u96 Z796 96),Z4896,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1835,(R Z5788 u127 127),Z1835,Z1835⟩,⟨(R Z2661 u116 116),Z6708,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3671,Z7367,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R Z7384 u108 108),(R u1 Z6 1)⟩,⟨Z811,(R Z4903 u127 127),Z811,Z811⟩,⟨Z1848,(R Z5793 u120 120),Z1848,Z1848⟩,⟨Z2667,Z6725,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4003,(R Z7621 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5312 u86 86) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u104 104),Z5960,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6891 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z481,(R Z4510 u127 127),(R (R Z7843 u104 104) u108 108),Z481⟩,⟨Z1464,Z5484,Z1464,Z1464⟩,⟨Z2248,(R Z6216 u104 104),Z2248,Z2248⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7027 u104 104) u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z615,Z4787,Z615,Z615⟩,⟨Z1746,(R Z5679 u127 127),Z1746,Z1746⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6538 u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3495,(R Z7217 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7464 u108 108),(R u65 Z27 65)⟩,⟨Z881,Z5008,Z881,Z881⟩,⟨Z1900,(R (R Z5815 u120 120) u127 127),Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),Z6763,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4112 u120 120),Z7675,(R (R Z297 u72 72) u86 86)⟩,⟨(R u121 Z1276 121),(R Z5372 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R Z6016 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6909,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z515,(R Z4620 u127 127),Z515,Z515⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5508 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2266,(R Z6280 u108 108),Z2266,Z2266⟩,⟨Z3352,(R Z7064 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z653,Z4816,Z653,Z653⟩,⟨Z1764,(R Z5702 u120 120),Z1764,Z1764⟩,⟨(R u57 Z2521 57),Z6576,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3534,Z7266,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R (R Z7527 u92 92) u108 108),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z5049,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5837 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,(R Z6827 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4303 u120 120),(R (R Z7752 u92 92) u116 116),Z387⟩,⟨(R Z1340 u92 92),Z5406,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2171,Z6070,Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z6938,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z549,(R Z4684 u120 120),Z549,Z549⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z5559,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2346,(R Z6362 u92 92),Z2346,Z2346⟩,⟨Z3390,(R Z7114 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z695,Z4860,Z695,Z695⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6634 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,Z7301,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7591 u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5266 u86 86),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z5858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z6865 u108 108),(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z452,Z4364,(R Z7782 u104 104),Z452⟩,⟨(R Z1388 u92 92),(R Z5428 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2228,Z6136,Z2228,Z2228⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6995 u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z565,(R Z4729 u127 127),Z565,Z565⟩,⟨Z1712,(R Z5586 u127 127),Z1712,Z1712⟩,⟨Z2411,Z6440,Z2411,Z2411⟩,⟨Z3447,(R Z7159 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z4880 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,(R Z5771 u120 120),Z1824,Z1824⟩,⟨Z2623,(R (R Z6676 u104 104) u108 108),Z2623,Z2623⟩,⟨Z3642,Z7342,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z7392 u108 108),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z4949 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5797,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2672,Z6740,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4039 u120 120),(R Z7643 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5324 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u121 Z2954 121),Z6895,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z485,Z4547,(R (R Z7851 u108 108) u116 116),Z485⟩,⟨(R (R Z1472 u30 30) u61 61),Z5494,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2252,Z6236,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7036 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z623,Z4797,Z623,Z623⟩,⟨Z1752,(R Z5690 u120 120),Z1752,Z1752⟩,⟨(R u64 Z2462 64),(R Z6548 u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3503,Z7232,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7474 u104 104),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z5019,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1914,Z5819,Z1914,Z1914⟩,⟨Z2758,(R Z6775 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R Z4196 u86 86),(R (R Z7683 u108 108) u116 116),(R u7 Z315 7)⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z6024 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,Z4636,Z522,Z522⟩,⟨Z1565,Z5534,Z1565,Z1565⟩,⟨Z2310,Z6296,Z2310,Z2310⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4823 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,(R (R Z5706 u120 120) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2538 121),(R Z6588 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R Z7274 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7540,(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z5054 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R Z5842 u127 127),Z1957,Z1957⟩,⟨Z2832,(R (R Z6843 u92 92) u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),(R Z4311 u127 127),(R Z7756 u92 92),(R u65 Z415 65)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨(R Z2186 u108 108),(R Z6082 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z6951,Z3071,Z3071⟩⟩,⟨⟨Z553,Z4703,Z553,Z553⟩,⟨(R u1 Z1672 1),Z5564,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z6392,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3418,(R (R Z7132 u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z701,Z4864,Z701,Z701⟩,⟨Z1808,(R Z5752 u127 127),Z1808,Z1808⟩,⟨Z2596,Z6644,Z2596,Z2596⟩,⟨Z3609,Z7314,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R (R Z7595 u92 92) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R Z5283 u86 86),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5862 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u87 87) u127 127),(R (R Z6874 u104 104) u108 108),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z459,Z4405,(R Z7791 u108 108),Z459⟩,⟨(R Z1392 u92 92),Z5452,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2235,Z6160,Z2235,Z2235⟩,⟨(R u126 Z3204 126),(R Z7000 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z577,Z4737,Z577,Z577⟩,⟨Z1724,Z5663,Z1724,Z1724⟩,⟨Z2422,Z6460,Z2422,Z2422⟩,⟨Z3455,(R Z7169 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z771,(R Z4888 u127 127),Z771,Z771⟩,⟨Z1828,(R Z5776 u120 120),Z1828,Z1828⟩,⟨Z2652,(R (R Z6684 u104 104) u116 116),Z2652,Z2652⟩,⟨Z3649,(R (R Z7357 u92 92) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7413 u92 92),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5802,Z1879,Z1879⟩,⟨Z2680,(R Z6746 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z259,Z4064,(R Z7651 u92 92),Z259⟩,⟨(R u57 Z1242 57),Z5332,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R Z5992 u92 92),Z2055,Z2055⟩,⟨(R u121 Z2958 121),(R Z6899 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z489,Z4564,Z489,Z489⟩,⟨Z1495,(R Z5500 u120 120),Z1495,Z1495⟩,⟨Z2256,(R Z6254 u92 92),Z2256,Z2256⟩,⟨Z3319,(R Z7048 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z635,Z4804,Z635,Z635⟩,⟨Z1756,Z5694,Z1756,Z1756⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6556 u92 92) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3519,(R (R Z7253 u92 92) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7478,Z35⟩,⟨(R u84 Z904 84),Z5032,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1921,(R Z5827 u127 127),Z1921,Z1921⟩,⟨Z2767,(R Z6789 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u86 86),(R (R Z7739 u92 92) u116 116),(R u71 Z329 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5389 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6925,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4645 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1577 u32 32),Z5540,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2323,(R Z6312 u92 92),Z2323,Z2323⟩,⟨Z3376,(R Z7085 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z679,Z4841,Z679,Z679⟩,⟨Z1788,Z5723,Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R (R Z7285 u104 104) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R Z7555 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5206 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,(R Z5850 u120 120),Z1969,Z1969⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R (R (R Z7761 u92 92) u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1365,(R Z5415 u120 120),Z1365,Z1365⟩,⟨Z2194,Z6100,Z2194,Z2194⟩,⟨(R u64 Z3090 64),(R Z6972 u92 92),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z557,Z4716,Z557,Z557⟩,⟨(R u65 Z1694 65),Z5573,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),(R Z6410 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7136 u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4868,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1816,Z5757,Z1816,Z1816⟩,⟨(R Z2610 u116 116),(R Z6656 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3613,(R Z7328 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,Z7602,(R Z164 u20 20)⟩,⟨(R Z1074 u86 86),(R Z5301 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1996 7),(R (R Z5867 u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2895 64),(R Z6880 u108 108),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z469,(R Z4412 u120 120),(R Z7806 u116 116),Z469⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨(R Z2239 u108 108),Z6180,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3208 126),Z7010,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4748 u120 120),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1735,(R Z5669 u120 120),Z1735,Z1735⟩,⟨Z2427,Z6472,Z2427,Z2427⟩,⟨Z3470,Z7182,Z3470,Z3470⟩⟩,⟨⟨(R Z782 u32 32),Z4892,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1832,Z5784,Z1832,Z1832⟩,⟨Z2658,(R Z6700 u108 108),Z2658,Z2658⟩,⟨Z3663,Z7363,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R Z7447 u92 92),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4995,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5808 u120 120),Z1894,Z1894⟩,⟨(R Z2692 u20 20),Z6758,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z271,Z4092,Z7667,Z271⟩,⟨(R u121 Z1268 121),Z5354,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z6004,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6904,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4588 u127 127),Z493,Z493⟩,⟨Z1499,Z5504,Z1499,Z1499⟩,⟨Z2260,Z6268,Z2260,Z2260⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨(R Z649 u79 79),Z4809,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1760,Z5698,Z1760,Z1760⟩,⟨Z2507,(R (R Z6564 u92 92) u116 116),Z2507,Z2507⟩,⟨Z3527,Z7259,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R Z7491 u92 92),(R u1 Z39 1)⟩,⟨(R Z915 u86 86),(R Z5044 u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1925,(R Z5832 u120 120),Z1925,Z1925⟩,⟨(R u126 Z2803 126),(R Z6814 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4272,(R (R Z7744 u92 92) u108 108),(R u7 Z338 7)⟩,⟨Z1322,(R Z5402 u127 127),Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z6056,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z6930 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4664 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5551,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2336,(R Z6332 u104 104),Z2336,Z2336⟩,⟨Z3384,Z7101,Z3384,Z3384⟩⟩,⟨⟨Z686,(R Z4846 u120 120),Z686,Z686⟩,⟨Z1793,Z5738,Z1793,Z1793⟩,⟨Z2556,(R Z6622 u116 116),Z2556,Z2556⟩,⟨Z3585,(R Z7297 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7572,(R u65 Z71 65)⟩,⟨Z1023,(R Z5231 u86 86),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R Z5854 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2849,(R Z6858 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),Z4348,(R Z7767 u92 92),(R u65 Z431 65)⟩,⟨Z1384,Z5423,Z1384,Z1384⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z6977 u104 104),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4724 u120 120),Z561,Z561⟩,⟨(R u65 Z1701 65),(R Z5581 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨Z3441,(R Z7147 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4873 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5761,Z1820,Z1820⟩,⟨Z2616,(R Z6666 u116 116),Z2616,Z2616⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3984 u86 86),Z7612,(R u84 Z183 84)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5308 u86 86),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5871 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6886,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,Z4472,(R (R Z7813 u108 108) u116 116),Z476⟩,⟨(R (R Z1419 u20 20) u32 32),Z5473,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2244,(R Z6196 u92 92),Z2244,Z2244⟩,⟨(R u64 Z3219 64),(R Z7018 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z602,(R Z4774 u86 86),Z602,Z602⟩,⟨Z1740,Z5673,Z1740,Z1740⟩,⟨(R Z2449 u79 79),(R Z6488 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3475,(R Z7198 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z797,(R Z4898 u120 120),Z797,Z797⟩,⟨Z1836,Z5789,Z1836,Z1836⟩,⟨(R Z2662 u116 116),(R Z6712 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,Z7371,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,Z7385,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4935 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5794,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2668,(R Z6726 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4004,Z7622,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5320,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z5964,Z2032,Z2032⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,Z4524,(R (R (R Z7844 u104 104) u108 108) u116 116),Z482⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5487 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7029 u104 104) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨Z1749,Z5680,Z1749,Z1749⟩,⟨Z2454,(R Z6542 u92 92),Z2454,Z2454⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7465,(R u65 Z28 65)⟩,⟨Z882,Z5010,Z882,Z882⟩,⟨Z1905,(R Z5816 u127 127),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6769 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4115,(R Z7676 u116 116),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6018,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6911,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z517,Z4624,Z517,Z517⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5524,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2267,Z6284,Z2267,Z2267⟩,⟨Z3353,Z7067,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4817,Z654,Z654⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z6578,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z7267 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R (R Z7529 u92 92) u116 116),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5051 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5839,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,(R Z6840 u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4304 u120 120),(R Z7753 u92 92),(R u1 Z389 1)⟩,⟨Z1341,(R Z5407 u127 127),Z1341,Z1341⟩,⟨Z2180,Z6074,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6939,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z550,Z4687,Z550,Z550⟩,⟨Z1659,Z5561,Z1659,Z1659⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3412,(R Z7128 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z696,Z4861,Z696,Z696⟩,⟨Z1802,Z5748,Z1802,Z1802⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6636 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3594,(R Z7303 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R (R Z7592 u92 92) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5267 u86 86) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5859 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6867 u116 116),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z453,(R Z4368 u127 127),(R Z7783 u108 108),Z453⟩,⟨(R Z1389 u92 92),(R Z5430 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2232,Z6144,Z2232,Z2232⟩,⟨(R u126 Z3197 126),(R (R Z6996 u92 92) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z566,(R Z4731 u127 127),Z566,Z566⟩,⟨Z1717,Z5656,Z1717,Z1717⟩,⟨Z2413,(R Z6444 u116 116),Z2413,Z2413⟩,⟨Z3449,(R (R Z7163 u104 104) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R Z4882 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z5772,Z1825,Z1825⟩,⟨Z2632,(R Z6678 u104 104),Z2632,Z2632⟩,⟨Z3644,(R Z7353 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R (R Z7393 u108 108) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4950,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5798,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2674,Z6742,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4044,(R Z7646 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5325,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u121 Z2955 121),(R Z6896 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4548,Z486,Z486⟩,⟨Z1481,(R Z5496 u120 120),Z1481,Z1481⟩,⟨Z2253,Z6240,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7038,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z625,(R Z4798 u127 127),Z625,Z625⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨Z2463,(R (R Z6550 u92 92) u104 104),Z2463,Z2463⟩,⟨Z3505,Z7235,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7475 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z5020 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1918,(R Z5820 u120 120),Z1918,Z1918⟩,⟨Z2761,(R Z6777 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u86 86),(R Z7735 u92 92),(R u7 Z316 7)⟩,⟨Z1290,Z5382,Z1290,Z1290⟩,⟨(R u121 Z2121 121),Z6028,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z6922 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z523,(R Z4640 u120 120),Z523,Z523⟩,⟨Z1566,Z5535,Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),Z6300,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4824,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1777,(R Z5707 u127 127),Z1777,Z1777⟩,⟨(R u121 Z2541 121),Z6592,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R Z7278 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,Z7546,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R Z5055 u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,Z5843,Z1959,Z1959⟩,⟨Z2834,(R (R Z6844 u92 92) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),Z4313,(R (R Z7757 u92 92) u116 116),(R u65 Z418 65)⟩,⟨Z1358,(R Z5412 u120 120),Z1358,Z1358⟩,⟨Z2187,(R Z6084 u104 104),Z2187,Z2187⟩,⟨(R u64 Z3076 64),Z6953,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z554,(R Z4707 u127 127),Z554,Z554⟩,⟨Z1680,(R Z5565 u127 127),Z1680,Z1680⟩,⟨(R u126 Z2384 126),(R Z6394 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R (R Z7133 u92 92) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z702,(R Z4865 u120 120),Z702,Z702⟩,⟨Z1813,Z5753,Z1813,Z1813⟩,⟨Z2605,(R Z6646 u116 116),Z2605,Z2605⟩,⟨Z3610,Z7320,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7596 u92 92),Z141⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5285 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5863 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2883 64),(R (R Z6876 u104 104) u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z461,Z4406,(R Z7798 u104 104),Z461⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z6168,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3205 126),Z7001,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z583,Z4739,Z583,Z583⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨Z2423,Z6464,Z2423,Z2423⟩,⟨Z3456,(R Z7172 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z779 u32 32),Z4889,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1829,Z5777,Z1829,Z1829⟩,⟨Z2655,(R Z6688 u104 104),Z2655,Z2655⟩,⟨Z3651,(R (R Z7358 u92 92) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7417,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4965 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5804 u120 120),Z1885,Z1885⟩,⟨Z2683,Z6749,Z2683,Z2683⟩⟩,⟨⟨Z267,Z4076,Z7654,Z267⟩,⟨(R u57 Z1248 57),Z5336,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6900,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z490,(R Z4580 u120 120),Z490,Z490⟩,⟨Z1496,Z5501,Z1496,Z1496⟩,⟨Z2257,(R Z6256 u92 92),Z2257,Z2257⟩,⟨Z3322,(R Z7049 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z644,Z4805,Z644,Z644⟩,⟨Z1757,(R Z5695 u120 120),Z1757,Z1757⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6558 u92 92),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3521,(R Z7254 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7483 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z5040,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1922,Z5828,Z1922,Z1922⟩,⟨Z2769,(R Z6791 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R Z4247 u86 86),(R Z7740 u92 92),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R Z1312 u58 58),Z5390,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),Z6044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6926,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4648 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1578 u32 32),(R Z5541 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2325,Z6316,Z2325,Z2325⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩,⟨⟨Z680,Z4842,Z680,Z680⟩,⟨Z1790,Z5730,Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z6604,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7287 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7557 u104 104) u108 108),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5218 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1971 u104 104),(R (R Z5851 u120 120) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2842,(R Z6854 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),Z4336,(R (R Z7763 u92 92) u108 108),(R u65 Z427 65)⟩,⟨Z1366,(R (R Z5416 u120 120) u127 127),Z1366,Z1366⟩,⟨Z2196,Z6104,Z2196,Z2196⟩,⟨Z3091,Z6973,Z3091,Z3091⟩⟩,⟨⟨Z558,(R Z4717 u127 127),Z558,Z558⟩,⟨(R u65 Z1695 65),Z5577,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z6412 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4869,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5758 u120 120),Z1817,Z1817⟩,⟨Z2611,(R Z6660 u108 108),Z2611,Z2611⟩,⟨Z3620,Z7329,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3875,Z7604,(R Z165 u20 20)⟩,⟨(R Z1075 u87 87),(R Z5303 u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1997 7),(R Z5868 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6883 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z470,Z4415,(R (R Z7808 u104 104) u108 108),Z470⟩,⟨Z1410,Z5466,Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7011 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4749,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1736,Z5670,Z1736,Z1736⟩,⟨Z2428,(R Z6476 u104 104),Z2428,Z2428⟩,⟨Z3471,Z7185,Z3471,Z3471⟩⟩,⟨⟨(R Z783 u32 32),(R Z4893 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1833,(R Z5786 u120 120),Z1833,Z1833⟩,⟨Z2659,(R Z6702 u116 116),Z2659,Z2659⟩,⟨Z3665,Z7364,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R (R Z7449 u92 92) u108 108),(R u65 Z24 65)⟩,⟨Z859,Z5000,Z859,Z859⟩,⟨Z1895,Z5809,Z1895,Z1895⟩,⟨Z2719,(R Z6759 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4096,Z7672,(R (R Z294 u72 72) u86 86)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6905,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4596,Z503,Z503⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5505 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2261,Z6270,Z2261,Z2261⟩,⟨Z3328,Z7060,Z3328,Z3328⟩⟩,⟨⟨Z650,(R Z4810 u120 120),Z650,Z650⟩,⟨Z1761,(R Z5699 u120 120),Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R Z6566 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R Z7261 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7495,(R u1 Z40 1)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1928,(R Z5834 u127 127),Z1928,Z1928⟩,⟨(R u126 Z2806 126),(R Z6816 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4276,(R (R Z7746 u92 92) u116 116),(R u7 Z339 7)⟩,⟨(R Z1336 u92 92),Z5403,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6062 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6934,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,Z4667,Z546,Z546⟩,⟨(R u96 (R u88 Z1634 88) 96),Z5552,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,⟨Z2342,Z6340,Z2342,Z2342⟩,⟨Z3385,(R Z7103 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z689,Z4847,Z689,Z689⟩,⟨Z1794,(R Z5740 u120 120),Z1794,Z1794⟩,⟨Z2560,(R Z6624 u116 116),Z2560,Z2560⟩,⟨Z3586,Z7298,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7588 u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z5248 u86 86),Z1025,Z1025⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨Z2850,(R Z6859 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z436,Z4350,(R (R Z7768 u92 92) u116 116),Z436⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨Z2212,Z6124,Z2212,Z2212⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R Z6980 u116 116),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z562,(R (R Z4725 u120 120) u127 127),Z562,Z562⟩,⟨(R u65 Z1703 65),(R Z5583 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z6428,Z2402,Z2402⟩,⟨Z3443,(R Z7154 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4874,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z5766,Z1821,Z1821⟩,⟨Z2619,(R Z6668 u116 116),Z2619,Z2619⟩,⟨Z3635,(R Z7339 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3988,(R Z7618 u104 104),(R u84 Z187 84)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5309 u86 86) u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5872 u120 120) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z478,Z4485,(R (R Z7823 u104 104) u108 108),Z478⟩,⟨(R (R Z1420 u20 20) u32 32),Z5479,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨(R u64 Z3220 64),(R Z7022 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(R Z4780 u86 86),Z609,Z609⟩,⟨Z1741,Z5676,Z1741,Z1741⟩,⟨(R (R Z2450 u79 79) u127 127),Z6492,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u96 Z800 96),Z4899,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1837,Z5790,Z1837,Z1837⟩,⟨(R Z2663 u116 116),Z6713,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3689,Z7377,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7386 u116 116),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5795 u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2669,Z6731,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4012,(R (R Z7623 u104 104) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4528,(R (R Z7849 u108 108) u116 116),Z483⟩,⟨(R (R Z1470 u30 30) u61 61),Z5492,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2250,(R Z6228 u116 116),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7031 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z620,Z4795,Z620,Z620⟩,⟨Z1750,(R Z5686 u127 127),Z1750,Z1750⟩,⟨Z2459,(R Z6544 u92 92),Z2459,Z2459⟩,⟨Z3500,(R Z7223 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,Z7468,(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z5014,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1909,Z5817,Z1909,Z1909⟩,⟨Z2755,Z6770,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z305 7),Z4116,Z7677,(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R Z5379 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6020,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z518,Z4630,Z518,Z518⟩,⟨(R u126 Z1545 126),Z5527,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2268,(R Z6288 u116 116),Z2268,Z2268⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩,⟨⟨Z657,Z4818,Z657,Z657⟩,⟨Z1767,(R Z5704 u127 127),Z1767,Z1767⟩,⟨Z2530,Z6580,Z2530,Z2530⟩,⟨Z3564,(R Z7268 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R Z7530 u92 92),(R u1 Z45 1)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨Z1955,(R Z5840 u120 120),Z1955,Z1955⟩,⟨Z2827,(R Z6841 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),Z4307,(R (R Z7754 u92 92) u104 104),(R u1 Z392 1)⟩,⟨Z1346,Z5408,Z1346,Z1346⟩,⟨(R Z2183 u108 108),Z6076,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3060 121),Z6940,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z551,Z4688,Z551,Z551⟩,⟨(R u1 Z1663 1),Z5562,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z6380,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7130 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z699,Z4862,Z699,Z699⟩,⟨Z1803,(R Z5750 u120 120),Z1803,Z1803⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6640 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3595,Z7304,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R (R Z7593 u92 92) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5274 u86 86) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5860 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z6869 u104 104),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z456,Z4380,Z7784,Z456⟩,⟨(R Z1390 u92 92),Z5444,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨(R u126 Z3198 126),(R (R Z6997 u92 92) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z573,(R Z4732 u127 127),Z573,Z573⟩,⟨Z1720,(R Z5660 u120 120),Z1720,Z1720⟩,⟨Z2418,Z6448,Z2418,Z2418⟩,⟨Z3451,(R Z7167 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z758,(R Z4886 u120 120),Z758,Z758⟩,⟨Z1826,(R Z5773 u127 127),Z1826,Z1826⟩,⟨Z2634,(R Z6680 u104 104),Z2634,Z2634⟩,⟨Z3645,(R Z7354 u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R Z7397 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4951 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5799 u120 120),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2677,(R Z6743 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4048 u127 127),(R (R Z7648 u92 92) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5326 u127 127),Z1235,Z1235⟩,⟨Z2052,Z5984,Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z6897 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z487,(R Z4552 u127 127),Z487,Z487⟩,⟨Z1485,Z5497,Z1485,Z1485⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,⟨Z3317,(R Z7043 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z631,Z4802,Z631,Z631⟩,⟨Z1754,(R Z5692 u127 127),Z1754,Z1754⟩,⟨Z2472,(R (R Z6552 u92 92) u104 104),Z2472,Z2472⟩,⟨Z3506,(R Z7251 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7476,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5027,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨Z2764,(R Z6783 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R Z4228 u86 86),(R (R Z7737 u92 92) u108 108),(R u7 Z317 7)⟩,⟨Z1302,Z5383,Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6030,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z529,Z4643,Z529,Z529⟩,⟨Z1568,Z5537,Z1568,Z1568⟩,⟨(R (R Z2318 u46 46) u61 61),Z6304,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4839,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1779,(R Z5714 u120 120),Z1779,Z1779⟩,⟨(R u121 Z2542 121),(R Z6596 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7279 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R Z7552 u104 104),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R Z5056 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1960,(R Z5846 u127 127),Z1960,Z1960⟩,⟨Z2836,(R (R Z6846 u92 92) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R Z7758 u92 92),(R u65 Z421 65)⟩,⟨Z1362,Z5413,Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z6092,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3088 64),(R Z6961 u92 92),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z555,(R Z4712 u120 120),Z555,Z555⟩,⟨(R u65 Z1689 65),Z5568,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),Z6400,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7134 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z703,Z4866,Z703,Z703⟩,⟨Z1814,Z5754,Z1814,Z1814⟩,⟨(R Z2607 u116 116),(R Z6648 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,(R Z7322 u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,Z7599,(R Z162 u20 20)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5296 u86 86),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,(R Z6878 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z462,Z4407,(R Z7799 u108 108),Z462⟩,⟨Z1397,(R Z5461 u120 120),Z1397,Z1397⟩,⟨(R Z2237 u108 108),Z6172,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3206 126),Z7003,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4741,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨Z2425,Z6468,Z2425,Z2425⟩,⟨Z3458,(R Z7178 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z780,Z4890,Z780,Z780⟩,⟨Z1830,(R Z5780 u120 120),Z1830,Z1830⟩,⟨Z2656,(R Z6692 u108 108),Z2656,Z2656⟩,⟨Z3653,(R Z7359 u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7428,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨(R Z2689 u20 20),Z6751,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z268,Z4080,Z7659,Z268⟩,⟨(R u57 Z1254 57),(R Z5339 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6901,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z491,Z4583,Z491,Z491⟩,⟨Z1497,(R Z5502 u127 127),Z1497,Z1497⟩,⟨Z2258,Z6260,Z2258,Z2258⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩,⟨⟨(R Z646 u79 79),Z4806,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1758,Z5696,Z1758,Z1758⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6560 u92 92),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3522,(R (R Z7255 u92 92) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R (R Z7484 u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z5041 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1923,(R Z5829 u120 120),Z1923,Z1923⟩,⟨Z2770,(R Z6808 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z335 7),(R Z4248 u86 86),(R Z7742 u92 92),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5396 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z6928 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z543,Z4660,Z543,Z543⟩,⟨Z1579,Z5542,Z1579,Z1579⟩,⟨Z2332,Z6324,Z2332,Z2332⟩,⟨Z3380,(R Z7091 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z682,Z4843,Z682,Z682⟩,⟨Z1791,(R Z5731 u127 127),Z1791,Z1791⟩,⟨(R u121 Z2550 121),(R Z6610 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3581,(R (R Z7288 u108 108) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R Z7568 u92 92),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5219 u86 86) u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1972 u104 104),(R Z5852 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,Z6856,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z428 65),Z4340,(R (R (R Z7764 u92 92) u108 108) u116 116),(R u65 Z428 65)⟩,⟨Z1367,(R Z5417 u127 127),Z1367,Z1367⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨(R Z3095 u58 58),Z6974,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z559,(R Z4720 u127 127),Z559,Z559⟩,⟨(R u65 Z1698 65),(R Z5578 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z6416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7141 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z4871,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R Z2612 u116 116),Z6662,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3627,(R Z7333 u92 92),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3881,Z7606,(R Z166 u20 20)⟩,⟨Z1082,(R Z5305 u86 86),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5869 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,Z4416,(R (R Z7810 u104 104) u116 116),Z472⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5470 u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7014 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4750 u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1738,(R Z5671 u127 127),Z1738,Z1738⟩,⟨Z2429,(R Z6480 u108 108),Z2429,Z2429⟩,⟨Z3472,(R Z7192 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z784 u32 32),(R Z4895 u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1834,(R (R Z5787 u120 120) u127 127),Z1834,Z1834⟩,⟨(R Z2660 u116 116),(R Z6704 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,(R Z7366 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R (R Z7451 u92 92) u116 116),(R u65 Z25 65)⟩,⟨Z864,(R Z5001 u127 127),Z864,Z864⟩,⟨Z1897,(R Z5810 u127 127),Z1897,Z1897⟩,⟨Z2735,(R Z6760 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u72 72),Z4108,(R Z7673 u104 104),(R Z295 u72 72)⟩,⟨(R u121 Z1271 121),Z5361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),(R Z6010 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),(R Z6907 u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z509,Z4608,Z509,Z509⟩,⟨(R u126 Z1533 126),(R Z5506 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨Z3339,Z7061,Z3339,Z3339⟩⟩,⟨⟨(R Z651 u79 79),Z4811,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z6568 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7262,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,Z7506,(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5047,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z5835 u120 120),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6823,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4284,(R Z7748 u92 92),(R u7 Z341 7)⟩,⟨(R Z1337 u92 92),Z5404,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6064 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6936 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,Z4668,Z547,Z547⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5555,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,⟨Z3386,(R Z7108 u92 92),Z3386,Z3386⟩⟩,⟨⟨Z692,(R Z4848 u127 127),Z692,Z692⟩,⟨Z1796,Z5741,Z1796,Z1796⟩,⟨Z2563,Z6628,Z2563,Z2563⟩,⟨Z3589,Z7299,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7589 u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R Z5256 u86 86),Z1027,Z1027⟩,⟨(R Z1976 u104 104),(R Z5856 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2851,(R Z6861 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z440,Z4356,Z7770,Z440⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨Z2213,(R Z6130 u92 92),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6992 u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z563,(R (R Z4727 u120 120) u127 127),Z563,Z563⟩,⟨(R u65 Z1704 65),(R Z5584 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2404,(R Z6432 u104 104),Z2404,Z2404⟩,⟨Z3445,(R Z7156 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4875 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5767 u127 127),Z1822,Z1822⟩,⟨Z2620,Z6672,Z2620,Z2620⟩,⟨Z3637,Z7340,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3990,(R Z7619 u108 108),(R Z189 u72 72)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5310 u86 86) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6888,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z479,Z4488,(R (R Z7825 u104 104) u116 116),Z479⟩,⟨Z1447,(R Z5480 u127 127),Z1447,Z1447⟩,⟨Z2246,Z6208,Z2246,Z2246⟩,⟨(R u64 Z3221 64),(R Z7023 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z611,(R Z4782 u86 86),Z611,Z611⟩,⟨Z1743,(R Z5677 u120 120),Z1743,Z1743⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6534 u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3491,(R Z7200 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z803 96),(R Z4901 u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1838,Z5791,Z1838,Z1838⟩,⟨(R Z2664 u116 116),Z6714,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3690,Z7380,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36993 ok36993)
