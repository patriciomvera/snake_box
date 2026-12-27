import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32438 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 8781478932684030279718) (lf 90117)) (node (lf 55528357437477) (lf 6715389547731715719196) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 8486511182484352008250) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1130534361910591562) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 837764100167843978) (lf 1116991671687872552) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7969822176946659196936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295670933) (lf 94567328645164) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1053967665586847844) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 131950724382784) (lf 86322065875085) (lf 86322065875085)) (node (lf 136351858475188) (lf 8043618185729653817398) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675210) (lf 1130504672277626912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 7969786158045244817434) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3162439) (lf 8191264189316566958122) (lf 1597579)) (node (lf 1026919682161262724) (lf 7527109337371195686940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1026932871938015296) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 6493920521460625080328) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647215) (lf 3539315) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 116553870213160) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1117004866230616140) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319049) (lf 918833285130780683) (lf 1319049) (lf 1319049)) (node (lf 1387139475112869908) (lf 9150620983040286703660) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 6272586620770541846548) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846491) (lf 1117010364661170262) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 1116992771199598646) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 1130496976098770982) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 7969786161343779700768) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 8560199081786545356862) (lf 11074084997)) (node (lf 31338833174565) (lf 7896161312436369653788) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908935) (lf 1053959967663112256) (lf 1908935) (lf 1908935)) (node (lf 9076843046387410583718) (lf 6272631650169745866760) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940489) (lf 85766202163211) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 1026938369496236072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843407) (lf 9150593984532266614870) (lf 1843407) (lf 1843407)) (node (lf 132507192090855) (lf 6493947545257412608012) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50029859676187) (lf 1080963973643681803) (lf 50029859676187) (lf 50029859676187)) (node (lf 65425170161703) (lf 963869282075672628) (lf 65425170161703) (lf 65425170161703)) (node (lf 1549291054346977364) (lf 1130500272888872972) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1121531563521933496) (lf 8191093040436098662420) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 1035953267949748324) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 8855464076158700388406) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708908190) (lf 1130514568553513002) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188972292932182022) (lf 3277151) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57728186064937) (lf 8634112140179386712092) (lf 57728186064937) (lf 57728186064937)) (node (lf 58829979607107) (lf 123153758814272) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 8560036922513145774088) (lf 15638257893) (lf 15638257893))) (node (node (lf 1466515) (lf 4295294987) (lf 1466515) (lf 1466515)) (node (lf 35737416605737) (lf 1117021358502264872) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1080983765792981082) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 7969714092754625363980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6862900449933387776138) (lf 102263910547514) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 8634058110177997701172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1130493676758532122) (lf 16711885013) (lf 16711885013)) (node (lf 8523735135) (lf 6051252716781923729434) (lf 8523735135) (lf 8523735135))) (node (node (lf 1335331) (lf 128651317035019) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 1080966172667019322) (lf 4362477601) (lf 4362477601)) (node (lf 7181475939) (lf 1130534360702631992) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8560289139485441769508) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 8191327237512327004198) (lf 286731)) (node (lf 88253503491431971867082756) (lf 8855211860285916020764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 1026922978078392378) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497435301) (lf 5460866824533992112136) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1053944578863022218) (lf 1008906378532012072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980293) (lf 9150593979034708475980) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234498218) (lf 7969849198544423469064) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1499283) (lf 1035922481624170540) (lf 1499283) (lf 1499283)) (node (lf 12282405043) (lf 1053936877918748716) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1053968765098475622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 7453313345080875483148) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682645) (lf 9329164352) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414164371814629402) (lf 8633913996089433210934) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956382669815962) (lf 1130525562998865952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529)))) (node (node (node (lf 873787397950750852) (lf 3293511) (lf 7453313364872084783152) (lf 873787397950750852)) (node (lf 56628540153895) (lf 837755301054070812) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504854511622) (lf 112158642372672) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777063) (lf 6051225685288554807304) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 125351036977192) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 8486511196778003169364) (lf 1695947) (lf 1695947)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1777801) (lf 1053941275965161483) (lf 1777801) (lf 1777801)) (node (lf 101716973625493) (lf 1080958477025542188) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384967) (lf 1130512367248523272) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 7453178241490100633620) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 1053962166686400519) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 8265096208204882935862) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451359) (lf 1130507971215212582) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 7969849211738563002400) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 8191327257303536304202) (lf 13221601413)) (node (lf 26940786663433) (lf 8265105201110486532124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613961) (lf 1008926169741606976) (lf 1613961) (lf 1613961)) (node (lf 62129454243941) (lf 7305649318299359805448) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 1117012562409111592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974477) (lf 1053959969005453398) (lf 1974477) (lf 1974477)) (node (lf 131957436268774) (lf 7305604284502109274124) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 85231410240267290920763402) (lf 102258876825607) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578662) (lf 1035926877187342388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 1130525561656688652) (lf 14564384981) (lf 14564384981)) (node (lf 2056427) (lf 7453232284685629177876) (lf 2056427) (lf 2056427))) (node (node (lf 10625612834976808796176) (lf 1080989264223535204) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105015844192414) (lf 1053942376819408950) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018337) (lf 1130534359763107882) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7305739405685070168100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3375461) (lf 352267) (lf 352267)) (node (lf 89464347826477860678582308) (lf 1080949680932519964) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120410416455883) (lf 1117018059967332416) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 7305676339897124077576) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46731190509573) (lf 125351036780555) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416572945) (lf 136347898544168) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107586579) (lf 9150612004428334268512) (lf 6107586579) (lf 6107586579)) (node (lf 16175177905) (lf 7453223273088327909388) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618172539877081226) (lf 116553870213131) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524279136309) (lf 8855446060660679245876) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040025) (lf 1130504671874973722) (lf 2040025) (lf 2040025)) (node (lf 1040505) (lf 7010483408616565243930) (lf 1040505) (lf 1040505))) (node (node (lf 11208532131) (lf 131949851967499) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8486421110491804434490) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130522266477199422) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 6789194543922755797030) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 8781695105466144456742) (lf 548899)) (node (lf 125906229436579) (lf 8633886960198017777692) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 8855491099955487916090) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 6493884492663606050824) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 253969) (lf 3260783) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 102258876825640) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1026932873683042380) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177963) (lf 8191246156226359771144) (lf 16175177963) (lf 16175177963))) (node (node (lf 1761463) (lf 1116987274916986924) (lf 1761463) (lf 1761463)) (node (lf 12550856883) (lf 8265060173910305767468) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 1080992561886003306) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040053) (lf 7453376395475658784780) (lf 2040053) (lf 2040053))) (node (node (lf 121506572181645) (lf 1080976068271767563) (lf 121506572181645) (lf 121506572181645)) (node (lf 105016045559963) (lf 954863182198341686) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 1130496975964553252) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8560145030894435418160) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 981870486714056732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 1053958868151468096) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 7453178234893030866952) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 113260302041226) (lf 100064886702087) (lf 113260302041226) (lf 113260302041226)) (node (lf 103915728511141) (lf 8456241192) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 1035944470984310868) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574799) (lf 7969660049559096819724) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14563942549) (lf 98965375664180) (lf 14563942549) (lf 14563942549)) (node (lf 9002839869819446395028) (lf 8043600170231632674868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716439) (lf 1130534357481406472) (lf 16577716439) (lf 16577716439)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819112095) (lf 1117012563684425818) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 963870384271835190) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195735) (lf 1130522264866586662) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375389) (lf 6789149506826970382372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73735) (lf 3211609) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8486484144393913319452) (lf 57727112241161) (lf 57727112241161)) (node (lf 1908873) (lf 1080983764853276736) (lf 1908873) (lf 1908873)) (node (lf 66528037642341) (lf 8781388844198808289288) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 85770362912779) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 123153758814248) (lf 7449485359) (lf 7449485359)) (node (lf 16174915729) (lf 9150593986731289870426) (lf 16174915729) (lf 16174915729)) (node (lf 131407344877774) (lf 8781343810401557757964) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 87421711769747) (lf 1026922976333217803) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639143) (lf 98964502741044) (lf 12416639143) (lf 12416639143)) (node (lf 15101272279) (lf 1130491477332590612) (lf 15101272279) (lf 15101272279)) (node (lf 2056413) (lf 8560081965106489327636) (lf 2056413) (lf 2056413))) (node (node (lf 10805829789) (lf 1053968765970890854) (lf 10805829789) (lf 10805829789)) (node (lf 105015844192414) (lf 918836583665762362) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321437) (lf 1130514568956166192) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 7969849213937586257956) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1400971) (lf 3506533) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1026915279751708712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 126452293746752) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 7010555456314998652936) (lf 1925227) (lf 1925227))) (node (node (lf 10537312403) (lf 131948911853579) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 819749694476828716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698602707) (lf 9150639026026098540640) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 6494001588452941152268) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 123151745286155) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542185) (lf 1035926878798266420) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224275482) (lf 1130514567479771162) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 991345) (lf 8191075029336124031002) (lf 991345) (lf 991345))) (node (node (lf 11476983971) (lf 810733698323644444) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 954865384040333370) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1130514570298343492) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 8781442903887011250214) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 7010591503803715354666) (lf 1335429)) (node (lf 125906229436549) (lf 8264961085922410414108) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295801989) (lf 1116994970625966138) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 8559919828922833928200) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 3482023) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 1035930175722176552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 9150639015030982262860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 8781695088973470040072) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319061) (lf 837768490630152203) (lf 1319061) (lf 1319061)) (node (lf 12550824083) (lf 8412724198492798189612) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1130488177992351752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8781559983183671934988) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939724) (lf 1053958868151468043) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 1026920777310011446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 1130514568150859812) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 7453232291282698944544) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 8560145035292481929272) (lf 4630618117)) (node (lf 126456052375714) (lf 1080949679992602652) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564253893) (lf 981902372551442496) (lf 14564253893) (lf 14564253893)) (node (lf 131407143297191) (lf 6493974564656153624584) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 810733698323546123) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 1008922871206674472) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 8634058128869695373398) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 5903651734897633214476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416458889) (lf 954863182198259723) (lf 12416458889) (lf 12416458889)) (node (lf 34638441930803) (lf 9150404814656219037748) (lf 34638441930803) (lf 34638441930803)) (node (lf 53332287348821) (lf 1130491476795719692) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 7969714097152671875092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966579355) (lf 1035951066443415563) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 981884782781349942) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245099679) (lf 1130500274902138922) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522845) (lf 8781397866791225835556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3473755) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 8855446047466539712540) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829174317131) (lf 1035951066443415616) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044840) (lf 7010510420318724866056) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403094675) (lf 98959536488459) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 1053968763756265512) (lf 4228243495) (lf 4228243495)) (node (lf 16175079569) (lf 8855473103149164445786) (lf 16175079569) (lf 16175079569)) (node (lf 7584161841) (lf 6789122472035066576908) (lf 7584161841) (lf 7584161841))) (node (node (lf 120407060603027) (lf 1080966172666970123) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292327) (lf 8265105214304626065460) (lf 12819292327) (lf 12819292327)) (node (lf 136904298930389) (lf 1130512368053829652) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941725) (lf 7453340371076686266388) (lf 1941725) (lf 1941725))) (node (node (lf 15100813469) (lf 126453166358630) (lf 15100813469) (lf 15100813469)) (node (lf 4362592305) (lf 1008908577555349562) (lf 4362592305) (lf 4362592305)) (node (lf 15101304993) (lf 1130507972423172152) (lf 15101304993) (lf 15101304993)) (node (lf 3244331) (lf 8560181053094384680996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 94566456066088) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 1117024657037197376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 8781442887394336833544) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147990677) (lf 9329164328) (lf 12147990677) (lf 12147990677)) (node (lf 16107577516) (lf 8043618180232095678508) (lf 16107577516) (lf 16107577516)) (node (lf 14698569875) (lf 1117015861346893920) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 8191102043237306908684) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 126453166161984) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 1116991672091082804) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 1130493677161185312) (lf 121510733373595) (lf 121510733373595)) (node (lf 925761) (lf 7453232287984164061210) (lf 925761) (lf 925761))) (node (node (lf 15235113123) (lf 1026906483658653724) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 8486484160886587736122) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130531063107223622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7453313359374526644262) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 7453340380972290916390) (lf 155653)) (node (lf 29139809902597) (lf 774704902110019612) (lf 29139809902597) (lf 29139809902597)) (node (lf 46734412128261) (lf 9150593969139103825978) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727093284) (lf 1130531064717836382) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112711552966797) (lf 3359083) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053936882281627786) (lf 98964502642728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 182524098199620) (lf 963882478899740748) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407411765419) (lf 8560117987306438590472) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516339626117) (lf 918828887084204043) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 963864884029161516) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1080989263351119972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7453277316283856453644) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186381) (lf 136347495432203) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1130507970812559392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7010591495007622332442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8560199070791429079082) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8043618171436002656284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 1053954470104891456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407277777123) (lf 7969660047360073564168) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 117653516058664) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 963886876946251860) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301))) (node (node (lf 1515681) (lf 1026919677798285323) (lf 1515681) (lf 1515681)) (node (lf 1387137825643986964) (lf 1035922480751755308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1130500272620437512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6789095454835348815892) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 117656200593419) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 100064014368822) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1130500274633703462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 8560081971703559094304) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 8560289153779092930622) (lf 13221568645)) (node (lf 22542605918217) (lf 8265096193911231774748) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630345) (lf 1080981565829988416) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 85771235622940) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 1117010363385823272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1974479) (lf 1008923972731666518) (lf 1974479) (lf 1974479)) (node (lf 132507192090831) (lf 6789095450437302304780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50029725442067) (lf 1116992772475125814) (lf 50029725442067) (lf 50029725442067)) (node (lf 93696104730989123407855654) (lf 981883680853590068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987498068) (lf 1130507969470382092) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1121531563521802424) (lf 8560027921910960783380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 35736342749213) (lf 1053967664244621323) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608588390430) (lf 1026920779055136822) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926440472734) (lf 1130522265135022122) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195173) (lf 7453277329477995986980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 1035913684658733084) (lf 57727649128457) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 1035953265466703936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 8781397851398063046664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1728659) (lf 9328656424) (lf 1728659) (lf 1728659)) (node (lf 62125695672361) (lf 128651317035048) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933395) (lf 1117012562812010586) (lf 5704933395) (lf 5704933395)) (node (lf 16175194289) (lf 6272631652368769122316) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043492070650799079562) (lf 112155286831115) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515577) (lf 9150566944242804670516) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 1130494776270176282) (lf 16711950553) (lf 16711950553)) (node (lf 8523735103) (lf 6125039693076896153626) (lf 8523735103) (lf 8523735103))) (node (node (lf 2617548835) (lf 128652189614186) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 8781695104366632828964) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 8560262118987189125158) (lf 548875)) (node (lf 88255274378863047984037892) (lf 774704906270769180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565911115702276) (lf 8634112156672061128762) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041039229124) (lf 5682227753418909384712) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046286980976582794) (lf 3539307) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 1080963973643681832) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 1008918475173527628) (lf 14832738507) (lf 14832738507)) (node (lf 9224444023324234301610) (lf 8560145008904202862600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1761427) (lf 1053936877918584843) (lf 1761427) (lf 1761427)) (node (lf 12550840499) (lf 1080958476085624876) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 7969822179145682452492) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 1026932871938015243) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814563866) (lf 8855274924974350483510) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305051) (lf 1130531060557086752) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8560145018799807512602) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8560118009296671146032) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 918820090991345692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 981901273039798336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 6125012661583527231496) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302667) (lf 3416479) (lf 1302667) (lf 1302667)) (node (lf 130303739125925) (lf 128649974513704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695943) (lf 9150593983432754987092) (lf 1695943) (lf 1695943)) (node (lf 69826572574827) (lf 7231790286609372577804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1777849) (lf 1080962874132037643) (lf 1777849) (lf 1777849)) (node (lf 103915996881045) (lf 1116987274044571692) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038163) (lf 1130514566271811592) (lf 14967038163) (lf 14967038163)) (node (lf 16712130775) (lf 7969687075554907602964) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858207) (lf 1053962166686400523) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 9150539923744552026166) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 1130511269750145062) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 7969876233336327274528) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 8781695136252470034526) (lf 11074183301)) (node (lf 57727649128487) (lf 9150548916650155622428) (lf 57727649128487) (lf 57727649128487)) (node (lf 15637979273) (lf 1026940568519524416) (lf 15637979273) (lf 15637979273)) (node (lf 66527500755045) (lf 7453223270889304653832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187977) (lf 1053928081825431563) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 119855223881768) (lf 3288719403) (lf 3288719403)) (node (lf 1679505) (lf 1080981566769725526) (lf 1679505) (lf 1679505)) (node (lf 1080995317913796814) (lf 7453178237092054122508) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85232590831888008332066826) (lf 102258876825611) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639155) (lf 1053941275965259828) (lf 12416639155) (lf 12416639155)) (node (lf 136903762043093) (lf 1130531059214909452) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056411) (lf 8560036929110215540756) (lf 2056411) (lf 2056411))) (node (node (lf 10625756950164884652048) (lf 1117018061242564708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819316918) (lf 9150666024534118629430) (lf 12819316918) (lf 12819316918)) (node (lf 6510338081) (lf 1130504673351368752) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 7969822192339821985828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3391845) (lf 614411) (lf 614411)) (node (lf 89464347826474012186542088) (lf 1116978477951549468) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 120410282221763) (lf 125352782102592) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145189) (lf 7453250292487068925960) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 125353654517800) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 810742495222071340) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 1026943868799320160) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 7969732107153134878732) (lf 16175145137) (lf 16175145137))) (node (node (lf 1286173) (lf 116557561364544) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 9150593965840568942644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 1040497) (lf 7305631313796454940698) (lf 1040497) (lf 1040497))) (node (node (lf 11476967587) (lf 136347898544139) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8633995063081749282874) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130525565012131902) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 7010555472807673069606) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 6789194546121779052586) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 810733703289798684) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867589) (lf 9150639005135377612858) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041038983332) (lf 7305541231908302716936) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 963872580610506792) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 8855473095452583051340) (lf 13758931085) (lf 13758931085)) (node (lf 15906726117) (lf 8781541966586139164680) (lf 15906726117) (lf 15906726117))) (node (node (lf 12282224787) (lf 94566456066059) (lf 12282224787) (lf 12282224787)) (node (lf 12282388643) (lf 918828890439909420) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1117021358905032810) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007269) (lf 7969903243938975268876) (lf 2007269) (lf 2007269))) (node (node (lf 6936696433977169445004) (lf 1117004867103031372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276715) (lf 963870381587300406) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 7305766438277950718008) (lf 4630585349)) (node (lf 127005875298467) (lf 1008892084880932892) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 1080980466318344256) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526567) (lf 7969687068957837836296) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 9328656391) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 1008918473160097832) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1080980467258097748) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 8191020978444014092300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416360585) (lf 837769595577647158) (lf 12416360585) (lf 12416360585)) (node (lf 9002857884217955877012) (lf 8264961099116549947444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 1103463281961631756) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 6789122476433113088020) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595743) (lf 119855223881739) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 8265123229802647207990) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195679) (lf 1130525563401519142) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 981870489130188828) (lf 31339370061861) (lf 31339370061861)) (node (lf 1044953874094915720) (lf 1117012562409111616) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129454227497) (lf 6272640657369000624136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 85771236130844) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1080989262411497512) (lf 3154468903) (lf 3154468903)) (node (lf 1974497) (lf 1008926171754922074) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 6051252709085342334988) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 1026922978950807610) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577405111) (lf 9150539922645040398388) (lf 16577405111) (lf 16577405111)) (node (lf 16711885015) (lf 1130504671472320532) (lf 16711885015) (lf 16711885015)) (node (lf 2056381) (lf 7010591491709087449108) (lf 2056381) (lf 2056381))) (node (node (lf 123705863954589) (lf 1080990361923141643) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356228145) (lf 954865381221597242) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025212065) (lf 1130525564072607792) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 8560145024297365651492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 1080992560946430016) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 7453277314084833198088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925139) (lf 131950724382760) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491159056) (lf 8264961094718503436332) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 1053965466563592288) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 6789149493632830849036) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 123154631229504) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023605) (lf 9150639001836842729524) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224209946) (lf 1130525562596212762) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 991329) (lf 7453223280784909303834) (lf 991329) (lf 991329))) (node (node (lf 12013854883) (lf 819740897712603164) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1130534361507938372) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 7010591501604692099110) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 7305739408983605051434) (lf 1597573)) (node (lf 810742502000967812) (lf 9150404801462079504412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369543813) (lf 954875276826345536) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 5682263782215928414216) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647179) (lf 3359091) (lf 647179) (lf 647179)) (node (lf 1351106279510458380) (lf 1080966172666970152) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 1053954471447314508) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220745) (lf 837768496066019380) (lf 1220745) (lf 1220745)) (node (lf 6863008549520194945170) (lf 1008900882987483180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 1130491476527284232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 5903651739295679725588) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414155484147122316) (lf 1080980466318344203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 1035927976698970166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 1130525563267301412) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 8560036935707285307424) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8781505964177399201848) (lf 4630683653)) (node (lf 15436529831) (lf 1116978477548437532) (lf 15436529831) (lf 15436529831)) (node (lf 15637995717) (lf 1008923970718318656) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266394310) (lf 7969714090555602108424) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731785) (lf 810733704162213916) (lf 2214731785) (lf 2214731785)) (node (lf 103915460010125) (lf 1117009263874179112) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 9150566962934502342742) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 6051225687487578062860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563942537) (lf 954863185889493046) (lf 14563942537) (lf 14563942537)) (node (lf 34638441930791) (lf 819754096684089396) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7010501419716539875348) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564831) (lf 1080987063388209163) (lf 1564831) (lf 1564831)) (node (lf 69823216705591) (lf 8412724203990356328502) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 1130504672948715562) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178785) (lf 7010528450110397169700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57728185999397) (lf 9150593952646429409308) (lf 57728185999397) (lf 57728185999397)) (node (lf 50032947060803) (lf 1053965465221333056) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196226605860028456) (lf 7305658325498614562824) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 12013707411) (lf 98965375057960) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 1080990361923141672) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069697327248) (lf 1035947769519194202) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194349) (lf 7010483400919983849484) (lf 16175194349) (lf 16175194349))) (node (node (lf 120409073885339) (lf 1080966174479351866) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 8634040095779488186420) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1130525562193559572) (lf 15101272277) (lf 15101272277)) (node (lf 1941693) (lf 7969849205141493235732) (lf 1941693) (lf 1941693))) (node (node (lf 123705863938193) (lf 1080992560946429963) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592289) (lf 1026922976333267002) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764448) (lf 1130514569493037112) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 8191264186018032074788) (lf 3260715) (lf 3260715)))) (node (node (node (lf 80999653353768227677749252) (lf 3539303) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 819754091852234792) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 131949851967552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355938164155175485482) (lf 7010591485112017682440) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295474325) (lf 810742494416699403) (lf 14295474325) (lf 14295474325)) (node (lf 131953275011216) (lf 8633913990591875072044) (lf 131953275011216) (lf 131953275011216)) (node (lf 8043744303020015894674) (lf 8634112179761805312100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 8560036924712169029644) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397525) (lf 128649974513675) (lf 88521223397525) (lf 88521223397525)) (node (lf 136901614297269) (lf 837769590544482358) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 1130494776672829472) (lf 122610245066907) (lf 122610245066907)) (node (lf 794689) (lf 7969741122048971030554) (lf 794689) (lf 794689))) (node (node (lf 1351717) (lf 1116978477548240924) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 1130534361642156102) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 7969822193439333613606) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8560145025396877279270) (lf 286725)) (node (lf 55528894308389) (lf 8412490002516081475612) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868503918561476612) (lf 1008908579568877626) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 125909316706469) (lf 1130534363252768862) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3441003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053944578930204810) (lf 837769590141796392) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 182524098199564) (lf 8412724216084984234060) (lf 182524098199564) (lf 182524098199564)) (node (lf 129207851638955) (lf 8781478916191355863048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957683957892) (lf 1026915279751708683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1008900880973955116) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 1117018060370149476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056403) (lf 8560081960708442816524) (lf 2056403) (lf 2056403))) (node (node (lf 88521223348365) (lf 136348770959424) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 8412553067204515938358) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 1130512368859136032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 7969822186842263846938) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3227975) (lf 7010591507102250238000) (lf 1597587)) (node (lf 1026919682631049348) (lf 8264979100320919928860) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736546106338197510) (lf 1080976068271767616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 8559955857719852957704) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187979) (lf 3449251) (lf 1187979) (lf 1187979)) (node (lf 130304007577771) (lf 119852807749672) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 8265123246295321624660) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 6493920523659648335884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1777825) (lf 1026919680415924276) (lf 1777825) (lf 1777825)) (node (lf 1387139475112755220) (lf 1053936879261270060) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110881991) (lf 1130504670667014152) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 7010456383720266088468) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 1008926172627337306) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 8265060179407863906358) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701911) (lf 1103483074916057126) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 7010591498306157215776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 8560289158177139441734) (lf 10000375941)) (node (lf 57727112241189) (lf 9150539909450900865052) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777861) (lf 1117010363385823296) (lf 1777861) (lf 1777861)) (node (lf 9076870067985174806694) (lf 6789140484234552836104) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 1008926169741606952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079631) (lf 1026938371241181270) (lf 16175079631) (lf 16175079631)) (node (lf 132507192058063) (lf 7010456379322219577356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50031738724379) (lf 100064014286859) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544570728498) (lf 1008905279020466228) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1549304248486510676) (lf 1130512367516958732) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9187586568371679461560) (lf 6494001592850987663380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 53328528777233) (lf 1053967666459263076) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 1035927978309894198) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 1130525563669954602) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 57728185999369) (lf 9150638988642703196188) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385855918090) (lf 1053967664244621376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175145191) (lf 6494019600652427411464) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161240211) (lf 112155286634507) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 1117024657037197352) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 16175177961) (lf 7010501415318493364236) (lf 16175177961) (lf 16175177961))) (node (node (lf 8043618172539944263818) (lf 112159514787904) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35737953558581) (lf 981883683269722164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 1130496975293464602) (lf 1843417) (lf 1843417)) (node (lf 8523604031) (lf 6272613645666841002010) (lf 8523604031) (lf 8523604031))) (node (node (lf 2885984291) (lf 1117024657037197323) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 102263037624378) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130512370872401982) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 6494019617145101828134) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 8560289140584953397286) (lf 286739)) (node (lf 99517413499043) (lf 810733699129049116) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295802051) (lf 8855473085556978401338) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041039229092) (lf 5903588682303826657288) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 1116992771199516712) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 8634103159368411021388) (lf 15906480331) (lf 15906480331)) (node (lf 9224435015574619766954) (lf 7305793433487435923464) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1499295) (lf 1080958476085461003) (lf 1499295) (lf 1499295)) (node (lf 12148170915) (lf 1116987273641459756) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1080990362862747750) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 1035940073810214988) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 9150422830154240180278) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 1130534359092019232) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3162443) (lf 8781478938181588418608) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 954848888547180572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165251) (lf 1008922871206674496) (lf 13893165251) (lf 13893165251)) (node (lf 135805324288167) (lf 7010456377123196321800) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695883) (lf 3383707) (lf 1695883) (lf 1695883)) (node (lf 103915460059277) (lf 131948912050216) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 1008922873220038740) (lf 1827023) (lf 1827023)) (node (lf 62129856929871) (lf 7305577262904345001996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805747849) (lf 1116991672963498036) (lf 10805747849) (lf 10805747849)) (node (lf 9002857885867424759972) (lf 819754092523339828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 1130525561388253192) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 6051252713483388846100) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829787) (lf 1053962168901124186) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1130512369261789222) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 7969903254934091546656) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 963856090620674076) (lf 31338833174537) (lf 31338833174537)) (node (lf 1908953) (lf 1035947767908483136) (lf 1908953) (lf 1908953)) (node (lf 57731273498665) (lf 8191093033839028895752) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 1080949679992307723) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 16175079629) (lf 1117010363788755030) (lf 16175079629) (lf 16175079629)) (node (lf 131957436268750) (lf 7969687071156861091852) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 85232590957989897477251082) (lf 102263910039610) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091751) (lf 1080962874132135988) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 1130534357749841932) (lf 14564384981) (lf 14564384981)) (node (lf 2056379) (lf 7969759133148945661972) (lf 2056379) (lf 2056379))) (node (node (lf 87046201075363972919820304) (lf 125352782102539) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819316894) (lf 1080963974583681078) (lf 12819316894) (lf 12819316894)) (node (lf 6510288929) (lf 1130507971886301232) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3424613) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 94562295316520) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1053968763756265536) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016101) (lf 7969759126551875895304) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182836931262867980292) (lf 126453166161960) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91880723694654925561987088) (lf 810742499382820908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 8191093036038052151308) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236565) (lf 117653516058631) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524816023607) (lf 1008905281033994292) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 1130511268944838682) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040481) (lf 7453205266386399789082) (lf 1040481) (lf 1040481))) (node (node (lf 12013838499) (lf 136348771008632) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9150503897146556252218) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1130531062570352702) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 7453277330577507614758) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7010555475006696325162) (lf 1138821)) (node (lf 125906229502117) (lf 6863008536317934354460) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 1053944575842664506) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 981886979388424232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738445) (lf 9150621000632472748108) (lf 14832738445) (lf 14832738445)) (node (lf 15906726093) (lf 8560262102494514708488) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429905043) (lf 94567329153068) (lf 14429905043) (lf 14429905043)) (node (lf 12282388627) (lf 954857687458938924) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1117024657439916144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 8191264172823892541452) (lf 2007253) (lf 2007253))) (node (node (lf 8117288054694580748428) (lf 112158642372619) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 981884780365217846) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6789149504627947126816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 7453340390867895566392) (lf 1409392645)) (node (lf 12215181474) (lf 1026906483658850332) (lf 12215181474) (lf 12215181474)) (node (lf 1035945575865442498) (lf 1117009263874179136) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 135805726941383) (lf 6051252706886319079432) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 85771235426332) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 1117004865827602472) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1117009264277127252) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 8559955859918876213260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14563844233) (lf 100059853537291) (lf 14563844233) (lf 14563844233)) (node (lf 9002857885867424645268) (lf 8486322028001467220020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 7010483405318030360596) (lf 2039929) (lf 2039929))) (node (node (lf 1302683) (lf 119856096591962) (lf 1302683) (lf 1302683)) (node (lf 69823350956091) (lf 8634058111277509328950) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 1130531060959739942) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473693) (lf 8191102056431446442020) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 8412724189696705167388) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 119855223881792) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 6494001586253917896712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 94560953106443) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 1843345) (lf 9150612001129799385178) (lf 1843345) (lf 1843345)) (node (lf 62129856913457) (lf 6125039685380314759180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407194837147) (lf 1035930178205564986) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292339) (lf 954862085505450036) (lf 12819292339) (lf 12819292339)) (node (lf 16711885015) (lf 1130507970007253012) (lf 16711885015) (lf 16711885015)) (node (lf 2007277) (lf 7969822183543728963604) (lf 2007277) (lf 2007277))) (node (node (lf 15100813471) (lf 1117019160754192486) (lf 15100813471) (lf 15100813471)) (node (lf 35738356228129) (lf 963872580610555962) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321433) (lf 1130531061630828592) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1053936877918584872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 1117021358502264896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7969786148149640167432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14295408787) (lf 136348770959400) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 819749698637578284) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 9150666047623862812768) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 7010510422517748121612) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279039888305635348) (lf 125351036977163) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524279119913) (lf 1053941277307781172) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558295504352788506) (lf 1130531060154433562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991297) (lf 7969732114849716273178) (lf 991297) (lf 991297))) (node (node (lf 15235080355) (lf 85766202261532) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 963872583295090746) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 1130514570432561222) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 7231952430489609371686) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 7453313361573549899818) (lf 1204363)) (node (lf 1026919682631049378) (lf 819740902544556060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311429) (lf 963882476215304256) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 5903624711100845686792) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 1116994970222805032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901))) (node (node (lf 1515669) (lf 98960341893131) (lf 1515669) (lf 1515669)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 6051225691885624573972) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414157133615890572) (lf 1117009265149542484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224218816401005428890) (lf 1053942375476887606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832738461) (lf 1130531060825522212) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 7453250305681208459296) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 7453376419664914595896) (lf 9463472261)) (node (lf 126456052375714) (lf 85770363207708) (lf 126456052375714) (lf 126456052375714)) (node (lf 13356277897) (lf 1026938369496236096) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394278) (lf 8560009900915381501960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473609) (lf 819740903416971292) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 116556688949288) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695949) (lf 981902374967394390) (lf 1695949) (lf 1695949)) (node (lf 110621361578709332299202606) (lf 6125012663782550487052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 972878685320413320) (lf 1008906378532012043) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 65425170178103) (lf 837768491032854580) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769431) (lf 1130494775330652172) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 7305649324896429572116) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1826975) (lf 1117015862219309152) (lf 1826975) (lf 1826975)) (node (lf 69823216672799) (lf 9150593966940080570422) (lf 69823216672799) (lf 69823216672799)) (node (lf 8265145767599913156766) (lf 1130507971483648042) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 1008892086894460956) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979623499) (lf 1080987063388209216) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 7453232278088559411208) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 100064886702120) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 126452293746728) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8855491117547673960538) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 7305631306099873546252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073901723) (lf 1116994971498381370) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577454263) (lf 963869284760207412) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 1130534358286712852) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 7305793440084505690132) (lf 1810621) (lf 1810621))) (node (node (lf 15100813457) (lf 1080992562758418538) (lf 15100813457) (lf 15100813457)) (node (lf 35737953509409) (lf 1035930175722225722) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859683) (lf 1130525564609478712) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 8560199067492894195748) (lf 3375405) (lf 3375405)))) (node (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 98960341893160) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 136347898544192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 7305739390291907379208) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12147925125) (lf 837764098019508268) (lf 12147925125) (lf 12147925125)) (node (lf 131953275011216) (lf 837764097147093036) (lf 131953275011216) (lf 131953275011216)) (node (lf 1744981) (lf 1035953267077333092) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8781397853597086302220) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397517) (lf 128652189450304) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 7822257256844736544822) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1130496975696117792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 7010528444612839030810) (lf 3187075) (lf 3187075))) (node (node (lf 29139809902627) (lf 85770363011100) (lf 29139809902627) (lf 29139809902627)) (node (lf 8338874188302428700867) (lf 9150566947541339553850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 1130525565817438282) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 8191183122324250886182) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 8191246172719034187814) (lf 548869)) (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 8486529196882861523002) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108474179749) (lf 1130534363923857512) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7526974222789667537028) (lf 3457387) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 100059853537320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495237412451287052) (lf 8634085144969901506636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234498250) (lf 7305766411889671651336) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1302675) (lf 1026915282369413164) (lf 1302675) (lf 1302675)) (node (lf 3959873587) (lf 1026915279751872556) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 8855491124144743727206) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056371) (lf 7010591487311040937996) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638229) (lf 8456241163) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629418) (lf 8486340043499488362550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224362949183415074970) (lf 1130514567882424352) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 7453340374375221149722) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3260743) (lf 7305739412282139934768) (lf 1597603)) (node (lf 1368103) (lf 8633913981795782049820) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1117004865827602496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777095) (lf 5903651732698609958920) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 123151745286184) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 981901275455766612) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999))) (node (node (lf 1515657) (lf 1035926879670681652) (lf 1515657) (lf 1515657)) (node (lf 99517816152213) (lf 9150666019036560490540) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967054551) (lf 1130507969201946632) (lf 14967054551) (lf 14967054551)) (node (lf 7986667575) (lf 7305604288900155785236) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 1035947770391609434) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 918834387998048310) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130504672680280102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7969822190140798730272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 8781650087062056714310) (lf 11074117765)) (node (lf 31339370061863) (lf 954848891365916700) (lf 31339370061863) (lf 31339370061863)) (node (lf 1908933) (lf 117656200593472) (lf 1908933) (lf 1908933)) (node (lf 1908841) (lf 7010501413119470108680) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 1026906486276390940) (lf 1187981) (lf 1187981)) (node (lf 8707709974640019669132) (lf 1035947767908483112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 1035945570495938646) (lf 1843405) (lf 1843405)) (node (lf 1080995317913796814) (lf 7231817308207136849932) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 50031738740763) (lf 100064887291958) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512781245968695334) (lf 1026919677798383668) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709622509781) (lf 1130514566540247052) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121530463204868280) (lf 6789149498030877360148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53330676293661) (lf 1080989262411497483) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309471) (lf 9150639002936354357302) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1130531061228175402) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7010591500505180471332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 89462576903014139050622984) (lf 1053928083168247836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99740291233317385788735498) (lf 1080989262411497536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 6789167505832317108232) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 123151745089547) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 131949851967528) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 8634103170363527299168) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856689) (lf 7305649320498383061004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043618171440365453450) (lf 116553870213127) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 31339772813353) (lf 8634085131775761973300) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 6789122479731647971354) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2886000675) (lf 1117024658312331376) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 1130514569895690302) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 6789167522324991524902) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 8781650069469870669862) (lf 548883)) (node (lf 125905692565667) (lf 8412526031313100505116) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 1035930177333149754) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 6124949611188743929864) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 139275) (lf 3244399) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 100064014286888) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 9150611993433217990732) (lf 13758980237) (lf 13758980237)) (node (lf 9224444022773874507946) (lf 7453376393276635529224) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1761439) (lf 1080958477897957420) (lf 1761439) (lf 1761439)) (node (lf 12148170899) (lf 94566456229932) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1117019159881777254) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056518695862450) (lf 7969849200743446724620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386137229) (lf 1053954470104891403) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559979) (lf 837769594705231926) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853197) (lf 1130494776941264932) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7969732118148251156512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 7969849220534656024624) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 963856087936139292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 1026937269984591936) (lf 14430036163) (lf 14430036163)) (node (lf 128108608413863) (lf 7305604282303086018568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695903) (lf 85771235328007) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 136347495432232) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958095) (lf 1026937271729553492) (lf 1958095) (lf 1958095)) (node (lf 69826572574823) (lf 7453151215494289850380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416458901) (lf 98964502642699) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424759956) (lf 7822239241346715402292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038151) (lf 1130531058946473992) (lf 14967038151) (lf 14967038151)) (node (lf 16577781975) (lf 6125039689778361270292) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319071) (lf 1080983764853276683) (lf 1319071) (lf 1319071)) (node (lf 35738356244535) (lf 8634040096878999814198) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 1130514568285077542) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 6494001601647080685604) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 8265123215508996046876) (lf 57728185999399) (lf 57728185999399)) (node (lf 1777801) (lf 1053962166686400576) (lf 1777801) (lf 1777801)) (node (lf 62129454243881) (lf 8560027915313891016712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1319057) (lf 1116978478823964700) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 1117015860944044072) (lf 4228259887) (lf 4228259887)) (node (lf 15101173905) (lf 8486511200076538052698) (lf 15101173905) (lf 15101173905)) (node (lf 131957436235982) (lf 8559982881516640485388) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 85232590957989897410068490) (lf 981886982677020730) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819308727) (lf 1116991671687970868) (lf 12819308727) (lf 12819308727)) (node (lf 136904298930391) (lf 1130488178797658132) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 7969786154746709934100) (lf 2056429) (lf 2056429))) (node (node (lf 10625756967207516225552) (lf 125353654730852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819284126) (lf 1116992771602710582) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401457315872) (lf 1130512369932877872) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 8781478931584518651940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1269899) (lf 3457381) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 1008900880973791272) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 1080990361923141696) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081641) (lf 6789194527430081380360) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182981046450943836164) (lf 128652189450280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494582086001678942224) (lf 6863008545114027376684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 1035951068054077536) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8560027917512914272268) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 119856096297024) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136297) (lf 1026919679543509044) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 1130512368456482842) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040449) (lf 7969714100451206758426) (lf 1040449) (lf 1040449))) (node (node (lf 15235063971) (lf 774704900767809564) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130534361105285182) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7453277332776530870314) (lf 1204357)) (node (lf 125905692565637) (lf 819740898383806492) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369674949) (lf 1080966173606936634) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 7969624018563054534664) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 3342703) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 1008908577555300392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480269) (lf 1035940072937799756) (lf 15906480269) (lf 15906480269)) (node (lf 15906726061) (lf 8560289124092278980616) (lf 15906726061) (lf 15906726061))) (node (node (lf 117659959279762) (lf 819754097556504628) (lf 117659959279762) (lf 117659959279762)) (node (lf 12550824099) (lf 963864886713696300) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1130480481410842632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 8560199054298754662412) (lf 2007221) (lf 2007221))) (node (node (lf 8117414157133615939732) (lf 1026937269984591883) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 1008906378532094006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 7010510433512864399392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 8191210153817619808312) (lf 2483134469)) (node (lf 15436406946) (lf 1053928081825726492) (lf 15436406946) (lf 15436406946)) (node (lf 1630405) (lf 116556688949312) (lf 1630405) (lf 1630405)) (node (lf 135805726941351) (lf 6125039683181291503624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511117) (lf 963886874261880872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 8486484176279750525014) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14564139157) (lf 100064886784054) (lf 14564139157) (lf 14564139157)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130488178260787212) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 7305631310497920057364) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956087) (lf 9150566945342316298294) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 1130534359494672422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 8560036937906308562980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 8486511165991677591580) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 1026943867054456896) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 6789149491433807593480) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1220755) (lf 94567328481320) (lf 1220755) (lf 1220755)) (node (lf 7449468971) (lf 125352782102568) (lf 7449468971) (lf 7449468971)) (node (lf 1974417) (lf 8634112174264247173210) (lf 1974417) (lf 1974417)) (node (lf 7584210993) (lf 6272613637970259607564) (lf 7584210993) (lf 7584210993))) (node (node (lf 102814874558611) (lf 1053944576715079738) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388647) (lf 8043744285419708792884) (lf 12282388647) (lf 12282388647)) (node (lf 15101272277) (lf 1103489670777962516) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 7231979442191768993812) (lf 2007229) (lf 2007229))) (node (node (lf 10805813393) (lf 126452293746699) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 981886979388473402) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1130534360165761072) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 8191237164420267802660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217707533) (lf 3408231) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 1116987273641295912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 128651317035072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545428901930) (lf 8560081958509419560968) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626131) (lf 8456044555) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879678096) (lf 837764092986343468) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1080987064327864416) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7453232280287582666764) (lf 2056437) (lf 2056437))) (node (node (lf 1279039888305635340) (lf 125353654517824) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 66524816023593) (lf 1080962875072053300) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 1130534358689366042) (lf 121510733439179) (lf 121510733439179)) (node (lf 925793) (lf 6789149501329412243482) (lf 925793) (lf 925793))) (node (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8265123232001670463546) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1130525565549002822) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7305739406784581795878) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 7969849217236121141290) (lf 1335435)) (node (lf 1026915284114751620) (lf 837755296893321244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1008918473160097856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 6124985639985762959368) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 102263037575208) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1080976069211586636) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1777813) (lf 98965375156276) (lf 1777813) (lf 1777813)) (node (lf 1387139475112869924) (lf 1026915281496997932) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 6125012668180596998164) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 116556688949259) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 1080963973643763766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7969759139746015428640) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 8781541992974418231352) (lf 10000343173)) (node (lf 26940786663461) (lf 918820094346887196) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777863) (lf 1035945568885194816) (lf 1777863) (lf 1777863)) (node (lf 8781695141208057757862) (lf 6125057697579801018376) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 837755296490422283) (lf 3288604689) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 1008923970718318632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101190349) (lf 8412724221582542372950) (lf 15101190349) (lf 15101190349)) (node (lf 110621361574202983892762670) (lf 6272586616372495335436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 954862082686713908) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1130496974353940492) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 7969732111551181389844) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966841503) (lf 123153758814219) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 1008906380545622070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973726) (lf 1130512369530224682) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 6789194542823244169252) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339370061833) (lf 1026906485403975708) (lf 31339370061833) (lf 31339370061833)) (node (lf 58829979639883) (lf 1117015860944044096) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835916005) (lf 8191102041038283653128) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269907) (lf 102263909990440) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 1080992560946429992) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1053962168028708954) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 7453205258689818394636) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073868947) (lf 102263037575179) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577388711) (lf 8265123228703135580212) (lf 16577388711) (lf 16577388711)) (node (lf 1777877) (lf 1130491477735243802) (lf 1777877) (lf 1777877)) (node (lf 1126034063100707004) (lf 8191237155624174780436) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1008894837821505680) (lf 1117021359777448042) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362543137) (lf 1053944574500143162) (lf 4362543137) (lf 4362543137)) (node (lf 6913040483) (lf 1130531062167699512) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8560262117887677497380) (lf 3440941) (lf 3440941)))) (node (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1008905279020367912) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 7453313342881852227592) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408773) (lf 94562295316491) (lf 14295408773) (lf 14295408773)) (node (lf 16107577488) (lf 918828887084367916) (lf 16107577488) (lf 16107577488)) (node (lf 48933972369429) (lf 9150639028225121796196) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638235) (lf 131948912050187) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 7896044233139708969014) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1130500274231050272) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 6641602571436743295004) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 981886981804605498) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 1130531063375659082) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 8560118003799113007142) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p32438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac57151d78f42028a8ead0dd1ad52aae3b78aaa908722ac42151d3860a0c828e8c305071147361448dbca38f1d243a691cd238e41ba8e7c7490e9a2f7c8e6c749239a0ebc1dd8c76a39b1d245e483b51739472e3b78bc8a3931de468851c7876e2e228e2c2f30da61b1a8e1c305063d47068c28de6a37f379c2508dee844b01bc11251bd836e0f428ddc03300b946e63b48c74a36f1dd468950dd836a43728dac30707760e228d9c749095e1b7c36647a78f4e22a43c451b19aca19cc6b85063a0c634628d7c4af016146b625d85c0a31b128c24f918ca357036487b50d1814e02ac8684d519aa246ac69a816d1a6d46ae0b9816f1a9d35466a88d5f02e234e28d4c7490d921b44369849b224d469e254847ca34b0c148c55105814644143eb47d5914e1f528cbc775161d45f68cb917d1a7d468e252849b230a110c3c151a18e961d246e086511b7d467e3a5874908f2461423f802d00f946760f3861d0461466e02990df045e18746df519991461f2268ec23f049234728cbc293051e36428cac7bf2327228c3c5511780a6092488b51918ce636ba8c7c74b0e921284252918d9b5e19446d6518b863e42ac1c45189915a20128c3c6190c3a37e28c2c74b0e9201cc3288479091e3512683c6171a0d460e05f80bd1a35460663a876918ed31b63a48c6d225a1abc63b517f827234828bec28d1a751fce3f9831ea2f736bc30e8df48f2b22a43ca50d9a1b20bba8bcc74b0e92358c6b8861d0ca235ba8bbc5fd21df1bd48778868a2eb1d8466f5173818e45c60238084a2b345648ae516f80d2014c0f3914904e645b63e3916b91521f5a6efcddf0f9145a60299148a2cf12dc8a251658d56336a8b1c1a102de028c03e91618f32229c3c9515f81720a4c177515d80da00f4042515b8e9a1d2460786ab181545663a9875102424402891c7530ea200f401f819aa1d712a48754783894212946fa477d8f8a1f343be87830f0e20a489151578f3a028a3c0c0a30f321e743be87810f0e2094891d12300b9455605184250f3a454e4518824a2a30aa4142514f8f9a218c414514d80a601546d6514b83c20a228a4c1e70459451e256913f00a61d2c8758dd10b8a451428f8dcf0c3a0fa421550eb80da1d2c3a490eaa28b1d2c8a0514380460a228a0c52f0b8944fe3a587490942129489ecdd10ca2373a89dc67307d215b423350dd80de437289cc6511bed44de6b786511ae12a6e56f826f1535449e89380a2a26b22a43f451338e964192898c073225f12a4058512d8e9231ec63986b318dd44ae3a48aab15621aac5564ddf91461e72697cddf1a4a098469751298e061bec255863a9bbf097c1318ddea24f1e8417891258f061fba891c0070849448603380691ac9447e02c90d5814643543c347af91261eba88ec35907a1446e3a6874903e20a2288cd10b0f7543d687a87c4a22f00bc02c5115914e1f12889c8a90f5944460dd83cca21b01c4886510f859244360f58288a217229c41051098146441e3d6910591521e6a881c7bb0395440608d8196a1ff1d343a5816580de0592869d0d302de01b46a650fd814e0bda87dc77d0f0e016287cc74d03620f3287bc1b7218143d64538786a1e722a43d350f18376438a877c8ad113543b60388284a1d7123c23c507b80e641ea874c7830f99439e3e680a30f061e8286ec74d0e964372112c74d0e920a1210ec21d00320892872c34f0795438e3a683cca1c301bc86e50df83ce08aa86ec0df02d1436e17690d98146435e3f390d5914e1e62869c16b02da05bc6ae8d4d21a3011404250cf8e961d24251849f219b37ec3288e00a1971d341e550c99b3e431e0f48234a18b07a411b50c38036009c10d50c18e9a1d2c85fc06f02d1200e38a84130b3214523c2c785100542ae8558804a17b1c542a58742a17707cc0fa870ea17305140ba50b791561fca85ad07d00512c761758b1ca167011c10f50b1874a03e485747fd915a1ff2857c71106160dfc19750ad8e2a13ac2a6859b01f6145a855c8ad0fe142a62708506a14f0c0c1148342913f227c37a50a58f662116452884490ab215445687b0a127424c58f876b09a62c72851c32f0096087a850c85b10ce203284fc841213b22b442a509b8e22198c39f5099819a0bda84bc7110cde1cfa84ac74d07320e6c18b8282a1272c643b68b1ea1231ecc3fac8a50fe9423e389860b0eb21452846c721076e0d0a834c1ed03d6421a64ed087192b01c40f58282854f07ac153828099270fcc834465180e612c41f9847c8c97192c32486511929192e64e864b1925422e17790898f8a229c3f3439d8e9a0e8c1ce50878e9a0e72842c0a701521702841c4b7037a14bc2de4811914e2042840c3a106160cb283fc0ad005141f60f681ef0e1d41ee259847ca0f312ec05850778e521d1283ac56b20ca418a42fc8a710bd41ce58683a317c51d1e2b18746a0e31c443a3506f8e921d3460a506d819a0bfa835c0f3041a00a2834c073096211d22ecc5d90ebd419e2e8875ea0c734ac2b68d2c8b7f01cc1f690628b7716fc05785baa0cb06cc2eb84ad0b81418e24484a908e9418610c82110051417e2ce83ab0ebd41762ce875ea0b707c4140486b915621aa82cc5950ebd415e22e8574a0ab18e411e505389821354058505181ca058a827c307075e0e1a11ec1f1047941362d084e50add) (ReplayFast.packedGroup 6 0x19cc328847d0f3a45e46b783e311462094212521fa1ba067c02891df232a34dc6b08065005a090c88f50fba1f61e626bcc4a7247e06bc0cf805100ce028c3cc88a70f0e36ac90f8d7b244e35e290fc4a7247e067c028806701461e7445188251b5645d43cf889310c21e6445387870f2606bc0dd90dd01561d243a69247249649443b3924d0ada370414291df0516487c6a3525180ce02ac3a4874d1b7a0a148ef828b243e350a926d23f035e067c2d585c9249a36fc927c43f1b85493686e87530ea21d2c8ef91950332294c0b792271a75492e3a987510e9636a46d78da10ece15b48ef81991a7a05bc5295247894e48fc0cf805100ce028c3ce88a3104a36ac8ba879f112621840dd87030df6108432292471b5236bc924c7670ada172c2d55247894e067c028806701461e7445187c90f32229c3c980ab0e921d3430e919f05120a148ef919503c20a2c1168243243e34ea8cfc74b1b7a37043b3856d19b545d605780ab00a21d2c3a4874d08aa11f401383e30512368492291a09b57129c91f819f00a2019c051879f1126204c3ce88a3104a1e644538793035e06ec05780ab0e961d248ba865108f211f423f83e307da43ac9238dab249235140b7919e9b57019c6d58d3d006605bc03e524980a24912923c0511af63614922c61d084945d60cf874b0e9248f492191751bcd490e3b3838507b60f0291ec74b0e921d3491e8d82a48319cc5fd523f835e06ec0de90dd0e961d243a680bb017a02d46af8d831b1236346bf8d3923be43ac6be923d9b0e0e14339856d17f5439e873822ca2eb15b43399174a3bb02bc3a491dca4770edc54f52398e961d2425084a523d5422605787490da21b3430a86d3211208ba91bc6731b7931b616d8051017a028c3cc879d114e228c3f387c905e608b436986a90c2a31b291ac2cd015e1d2436886cd0c2a1b4c1169089a1120bca455c2891af92276455889d0de92a161da8a84a4670a2c1384b818e961d345c083af076e2ffa918c74b0e9a2e5462a83bb17ad48be2b68c54a45b02bc915c74915c548a60288060a44f0144121803100b148961c283bea447464c3f551cd81561d243a681e103ce473290fc02d243d488630a86d0a43f05bc03d521d9b9246546cf521b8da2375a90cc05100b5485e31c8df5242b132423c521380d2019403592119a7e483e8758dc0a41b2b8c6dc520b85aa0b2c6e652098ef6072a903c0af0e9212742508df71c0a481631c86d0a40719cc6fe52018dc6368a8ffc05123fb00cc02d518d8e961d248c651fb85ba37228fcd1c90e9e1b4c37686391b7e373c6c28de505aa02f48fbc3d705e547d68e490c71b21432619b90c89b3b09541318d9ca3e7185421251f18c2a08da8f7c0af0e9218a436851ed894e433a6efcddf045d2e063a5874d17720ed45c051eb9b0e19446c251e99126204a6bccd7d232a35e28e3d1c717bd44363a4874d1b2644346dc51e5a3ca35da8cac1eb2329479e23e8d98a3cb0e146e451e388fa374240ec8a3103947860f582c49057205441551df80da1d243a682a30509477637086cca2c3458405151db83d6086a8ecc79b0145441e1c280a3220e05228e5cdb9070a37328e4c071223546e62079060a32b1d243a6807105420a1a8c5d195039145c602880b500f6016c894d1930f2d35a61c2827096cf13942d08570969701a41384b2596ce028a362c6c522511fce45587f296132c943b78b0895572dd43b78b4a9423437440248079156201a402ca111a9e201408d8d18900b2aac5088d4f100a359c12f811d1ad120165088d4f02362012618c5bb09821712402cd19100a35d45e4c0d116b71bac17f4805900a2aac13282511ad20d446b14a1196b6048c5088d670ea61d44073819716b620141be8bc91aa22f1c6b0835116b62aac6b18243024e34625e4c749146e1dd45324a118ea61d4407381971abe20145ad837906c62aac3a4874d1792284451b8a2707ae46946b5823f069a358a5e4cd5f0ea2039c4028b5b06f21bdc3a487051862145c5e483d7069e35aa837c24b08a235d25e4cbc9169530c60958b5a96c31dac63b4b5b81ce2aac3a987510e9235a45ad837106ea2d84092819718ea28dc2b08bc981d630c25e3c06d018a0acc8b84b618dee1bec3a4874318e92d6e07387070ea61bdc197874916b62dcc3b48b7496b71d2c3a48b6116ea1bdc37d87430aaa159c5ad85bb0b4e35ca5d7c7f70fa722643e94b9d8df61c14092853496cf224c3cf4805900a471c8e74ae38dc61b32402c7490e9a2014837876f17bd20163a48ae3100a2e72571c8050e921d341838ae3175e07ec1e58b6706c62f1c8c58b4a978f2d9c3a4837f23712d9e6b5874912fa1d4c37b874b0e0e1d346ec8b67178e0cba5d7c8050ea61bdc3838baf06661d2c3a4874d079625f46b58bc781e603e40b34baf95c6201455586f70e061d3c3a4874d16ce0f2c5a58dd91b2a0e041028c650c1a19a43b58c7296cf2aac37b86fb0e920d8c1b7836716e61d0c2b3876d16cd2b8e402874918ed201655586f70e061d3c3a4874d07962b8c6ec8baf060e0e2440288ad0fe21dd45e3837f0ede2dd418f81fb040a3404306866923912f1e3a4876f1a252ed63bd8cf2975f1d248e54ae38e9a0f2c37b874b0df61d241b1837706d62f1c5e48bb50e8615542b38baf0b76169c6f54aab8e92)) (q (ReplayFast.packedGroup 6 0x1e2c6b5807502de06641628a089a5f44843a4874d224e31ec5f08c730d6a47946f7478b815e0f5c6f7878b094212948e0478b87ba0f5c86e88ab239244840cf805121b209548f542f1a1ba22ac8e49121033e01443a9874f0da6364417890f10dda47743c5828b05820b140f490eb046e18bc3c1912707ae1fba3c1c7831bf6127470047ef837a37aa3c5c6d3115647243f780510062095402c878b11461fac17791f7051a36f23f7c8ab037a428c6cd42f19b22437445591c92242067c02891ef05e21fbc165828f1a5e06fc6d58d49245243ac3c38dfd114e481c6cec799014534be17887ef051e0a2c45591ef00ae485c1318d9d1a5e352c0f490c7008e0de410d5217a4520bc43f7828f059622ac8f780af0e921b4436981c121ba4724890819f00a21e1c3c588a711461e643f580a323f247dc24e8d4321d6379a3f7c8ab1b2247243f4c1bd1b890bc63a788ab23de02bc3a486d10c72364436990dd239244840cf80510ea6485c16290eb05e237146e38dbf1b8206fc131849d23ba4362178c74f11561d4c8e49217058a43ac05787490da218e46c886d321ba44840cf805105961fa40df87ef05e20f5c6b78d71093a449a3f4c8ab015e1d24368863923de43748e49121033e01446d58df71bfa127486c42f185961d3c45591ef0ea6472490b82c521d61d2436990dd2242067c028874b0e9a1fbc1eb8385224e0bc45eb8bdf0fd61fa422f88a3115237fc3c587d704c609c490fc00500b9485e45591ef0da6472486e874d21e247743f783d714da098c6ba91371b8d1fbe45591ef00a237b413182ef0fde0184431878ea26f0f5c1c28af69b2322ac05780ab0e961d246c884a7093e128c86792170da1364636990dd11564724890819f00a21d3c92290f10dda4774051879f1126204c89b825504be47ac1eb91270516428c6cf8d611b221d9c1c283c0a1471d4c37b870703d208dc11a865d06a2428c10e51eba3d6365289bc0a30f32229c3f391c9243e44da922d0dd11564724890819f00a247bc6d581bb23ba028c89b8799114e1f9c90fd1f705e60f748f5cc6d1bb1477690582cf1b7944de05190d90f32229c3f391f71b7a0a346ca4dab9156015c6ce8d2f18db0d4486348aba1ba067c05780510e9206f40dd81af18da1b343698dab1156358c6bd8da91b66463403380bb01461e6445387e7226e368c8fb82630dbe36d289bc0af0e922b8c63648ab8e9231b40d781bd015601443a691dd1156362405d921f245a374c1eb923503c2079c1448dc4915736ac057874918da1b4430a81af21ba067c05580510e961d3490f88ab1abe02ec86b91370512009c0f0847d21ce01ac6b85137a24235940f390e6a1af1d2c3a4849f094644da455d21f1b5602bc3a48c6d0da2185436681af033e01443a5806721ae22ac91790e7093e128c8f5522f817a1b8c6bf48ab81561d243a681e103ce22aa86bc067243e47746d580af0e9231b436886150d9a067c05580510e961c0c37d874d0176435c32386410842194491781e1000a079c14491a1093e447a917c6d321ce08b424f87c5114e1b8c3f391f71ba1435e05d8067243e47746d580af0e9231b436686d3033e01449169245245e028c1eb90d705e5491605787490da202ac3a6849f094648fc1eb923503c2079c14491a0a47f37543138dcea43f02bc3a48c6d0d9a0924128921ea45f02bc3a48c6d0d9a487e91686df1ba947766d580af0e9231b43688615035e06ec0de819f00a247546c191cd1bd6019c05d920121ce09241288dcd23ba37b2900c74b0e92127c2518de722eb19446f24dab815e1d2463686cd037636ac16c82cd0dc637326d5c0af0e9231b436681bb1b520b3c9004c6d837631b46bccd7905b60b746d44d799b6e0b646f74c6da47e06bc0dd81bd21ba067c05580510e921d346368db71aee36346f78e05219e019c0518799114e1e1c6bc8dc9051207ac9138d9e9af343746bb8067033e014486780a30f3622a43eb87ad015e029c055874b0e920e140f382710516434c0a4814d000615b4700847908fe458c8758d4c98db48fc0dd81bd21ba1d2c3a48c6d1b6637ac6b98d791b8a0e146d584a1094a44e689c8dfc9b5735e46e281e721ba35cc033819f015e02ac028874b0e92028c3cd879d1152228c3eb882504ee19cc6fe865108fa37dc1f192449af343746b98067033e02bc05580510e961d243a68289004e07ac23e8d9b1bfa090c01884a1223d31b691f81af0376067c028874b094e35e46d5921f00ce028c3ce88a3104a45d46368d7b1b5236bc6d18767245d44361eb8c5498db492c636824904864432925c1bb035e02ac3a587490e9a07840f191cd051244343b38d7d1b8248be1eb922e98db129c0cf805100ce028c3cf889310c21e7445187c90f32229c3f381bb035e439c115861d066e49343b3924b18da361c2b68b80a49b1854253819f015e02ac3a4874d1bce37946de8dcd0ada0a241428027051610d4177851f0d5e16ba925c76718da0f5c9238b8098db019c253874b18aa31b4923c56d1ba1487e0dd81af094e43740cf80ab0e921d346b18d6b1abe359c6b2876704920f5c144898703c231b26d5c1bb035e35e425390dd033e01a46d58d631ad6357c6b381e704920f5c6364d79894e48fc86e819f015e02ac028874b0e9235e45088d63243e44846b291b10146) (ReplayFast.packedGroup 6 0xbc40dd90a285e31fa445582f11a5e356c3c590dd239244840cf8051014606ec3cf889310c21e6c454882f0fae1eb4890819f0e961d246a9814d0296003c6aa83851bca37bc32890cf1bcd35563cf889310c236f46df8d7d1b8a37243b385ab0b92493a6a9c19f014e02ac3a5874902d6354c8688d591bca360c328816d02de379c6aa8d430ce60114232847f010d35663a587490e9a0e146ac8bff17f61944869c767240543466c68def21a60e14145814f001a09c26a9c74b1b7a35f46e28dc90ece16ac0e38c548f471e8c051478b9a5e0bc486e88ab239244840cf80af015601443a587491aa606c40d991e72146366c6ad80a30f3e1e844498863102622543f4878b0ca243441c28a751bfa1d9c1e083c5066e1de411d86150d7929d61c287490e9a29d2868ce050ada43323c5d1c91b360e143a587491bf637dc2b687671bea0f1423e83370f15354e0de8d52a19347246df8a092191428e85182d505ae37945048deea14747246de8dbf1412428a864d1a1094237226d5d0a31b5535660b58d8502da05bc6ac8d45178e43448648d969aa722ac1788d2f1ab647246cd90dd2242067c02881bb23ce0e1416a80a31aa61e6c45487ad0fae052400691e29ab702bc3a58749245647b46fb92070d59354e0b588ab239234bc6cd81bb23ce0b541c290dd2242067c028874b0e92028c3cd879f1152224c3eb88130fd2354c6fb8e051b1219440b6816f1bfa356c6a4867321a20a2c13a4d53a3ce0b541c2874b0e9215b486687670782354c6c286512479354e3a8874d02da0f540e38c050bb604ac08f8d52a19b1d2c3a490cca3cf1d2c3a48de51bd619442b68de69b3746842b68dc49a5f437445591c92242067c02887e91a5e366c6bb8d6523ce0b5c051513b8006016a6d5cdbd05ae37ba6cdcdab1a5e1fa486e88ab239244840cf805103761fbc6de8def05ae028c3cd88a9105e366c89d8de69b37437445591c9224234bc0cf80511b561fa46f78dbd05ae028c05780ab0e961d246cd51eb8ece0f128f3cd2f0fd222ac05780ab0e961d248e78d9b9b3611f28f2c47f08f143260f292329b57437445591c9224234bc0cf80510fd2428c051879f112621846d591cf23ca37246e081af219235f28f2c7e91b56473c86e88ab23924484697819f00a2428c051879b11521f5c1c291e523c709c414591e2a3cb1fa4455842105e2029c0f087030df608dc5ad863aa3c743f417851cf9156472486e91c1942246c46bb512b9a8e35342b690cf8ce6119a864c1bd24923712529c74b0ece15b452950a385aa47ea6d5cd2f0fd2437445591c92242067c05780ab00a21d2c3a4847d2146372416e8daaa14734bc86e88ab239244840cf805105aa36ae0518d9b8f3a228c41283e3004e01446c8d1f10849362e8fe8d6c9a5f1fa425284a3037a38123f4d22d05e30bc43f481bb1b991fa645582f1015e02ac3a587490fd244fc6eb86cd1412373c24e92151ba11fa645591c905e236e486e8d67070a02bc3a587490e9a1fa46e786511ba228246eb8a758ce61d8c60a4a098e924812230c2d5070a003c008814f08c209da3f4d0dd1156472489082f11b720b540cf805101461e744518825015e02ac3a587490fd23754504842507c60fa48f14a09815e1d2430a861724351fa63cf8893102643741788d671156067c05780ab23de375c3f481bd1ba51fa68e48db905aa0e143a587490e9a1d9c5ff83c50ada0cdc6e8847d0f17009c11a42f1835e0bc21e1c2630f010bc63c582cf015e1d241e186cd115647bc36886390c2a0bc486e91c92242067c055874b1b1636141318781093a48546c3478180a21e023c5c2f1035e06ec6c143c385e243c41e18a091156472487891dd05e24374890819f00a21d243a68a750f16028c0d7879d1abe35f4451838517ca2f7c41286730fd11e2e250878a953700c412a805894eb437445591c92242067c0288d8d1b9247940d98e05219e028c3cc879f114e224c3f38813077e432412a828d05d9282617890f107b20f0a3f4c78b015e02ac028874b0e921d9c3598a090366361c328847d0fd23612504c0af015601443a587491bfa194423e8df70fd30f8c212478b8e961d2491c84a7094a06cc89c46ad8ca237f21e1c1af1b050bc645591c9015e02ac3a9874b0e9e1d2417886cd21e21e2c3f483c307ae0f741758def1b7a3764356802703d211f41608de70ce629d2356c8ab06a208d21e1c2f1115602bc3a486cd21e21d4c3c587e92392477486e9121033e01443a5874f0e9a28241e18d771b92479489b8bd717be0b0416281e90d5a436c22f90eb1c011ab6455825f046a0d446f043c3a1ba22ac8e49121033e02bc05580510e961d2435690db04aa0f0c11a91f5239e009c0f4867323cd0f0e86e88ab239244840cf80510d5a028c3cf889310261e6445387bb0e961d2419b83c3077e1aac4028c4f028a0722504d0dd11564724890819f00a237bc35690db04aa097c8f546ad8e921ab43588c768fd302bc3a486cd05ce0b8c3f4912b1bdd1fa617182e70e9a2a4417182e7015e1d2436690dd1156472489591e48f1722ac057874905e21b3487891c90e9a1e2c5048c7b17c231cc1378dc91b7a1d9c3f44a09a3921d243a683d705c22a6c6de478b91564724057874905e21b3487891dd0ea6070486e819f00a21d443a78d2f07ae))) (q (q (ReplayFast.packedGroup 6 0x1d348ca91df050a0a2414581e1028634ec22d8df49a7712dc6f9445b8f3622a43bf8799114e1e4c03380511b2e3514018845a8287019c02880a30f3622a43bf8799114e1e4c69d8031248636bc69e83e90285490e028861d0486439a69dc79b11521dfc3cc88a70f26019c0288d991a760fa40168143828601ea90ec2dd00ce069c02880a30f3a228c41282f11b82368490e9221a2ce36fa90ec2f100a21d2c1f48c318c3a10ac28f8c30a2a30f0469782f122a247f68b38782a2a33724038911b1b6e0eb46bc81a700ce01440518799114e1e1c7018dd7049201c402887490e9a017401680311a9a45446cf4e038f32229c3c38dc900e2446c6db9227243934be0d3806700a21d2425d91fd239228243668dbf2442380c41288a30f3a028c1678d2ea3fb0bc43d0921523fa48ce8b392219b362b8c6df4d9b884212746cd5215859e0b646d151fd85e21e8425d81a700ce01443a480a30f3a228c41287c91c06459c91080510e921d346d68dbf1b9e01c4144824903c208b2701c74b05e212ec2e2851f00a2380c1f484229c0710846cdcae31b811e8625d922a8783366c1e08e030f4248cc868d0d100ce069c8fe50d1816a43428fece0505ae1d243a586511bee1294039805101461e64453879323fa374c87584a923ca35223d0cd9b078238143a4874b1c0619446fb84a500e6019c6e2911b1b660b6c30e87a121c637ac0d392148f431e84701521580e6446c6d987490e9619446fb91fd0f0209246e94e039b360f0470282f10e061bec3a4874d1bfa485405980bb017a02d46c48dd31a9243e40368deb23be37143398385016212ac6fb92430c76380c30b8c0aa4871bac836523d9b66381438186fb0e921d346fb8645247318746055215878237f490a92339bd6438e17890e2a42b366c1e08e05242a472453a8dc4a42b366c1e08e050942019c0d3805105ba028c3cd88a90fae36cc90a8dc50ce60e140f38276a42b0f046d98d9b1c0a128403381a700a20b7405192331ba6092436b82dd01461e644539214a46701c43cd88a90efe1e6445387930782019c02887490e9a477c14282891a920a2c0f0802d08b71b1403d845b0287050c00943c1a4660f028f2c28f23c948ce3a4874b00e60bc42548479241f132c05851e5a3ca1b12906c0a905fd44be039912ea3fb01cc178912f895237ce06880b09bdf43c46f74d4780a236dc6eb8df3049246ea3d0c07305e202cc89746c5805a01fa1e0cd9b0ada38048f681a900ce0bc40288d471b820b5c1e086c51bce1e84051879f1126204c91947a1817643e46c346c59b821d341c2876712c202c4068920c8783366c2b68e011a8e370416b91ed0352019c02880a90782028c05d80bd1b0e374487c8de7070a1d9c17f84ab1bea1d3437586c51bfe185c60743c19b3615b46a38dc105e21d348fe87a110c622543cf88931026380416b91ed03520e143b383c1241e12ac6fa80a91c020bfc36986eb0d7a185c6ff50fb9c021c0c37d874d2471351e6cd856d1c0247b40d4806721f602f405a8dd123be351a91cc64522f6303a919c2f10e9a47f416b81a90e9a0e143b3924312c20f046c380b1019a483e1ec8dd0a1f701443a4874d00e2446c1448daf03d60b6c6cc80a3048600c487d4d9b85e2366c8e7c4b50e92473c3664d9b895e483c6fe8d9b00ce0bc43a4874d0d9a1b8c36f8dd323e2380c1318dc5246606846c480cf11be02c2919c2cb04c602f43a486d10c2a01449178df7141236cc0f3914921ce1f2422f88a30fb209da917c0bd093a0f0a90bd2170f3148563f39214a45b02f405a8d40a43702f4251861b0785485e45386c70fce1b4c90ac3d905e5483e2b682f10e921d3490784af0d9a473c8fe520f8ada366c1788749095e1b3436886e30dbe18548f8920f239e23f617884af0e921b3437191f1241a02c46e887530e9e1d3447e520f8ada06a403391a1214634bc6e384a3016a0b3c1e148fd80da351c162828f11f948366e88dc10ea61d3c3a680cf018e361c8fdcd47058a47d61479136a39f1d2c3a491cea3e31d4c3a787490e9a01c41428289016207ac8f84d9b9b360bc43a691f523f5481636686d305e5366e25782f10e961d243668d9b239f01cc8e784789b37366c2b682f10e9a47f61e68de6a3f70f346f551f585e21d4c3a787490e9a0e146e28071050a0a240f584af23e946ce25787030df61d243a691b307a21b441ac8640a39f13440584d9b8ada0bc43a9874f0e921d341c291cf1b3601c4142828903d647bc6fa84ab23eb1b3405886e323e3031c16451ef8e9a01c43a48289004e1d2c25a847ca39f0e142b682f10842473c06784af15c637048f3c0730161473e25184210ada019c028874b0e9212bc5718dc11afa428c0398479017600b423f9163059e4832571c4af0e061bec3a48071223622ae36686d10dbe1902178c749015e437417880bd016a22ac6b38d3721d62b8c8e751e38e921b3450486e31b9d22ae0d788aaa1a343ac6a450a39b8a34fc2b6920e9ab71b8c6a08dd321d6491a697c6e31b7122ae0dd82f1017602d469c90eb115647246be8d2f1b1a48f40de8d889a5f0bc405d80af0e9248bc36642f191564374057874b0e9234bc1788d6f0ca228248e742f1835e0bc26acc7670b56354e3bd8c548fd30e140a742f1837a0bc23c5c461219d0bc669788ab015e) (ReplayFast.packedGroup 6 0x1d240d486ad245637bc3d08de50ca245466f380b1134f1d2c3a48071246e26b23d0cdef1b521d2c38186fb0842187432289a701611ab62308da900ce014425484ab095e379c6f28d791bde0fa430e915488c3016c17884610d5a1e848a5d1671b631d2c24d82f10b821d243c18d9780e64542356c49b0e961d246cb91ed1c0a129425086ad249d365e24d922a88c3069c033805108c212b43d08d7901461e74451882507820f649228461095a069c033805105e21e846bc80a30f3a228c41283c107b21e6445387bb0f0e1d2c2e085c720ca459c6c281cb244e05ac0b78d97178e35121e0c74b05e2171428f805107824942230c05b05e21d2c6d8922b08c236cc9308db6a1a726d40584461834e019c0288db1245635e4051805b0e961d243a6914b084219442309263070a2fec8698bfea4c70bc493192679b8a49960689258a4c7016c178874b24c31d9c4da8df294a705bc5294461834e019c02880a30f3622a441787d70f5a016c3a5874d1c064334068838503ce1184231894f029a09c423f807902d60a2c0458d4ca297016c178874b0e061bec3a4874d0c8a493c930861d19ae2fe466d83850ece1aac6e291fd19b136c62578d791b6212ac8d94db1834e019c02880a30f3e224c430805b0e961c0c37d84210c8a452c6d98db70ece16bc66d85210c2e36c42268db4a297069c033805101461e7445187c9015a016c3a587490e9a498c30e8bf919b60e141dd87671b8a452c1185263834e019c02880a324c3016c3a5874d1c0a380c92fc38524bb1d945ff525b915220ba92cc0710161495e0398478a27744ec0a7524f8e961c0c37d87490e9a37dc6fd86450ece336c5ff8cdf0d520e1467091fd1b7d491e02880a30f32229c3c3805d000a439a8fec7490e9a01c414282f585ea02c22d7c7670b5d46ce02d874b0e9a37dc6d68dfb0ece2ffc1c28dbf232a365c1218aca95bf36848ef8d3c87831084211842907c60fa48ad917b1c01050e6a191df1b79016e178874d0782050c02d80bb079a447254cc7bb039d016e871805b07820bc40a18141a2ce379202dc3c10e960bc492385c50a3e050c033805102822a6456f8def21e212946e6911d05a2068405187990f3a229c4518787104a016c003842295bf10841e082f10286019c3a486d115be18543149133239e494c8d98dcd241637b49178de695330504210924702860f0403380510e961c0c37d874d23fa37bc32284a507b2493c41288a30f3a028c0d08147186241946bd861d04922a6288ec74b2239495621088aaa3fb108492388aaa23b41946c148ab8e061bec3a488aa828310843a583c105e2491c2e2814300ce01443a68141225e44cc9158def0f062b7c16b9253014647f488e8de6a4a71d340d0911d1b0547f61f4851f05e201443ce88a3104a10ac30a8237003e37ca56fd1c90e9a44746de41418842491c0a183c100ce0bc402886e11bde129456f83d9104a228c3ce80a303420504899912f1b0d05060a18421248e1b846f784a500ce0bc456f805107820f6441288a30f3a028c0a08147034220844538793027e1d4c3a8874b0e921d3422a91fd17d601d4016807d08ba289c832819887b31294210874b05e2171428f805107b20f8c1f4915b22f610a28adc74b0e923046039847c95bf1d341e68d7887b312941ec4adb95b62b7c3598ae6981b303460a86af182130363a6915b1819493e16882db1b4549368b38d8482870f040a180bb016a493403680b305e2491c058524d8e96419469c51fd88421d2c38186fb0e921d34370864520ca361c6c68d7b0ce648e2618c74b20ca35fa5f5c74b20ca35f48ef8d3892af37248ef8d4c8dc31c0c37d87490dc1050e0a180730e961d248fe83c08287050c1e082f1186237e48fc83c1028630c43a582f1093617041c287490e9a115c22f8beb12ae133c058524987ae2f7a6fcc3850842127447e87829863050c1e082f1186237e453a91f9a2ce37d26fccc3102860b5403381a700a2028c3cc88a70fce0eb41e0924924a249343a48a090d9a1b449278dcf0c5244cc6fc826323f14946178924aa49f0b7c8f1524d8e960f0417892490b82050c16a8067034e1d2492281e72496493491f84d30d8d48fe028861521ce0924128923ea49b4924178922b2497459c6fd5249896e12ec6fd4c3182860b5403381a700a2028c3ce88a3104a0f04178874b186229d492385c50a3e108c21483e50c2e37c42238dfea48f12b41e04c3182860e1461888fd1c011b8636686d10dc21902618c14305aa019c0d3805101461e7445188250f3622a43eb87ad0782118461841438782050c910c0730e961d248fec4b305e217048a8c4c708f1050e1e082f11a5e47f48a882dd034e0f0403382f100a2028c3ce88a3104a050c8e48dc12442487e1f48c31895a0f6617880510e9630c20a1d15105ba069c1e0921d0286487c1e081a700ce0f64922c2f122ce36b21ecc2dd00a2028c03882f10e921d34142828b07b212dc8f843d98f32229c3f382dd1b9e09241ec82eca43f0b7403381a700a2028c3ce88a30f921e644538787084249146d7917b1ba2092490f822ca48b019c02880a308b62a6c6d14c318b8a147c2114a9b80e21e64453878700a21d243a6828903d62a6c6c7445b87d20144051879d11462094178874b1861050e038806700a2028c1e082f10e92)) (q (ReplayFast.packedGroup 6 0x253c0a7800d04e20a3c25791cf0da202c447e86150c52031c6a58a09245e35121e0d1c90e9212bc3688a090c2a18a46df83c31b8d000e66f83d900b6019c028874b0e9222ac6bc80a30f321e6c45388a90f0e1eb43eb882f07822a6c0018de51bde19446f390cf07ce10dc6f1400380b609b49278d7919be019c3a587490e9a0e145fd814f001a09c41479185000646446db400399be019c02d8385029e000c028824900b12a6e1e08cdf00ce01444558d7901461e64453878707b2437c1e088ab0282016c3a78a9b1b6e36b49228cdd1b652a6e1e08cdf00ce01444558d7901461e6445387e707b2016c3a5824915c601c454d8cd915961d2c3a4874d0d661abc5fd83b505e533661ec824900ce01440518799114e1e1c86691e300b92b8e1e088ab07b2016c178874b1b9246849278455243a45543b389b50162033c8868d7c953701c40518799114e1f9c3a4874d0d5a439c19b81e117020a1c14582ec8783337c0338051115635e4051879d11461f243cd88a90fae1eb43cc88a70f0e0f6421083c115360e146d48def049218748a44a9b8df61c0c322814100b6019c3a587490e9a2fec5ff894f029e05345fc800d01aa05ac35982711aba351c145828f009a35343c5c0c701090f0637d88ab0e0610843228d7919be0f6402d806700a21d2c3a4874d078236a46de8def049201c430e8cd721ce336c0f086ab050e0a2c86c43c19156337c03380511af2028c1ec83c1153636821e0c05b11561bec38184210c8a337c03380511af2028c3ce88a30f921e6445387e707b21d243a682490f162b8c03883c10da64364179828b17020a1c19b81e104550f0637d87030842191402d874b0e920f0430e913313590f060a0806700a2028c3ce88a3104a1e64453878707b20f046a38e052436111c7034ae388421d2c3a68dc9233618745fc83bb19b51e2e45586fb0e0610843228cdf00ce01446bc80a30f3622a441783d90e921d3405684ad09522b8c144878b05092b8e6e490d10c3a467a455ccdf07b2050403380511156336490580a30f32229c3c38ae321bf37946d48249086e46ec6f14ae380ce0144051879b11521f5c3d684af07b2050402d874b0e9a0e145ff894f029e0534006816b04e20a2c147828d15c60144051879d11461f243cc88a70fce1d2412490df247e0edc8e24cd9895e05041788cd91b1f47c46de4cd999be12bc1ec8141059e44ec66c4cdf834e068488e8dde95c734f48b98d8e9157108425788aa8f170784145916487b3438c0a0805b00ce01446e681a715c6375c16e80a30f3622a43d687d7105e0f646e7913d19be47243c58db899bf12ac6e68dd700b61d3c8a28dd319bb1d9c66e84410dd933763a5874919be1c0c37d8ce10d52110431e8cda87b305046e681a700ce01445718dd705ba028c3ce88a3104a016c66e8dd721f212b41ec4cdda3923372571c141095e373402d82f10e961d345718dcf23e245148e5925d1ba52b8e0a08dcd034e10845718cdd99ba36e289ec74b0e9244f28f1c06700a2028c3cd88a9105e1eb402d802b000e000c002802d08c6052c8b28d4d08fe05ac145808ca2cb019c02880a30f3a228c3e4805b0492436c1158337170145161789144a2770bc48f85133a2ca335a87cc4210df61c0c322874b1b9a368c6eb8dd321931d9c30e8cda99bb019c02881412416028c3cd88a90f5a1e64453878704da016c8e5913a99b3019c02880a30f3a228c3e4879b11521eb43cc88a70fce1e1c02d87491b4236f4124924700ba185400180050d8e053c11586d3075e0bca4d6c74b0e92338466e86b319b11fa66e68e031bad050602d82f10e961d2416f814123921fa424d90f92192478c8998def01a202c44da86b5135944ce8f6805b05e21d2c3a69155070a36c44a78d3aa1f3126c210912f24561e0a3f4c14105e21fa40d3925321f244cc6ef47e985e21d341e687e90282472416f805b05e2493c8f19151243e490492851519bde03448979150a4831d2c3a69240a4a31d2c6e492611b79493e25684af1ab236ac91b8e0322a948de2558de49c071d2c3a683850ece2ffa6d5c4af095637ea6acc4ab1b7d1fa687181412392016c03382f100a2380c9158dab01461e6c454882f246e1fa4033805102824724701922b1b56028c02d82f10e961d346ac9241870a253c6f94e038282472403380511c0612bc6d580a3248212b46f552418f3622a441784af0282472425690d09c0705048e4805b00ce0bc402884af1b56028c3cd88a9105e380c91bcdbd1bde44bc8ba8de69c07019c02880a300b61d2c3a6925f1ab31e7c449886100b61d2c6ac8e02a43f472402d82f10e961d243a691550b8a4944897921f070a2fec4a786731a7637d290fc52f1b7d45563a587490e9a37dc6e28e050ca20e149208dfc8fd31e7445188250f3622a441787ad0282472402d806705e201443a590d10b8a147c897842322aa003c3f450d180b6019c7028dc521a237f48bac3e9219d32e63a5874919712fce3a5874d17fe2fdc2d28bf2a2ab1e7445188252392487c6e04cb9997210a43598cbc9bbf069c0d48dea80c301443c3806082830bc43a683cd02811ab66ef80a288c30b4c86f414180b60bc43a5874908c203440a0849b245646fc3d0917482831184068805b05e21ab46f584ad24561e840a046ad88c2034402d82f10e96) (ReplayFast.packedGroup 6 0x12bc06680030e961d246b38d71059e01ac92a86d10c2a18a46ba922f0683068c02d90651abd0cfe90591dd1b7103360018a1105e21d2c3a4874d0f1603346b58def00de05a4012833f0ce6469c6f3433f87b203363c582f1134e0cfc8e480cd13590cfe4d3800305e21d2c3a4874d067e0d04039865108fa35bc012816886830cfc3c58d79134e0bc4066800314220bc40288d6f1aee358c6b88a9b00d61284038919523be47f469d8d611a6e016c6b981e3048602d43b390e70d522b9a19fc78b1af2269c00182f100a21d2c3a4874d15be171428f8ae308aa01cc23c847d08fe009c01283e307da43046b68d771ac645e401984a5085620844118829114e22a443188190efe1f3420384050512000c50885e100a244846b281e722924674009825104860d0419f84e322ed2b8e4d3874b05e22b7c2e2851f0f1635e486e84210f06000c0288d771ac635c454d861d07d246542158d611052078c12188630f9a08b256fc6fb0f161c0c21086451af2269c00182f100a21d2c3a4805b15be1154039847d004a0f8c8608d771ae645e42528767084a275c41288a30f3a028c05a90eb1a6d2b7e3c589a705e203341789265153503363a987510e961d340664a9b800647024d3c00314220bc44d391c915be2a6c6d54adf8f1647244d6874b0e9a02b41788169004608dc38186fb084218ec0548b5a935b000c50882f11aee44bc8d849a7800612b40568a1105e21d2c3a4874d134e36ac4d6816900460a2454dcd590ce644bc2558df4935b12ac6b749a785e244bc001805b0f1635e486e849b015a000c50887490e9a35dc6b18d71236201ac8ca91df0512358469b81e1016a490a4abcdc90c3a36824a7c2d91b41033603790ff02d2036405880c5019a067247ec4230fd3442c3c3478b895e48aa1ecc00305e21d2c3a4874d1ad636f40a0c06f228605a202dc1ab21ba35ca001d0e3000602f405d805b07b205043c58c310fd2374a3c5c06700b6000c04a814107b21e2c6f782f122a248dc8978de722ea20c44518825017644741f48deb1b06014421181250a4237a23c5c2f100b6000c897814101661d2c3a4874d070a2fec4a780b1095a1e2c70192028f170bc402d800307b202cc3a6874b129e02c425680bb1b1a381425584ad00b62e742608bf288b336a46f7874b0e061bec3a486451bca187466b414180b6000c05e83d901761d2c22c922d186237346eb8db900da374c88d87671b4643e46e7814115951166178805b000602d41ec80bb12ae2fac0a18459239235f46e292510ece12ac9278dc50e962e740928cbd0a42370a22cc003016a2b7c05d8beb07b2255c178805b01661d2c22c92670ece434a232c74b0e061bec210861d0c8a336c3b3926688b3016c1ec87030df612ac32291b30c3a1d2c3a48cd719b61aac26189ac87b3000c05982f1095e48ac916806d0161050600180bd04a211046ea4003a1c6000c0a0805b0e961d243a683d908b247b4232878b070a2fec5ff86b51c0a41946c687ad87ae2f5a3c5c00308b247b43a58749237e37ac3288db088b30f64001849b05e21e2c50491cf08b2379424e8de688b31d2424d86cd05e2473c02d874b0e9a0e1447e8bfb129e116405884d117cd1e2e001849b05e21d2c3d6878b240237ac8a08de48f171eb43c583d900b60bc43a5874d070a269c8328bd707ae49324d3c9a70e9a1d2c02d83d9070a1e2c6d982491529269e001878b231a09241ec83850e9a016c3a58a948f5b1e2c1ec800309360bc43a58749093a128c3d68deb1bce365c2e047ad8006128c24e814100b60e143d692211bf11eb613687530e961d3c3a68dfd21d60b146a4828f15f11e2e0a0800305e21e2c6e7913d093e459c6e9478b8006050424e84a31ba248846e943d98006050402d82f107b247b4232878b094a12848a587ac905f0f5c91847ad8e961d2489c478b8e9637bc6e48e0500e2446c8328db71b1a09241eb8aa488cb44fc6eb43d98006050417883c11b7a0f648d08455093e34bc6e243d98946366c9108dc48783126c8f84003a1c6000a0a6c4af0d99000e1ec814100b6019c17880510e961d2466f800323924774051879b11521eb43eb882f07822a6c571814d1bde37943288de7134e19cc8678465001e004423f814b04e605ac145828f1a86031c045414da49e477466f80670e961d243a6838517f6253c0a7814d001a03540b5827105160a3c14691850f16380c33991f922a92b8e54d83c119be019c02883d90282000c8e491dd01461e6c454882f0f32229c3c9805b0e961d245718def22ea379c03990eb095247946a14ae395360f0466f806700a20f640a0800323924774051879d114620943cd88a9105e1f5c3d6805b05e21d2c3a4874d070a2fec5ff894f029e0534007800d01aa05ac138828b051e0a34571878b1c061acc868842b0a3e17123c5cd5d1a9a367c025878a95c71d343a5805b070a253c5ff8067015212b425490d122561d9c0428d5d0096367a54dc3c119be019c02883d90282000c8e491dd01461e6445387e700b6372454d8dbd23ba1d2c3a48dbb07a6097c6278c550d560bca54dc003239236f402d88ab86a20f0e5c092308783337c033805107b2050400191c923ba028c3cd88a90fae1eb43a483c1115612bc3688a090c2a18a46f283c31bd922ae02d806705e21d2c3a4874d070a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f42410c11107851fbe0d38067028a07343e088930f3e48cc05146c780a6069c03387530ea21d3c3a4874d058a0664370838503ce1fbc36388211a720a3c05c8afb04e2117c882482190420e143a9875103321d341eb8a1f02363542410c0030e9a346c8fa8d168fdf0e143a68d7f1a8205bc5148a1f076e044450a46e1834e019c3a587491b7234fc6be816f01720f5c0e68a3714621f0422f8b2489c71e7c05142f180a6016c90a81a700ce1d243a6845908fa1b841c287cd09c615b46c483d7017e2f7c22f80a30f3e224c409922506760bc23e6cdd30f5b15b427146e180ea428c271c12700b911f63a987510e9e1d34162819908fa0e1427186c70ada36248fa8d488d8f1d2c3a68bd715f20f5c1478d3889c71d2c3a68d7f1a82374c0b7856d144511f63a58db91a7e35f46e2816f07ae15b4518445980061d2c3a68d211a46346c83183850f5905a632086c6828715b409c805d8e0e1bec1b083c280b71d243a6805b0156067c0a18d6b1ae2358c035805305b21e2c8e08d77232a477c14284a11ac234dc145803702d2017405b81af1abd05a60018d19090211246b6414382d2000c6938443028505a60a1800302d2110c69543d98ce6471a0b4c78b0286016c0d781bd0886000c3a987511a62418c6968d1b1c0634848ef819914a6345a0a1c05b02d2379c6d480af0dc237bc6f2861d0df61c0c32287530ea21d2c0d787ef1b0615b422c86731b7a050c8ef816f033229420b4c05b02d202bc3708e0122f61bec38186450ea61d443a581af037a37f43b390fb19b60e140a28dc114c6477c0cc41698df6016c05786e10e06191438381bd08fa11440938361078615b46d98ddd06760f6202dc05b00e21f1427180031a4e016c3a6874900e20a243d0816889c7016c03884e30f8b034425580b087b315b4702918707b1138e02d807109c61e860688783895a02c2271c78b0e9a016c3a48071051205a423ec6fb0e061914001874b1a3e34c46949063219234b20b4c0230e0e1bec382812706c2045c094853480bb458403f405b8e061bec3a4874d02d2016c8e081a71bbe379c6d48dbd1bde459c33986451bca116430e81471815016e23e8d6b00ba016a23ecddf00bb459c02e44658006110c69343eb942a0edc50f43d98ec62f120b4c1690f16470423283eb08860f621f5c3d902421bec381864507b203243a987510e921d341f58de71b5237946f787a10c3a19cc6058145220229821f5c6fb0e0619143a5874d070a0fac6d78df51c0243ec30e87671bfa17145ee83b702222e1a1f5c3850df61c0c322874b0e921d341f585c108a211f43398c0b230e36b430b8db488fb1bec38186450e961d243a68db71bf6381c30d8bf9181611742638be887d70e143a4874d07d619cc60a876724790fae37d87030c8a37ec702856d08a20faa23cc673181911963c5816907b212b4255845108ca379c6fe8e01070a1d9c87d446588ca37ac70283850ce648f2232c6fb0e0619142b6924f07d611643398dee87d71d2c3a683851c062fe46db861b1c0d0f66001874b0e061bec3a4874d1a3e349c6958d31070a19cc5fd906322ce191491c8d28868315b4001874b0e9a497c69342f1824e37720b4c0031a4204846e0878b1b9212846d08053000634840648d6502d244843a987510e961c0c37d8d7d05e20d0405180b71a7e01b401e8451088618f48c3919f1b8a17042639101010d0d066e484a11b42014c3a5879d114620941a091670b8a36fc28f83e912ae10aa1a0cdc9094236846de8dc50ada11946aa42f19b921c0c37d8d59095a12ac4ab8dc50c8a467a0b4c16905aa0b4c6d44169929e36f2066cdaf0676376a02ec4bb0dc1000e871800300ba4752048c49b093a28246f2405d819a000c178874b068201748e4833f239e02440d1805b0966170486e85d71abd02463a4874b0ca201cc00182f10e9a02440b48d6e8123000c02890dd1ace44846bb80bd094a028c3cc88a70f0e12a48ad83ed1b1501763a4874b06821944066800305e201441ec8091013e016c25985c522b6147c1f183ed21ba35b46b38d6f1ac600cc12488fd00b90f663a4874b0682194400183d921ba35ba1ecc0cd06821d243a5807305e21d341ec816982d200948d343d9a42a0f6422a800300a235dc6b38d6322f2129405e8249248e1df4004822c87b31d243a5865100060bc402884b523de456c01283ed218235b46b38d6f1ac6359401980bd049201743c388a70f8a452430a861b0d8e1b7c6ba434187b211e41a083d9019a35e486e800305e235dc54d8d671ae235bc6b1806b09420fac8b3805a87d702f402880a30f32229c3c38249017a000c1f580d7222e353a1f5c0710006014491380591ac200ac01981eb00520fac6b6434187b20d0423cd1c921ba2a6a22dc3d703910d061ec80cd1af2437421086fb0e0619143c180030e9635dc6b88d630682187403580031ace092405e845b1ae61d9c56e43d980060bc43a5874d095e0f6423e8a091ade01bc87f81690162036423c447d819a12bc1ec847d00de0bc487f874b0e9a05a406c82f1016211e63a9875108f111f690a800305e21d2c6b88d6f1ac6450400182f123e235940f3806b1ace092405e80510e92016c6b990d7014648fc90b43d9895e0bc43a987510e961d341ec806f21fe05a406c80b108f3033c063819c87b3) (ReplayFast.packedGroup 6 0xba68e480031a6229d469040cd80b6472489080030e961bec3a48705019a349c6f38dbd1bd6127c2b6878b1bde19cc4d484651bca45d441888a3104a04a46f485350a4232e2066c05b2392000c3a680cd1a56361c6fe8dc1070a1e2c700876717ca0f540938dda819b016c8e4878b05e20ba47028dc506a20332174d1c905d20bc61e08d891b8a37741c283d505e10f062b683c1070a380c1788d8d07aa37821e0c74b1b9235f46dd876707aa3152174c56d115509c6882827680bb12e4504405b80b601740a6c0030242346202dc05d1ac6014c6b8806b00b635ac90a8d67100a1d243a68d5f03460f5c05f82e9029a47046bb80710942028c3cc88a70fce09c486d91f705161aa414381e121cd053605f8d6b07ae358c0298805029a127422f8d6f105e09c419b908922cd053603583c10da605321e0c0bf0346014c051879f1126204c3cc88a70fce0f5c3a4874d23ee449c14583c121da35921e0c24b1aea20143a6826f077e2f84114866517b90ba602d805d1ad6358c90a8d671abe02fc6b8806b0346014c6b990d701461e6445387e70006346413891f70da605346bb84510daa35d20a6c749029909c6001906f1a31017602e8271050b000c0908d2684e3017402d8de70006349c6c1827108a237bc6e687030df61d3c376863d1bda1b541f0912c84e337346c180bf034236a4166805300ce09c46ec83dd048e0a146f584bb05d2028c24e8de50782079c8e68d8e878302fc029923522cd0ba625d80bf059a1d243cc88a70fce4812142c0670e961d243a6849f0ada436c4b78bd7189e0a2c13782851b790b960de85c084e3000c0938d2680bb1d2c138906500b905a65f08c7b07762e7a0a1cb8b076a2f32066c7490e9a0e141ec405d84e205a402d80030e0e1bec02e8d2b1ba238046fe876702720d846ed80cd07a62e8a02ec27102d2016c00187070df6050c174805d1a5a36cc09c83611bba0f4c19d882080bb15b4091805c8287000c69881431c0909c60b4805b242a0b941388daf1ba2361c02983d7017e1b1c0de8dfc84e30b940de805b000609c43e68d2285e31d2c3a4874d17ae2f7c2b686731c090b9602d8169242a069c03380030e960bc46958daf1ba238046c3805307ae02fc17286c71bfa0f0403a84ad0b821e6c3e088930f3e468c05146c79b0e38040d380670e961d348f68767014631545f28799028a229c3dd81c885cb37446c383d7000634ac6e082e5070a01b4060878306810bc602d816905e21b1c13887ad0fde0f4c6c08003024e346a3f7d1670fdd20863b18ba28fdf36346bd87030df619144108d848f5b48540d380670e960f5c05f87ad1b6e463c25685c10f361f04449879f0146459c8a647ad817e0f5c0d380670e96014c3d684a101461e6445387bb095a1e6c2e047ad80a602fc1eb81a700ce1d2c25685c10f361f04449879f01461274925479b8b8e073a138c1690f361eb43f782708f5b1eb46c447ef8fde1eb41eb84430e061bec3228df7104318743b18c708fdf1eb4702479b80061d2c6988d1b20c634b41eb86e18ece3152363d2150006348c6d18dd70f5a374c1e086e10886373c30e9147229e1b1a370c0710e921d340f081e3050e0aa46c946c78006348c0298231067626b21e0c0710ea61d3c3a4874d221e0a12178c05b02d20f0417887c90d8e01b406087828d8f016c0b4875307821d443a7874d058a0664370879b05e2016c90a874b095a17042e285c70d8d1b8690a8da11afa34fc02983d702de1b843ecc76d14791f2600187490e9a34c46908d1b0ce60e1492443c19b7229d46eb416980b61d4c3a787490e9a05a40388285051207ac16483c1018646bc0d783c180b61d240b480710e9a0a240f581e10e061bec1e080af0da21b343ec87c90006347c68d91831a3a014c1eb92348fb3000c38186fb0f92348a1e0c74f0ea61d24038874d050a0a240f582c905160f0490a81a700ce1fbc3ec80031a3e346c8c18d1d00a60f5c86d47ef8006348c3ecc0c1235d05a602d81690fb236bc0d78dc103ce014c6e88749015e1b343688d8707ae02fc91a8665049637fa3ecc169035e05a40de82f08f93199422186408f3735ec8fa8d3c85e3016c22c82f104e31eb46d9416980b6000c38386fb0e9a09c46958dd11b820e140b4813906c2376c06683d316f505a66e08385000634ac6e8874b1b0e0f5c1a084bb0b821c0c37d874908861144269816886831d2c3a68bd717ca1d446fe85a70b462f545ec85510bb50b966e08dd10ea61d3c3a691fa84e309c417281210e96419400183411a590ba60018d230286374a172c74b20ca37142b6805d000645fa138c4af00b648540d380670e961d243a682711b42368c6bd838507ae02fc4a48bdf17ae117c2b680a31b661e642e088a70b8e2a62138c05b095e4854033874b0e9a014c17885c10b8a171c36380c70fde0e140f38a1111fa20844a78a150f36269c17282e904e21f6445187c9247608aa50ac49d2499253e3a4874d07ae253a47ec0030e961d243a68d1b07ae2f7c47e8bd69423016c02982f1095e1d2c2e285c10fde0e140018d231afe20844d383d5135b049c6e549a78e921d344a7479b83ce0e1402981a700ce028c3cd88a90fae09c44abc28b22b11fbe3a584af0b82171c2e292150e921d346dc8d7d07ae02fc41087ef129f2f7c47ec45d098e)) (q (ReplayFast.packedGroup 6 0x23f628180ee915b41a410d4887a326221a455c77f0fe122a62558434914f125c04442c3895a10d215fc2c30eb60afa452c21b03de1a32451c1c911431efc8c99218913f0e0c1e4489380f6224c3cb489ba32648a244cc0c70109225e063849301110f861f086e087e31a5c162418d831606343af43ef87e20fbc38746f7857a1bda44ac7fd0fe1224e8c98058911b43a43c79228910f02f49144883a29e1092440c05321cd1ab602986ac90ff02dc8b1477d80aa1df243cc0fd20d521d60348d6890df0b3c8fb486d80d645d22d7c4a70b5d219e03291708d8b0194362486585a645ba3a3c7110e8d0166028805880bf014402f414980ce0522115c053045501fe032807e84e701a4139414b80ce052a0a7c067029d109e02a8426884b0154212407b80ca01ea211c055084510ae02a842a88530154214423180a608c2116c053045908be029822e88c701ac231407d80ca01f213bc06904ed119e035846684eb01a413a445f8e22117a431c8a5113d2006452880090c3229443647a991461ea242dc8a71b3920b6453888c902f229c416480f902e203a3fdc8170ff51f9640b87e48f73205c3dc485390ce2192424c86710b520f643388489077219c41e47b790ce1eda41ac899110d20c644c8878905f226441d4825913221ba3bfc8ad0efd20864568882903f22b443a4815902a225a40dc8151101204e40a881e900b218c44a47ef90c621fa3f3c89310c11f8644988528f83224c3e040139152004a3ebc8a910351f0e45487c28deb228437a477f91361bd2009c77f00251b8605d80510dc1118602984608d8f068436347cd8e5642f23e4c3a1215d1eb63889076854f01c4153447580e611d2046c06d0119022603680888c1b1c4c30643318e2e0cc2199c717066511de039847688f701cc23d46898e921a22144c07105110a060388280850701c414147ab80e2416a143c071050d0e663a683988e7f1c4439f45178e2a145a2c1c74b0b051a363a4868c8b0b1d2c2c245878e96161a2c0c74b0b01021e0368086810b01b4042408b80da022a305c7130c15184e38986128c1f1c4c30746118e26184228ec7150a39146638a85188a2b1c5428a451b8e2a146a345c7490d151a3e3a4868e8d0f1d24343432f8e2e0cba19ac71706690cb638b832c8e831c443a047458e221d123a1c7110e850e7e3a6839e87371d341cd43978e9a0e5a3cfc06f20a1058e037816282c301bc0b0416780de059a2c4c74b0b110ba622a82e88f3b1ca484d479b8e2e42023ccc0031a591e2e0018d2a8e0f000c69447058006349237bc2bb0ebd1b868c580588d8f019c06a816d02911aa62f880288c7b1a543af45d9853a11f63fb847991321f82232c4970bb1065634f875e832706543ae819288bf154c395873e88b30b3c05f83d705d90f0e89a87d6878317042e184f10b0d0d06123824d1ce50cfe40a883485d31d348888042850b229c3d54043a1ba010a0a6c0230469028e03280b9052600dc03d405d80de06e43d0405b81b200a2021c05b2392010c6b891c100ba35bc24e83e9050a05348e491211ad6357c0d1805d1ade01546b282d51ace02fc051879d114620941eb82e903d23642174cd6700ba35bc02a91c91aca44843a9874f1ac20b041468a6d2352095c3148d74850b010c02d91c90f164702021c2e9050a010a174c04302420ba41c2833f0086016c8e480030ea61d2c3a7874d1a460d0454a8bd705c20f4c57c8d2518da0b021a0c00320e90cfe021878b05d204840018d2b14ea34c2174c04300b6472400181211a4103360d780b08123009c20f404380b6472489080cd0086379c6de80911bde19cc6f78dcd0006349c38186fb0e9e1d2422884430dda37b431d8de50daa341a048cdcd1b0602fc0d091c9067e1d2402e80911bca01541f480a30f3a228c41284af23e61b42172ccd30ede3122021c0cd00b647243a787490e9a010c6e88d871b820f5c1c28be517be0d041728e010d561acc5f08bdd0cca1bb2172c74909760f0c3664043819a016c174844300b6033417483c105ca0e14021845900da0ba41c28043019647243a987510e061bec3a7870508920ff4228863b08be0b04880915c88bf07a411c8109005111668e4847d095a1d4c8e4874f058a0e1437b87030df61d243a684490786114431d860b07b211e43a9874f058a1d346eb8d8d22fa44da1ecc1e9043d0b968e4833f1b92110c8e48db91afa0f5c1ec8dc5095a02fc25081a722421d2c6df805501461e6445387bb0f360b921ecc74b0ada1b821e0c05b019a0ba43a484af0d9a0f0c1e040438ea21d2c3a787490e9a00fc01e91230086354424c8a23144e117451043c38e96134c17243c18e9212bc36686d3019601740d391c9067e448423e807500da02c408683c30ada356c6c48df7240e0f5c05f805512ae449a174d1c900061d2c3a4874d1a42348c68d8459070a1f241eb84bb17be2f5c366845d09922f42066c05b2392000c37b87030df61d3c3a4878b019a349c6f38dbd1bde19cc22182f11bca1bac31d8ded046e185c0f484491b2a18346f185f919f503363c5805b2392000c37b87030df61d3c3a680cd1a563704700838508860bc46fa86eb0c7637fc11b861703d211246cc860d1be217e460340cd8f16033402d87030df60ba422182f10dd618ec11b801f037a1e82178c0c905fd) (ReplayFast.packedGroup 6 0xd244b5896501ce13842408508876301b40378ec5015602940ef89731ed205cc792811f020237f44b540e988063794055806d00de237408f8125134a0f2407488c3028a37aa074c9a5003a02ac46e812b024a04a408f81170a9a154429384031bca01cc036806300de22946ef88bd116224ec49b8145038e0ec41d98dff1e363ae47b68f711c4e0ddc074849f016a447a6efcde5015623741e4812b024a100c4618ddf0b51269600e80ab11ba045c2a88df513492376055801d022e37d446e896e9bd337a479a81711db525be3ba896e99af201c3ff48dd8156007408b8df91aba100c6f2806d00de0f241a488bd126e05144a383b51e4a3b140b98f6902463e0c1bb88dc86930d24459c3af0b530eec4c443499186051438d830700e601b4031807100de335c1c48f251efa3b14404880d006a05cc40088490eea3da41a4896b1166048416984e11c5a15c44c480b52432127c2d490d49bd737ac7b44dff80da01bc7b38ec302e63c8a6fec06d00de138429f85071ede05cc7664df981560f446fc49a58ee626926fcc119023a100c6fc8dfb8eea24da6fccdf911871dd44614df99bbe245a6fbcf891f5205bc7874df580e601bc27885868d8b00b490c91290d89100e49f84029bdb25ac29f8972927f1dd448bc76913112446488893706e6245a488c36d06d2247a452c973075e24fa201c01d015624446f68de5022e100c3ad83ab07520f24452491180da01bc091811d03252296039806d002a01c46f78943130a244449683af06ca4064783826f0522277c4528fc6880700740558ded022e3794201812303b237bc6f8c98510cf1dec4de4403803a02ac6f68117215a05ac036806f0326066407380f9023a046c2ce85911bde264c4d88943133a24b4201836711e9100e270807300da01c48e987f9107a1424200840313961aa44ef845d1e1239fc80e826f10cd37be39587429bdb01b4037811f024a064a6f2cde5129937ae79281731d8937a60b6816f1d51379e0b88ee09bcb1dbc4b04de18e5615543a14ddf80da0db46f08ddf1bc73c1c0b78fa49bc301bc7c18ddf875e37761db89609bb707c411b4dd9809202226ebd189070d07de0fb81f90e1d375638781f9210d374e6be83ab010d37462e180a709b5373e25083e90c3a10aa6e6c61d0851372e23b8c110b1e275a6e4c2d90356455a6e3c0fd0669371606282a30111370e0db839502c1370637582f89b7f0a846dec1eb050136ee6dd8e77049a3fba6ddc261048e097c7304db99b6e36e43b5876f18f136e668a877918f936de3b887690eea31ea6dac4f11a9936ce2f086009b6315b423148fd807623f26d7c5030a811e9e28192190f4e03ba24bc49701121a7426d4dad87ce004c3c44dab809e00a26d1c1e505222d2a1e1c2cb05da0f0c5a54da18596079414682729b3f129430b84249b3b06d406f81169b370e541404d998e5a0dec3a142b98572365e06280889b2b1674041819c9b270dfc1974d918bbe17f26c7c4df0a72141a40fc81f10d136362b385970bb5362e1bf8d8981f20cba6c3c5930a29361639686690e81275e278858293a703640b049b993ae1dac3b689d309a626e2401c4ed1005360e27685149b0315646b64d7f8d221d7a6bec0c7011135ee39f86fd0c1935e63fd831e9aeb1c2c308482f905e12126b9c6690c1535b62c684ed0a2d35ae18590869087210c43585fb0dde14121c5c3b5071535a610a83329acf19ac3054d6182b6066a6afc4eb0a31357627585169ab720843ee4d59a156474a6aac27d0739354635586769a9f16446a6c15b0b05352e20b908e9a9317ac0144d478bd617a40144d4587461d7a6a1c1db03a602c26a0c0eb02f134fe3f2829c9a7b09f43444d3b84fa0e5a1c6c305071934e62ae90969a6f01ac03284849a6301ac0348d2c9a5f019c03281c702ed34b62f086789a5713842ba4d29872a46f2693c0531052454c8749157001208b2692c06b0942216a691c06d018602c2690c0170435347e0248086878b0e141e243298652012c1104d1d87d2346e21287e900b134660d980cf0f05345e0b9807a9a0f00cc05e826300b133ee2f6868699bf02e4240803900fd33762cb819c99b300cc21287e92431335e7c38f5902e23c3265ecf190c3a3c4265cc03d010d313e37184af0d9531260da80df02c130c635184988f3f15ec3cf4a2180f628840e546e187ae068c3704c1589e2162c2d88580981b045c293813c941303640d6817b02c11aa63498a088c6b17cc35446318c6218d438743f78b361d7a1fac3f707ea1c3a605c06905aa441a603c3a9065909c603482d5070a09c25ffd0f504592fee018805e914f0ae44534bf990ae15ba5f9c0d105ed2fae241883b0ff12fa6016886697cf06ec0584bdfa4322e76894807c970300b490c4b5b8d2a1a32592c5e70c152b761e683cf074a2b7257dc0d105f52be6374875e95c715ac0a74adf870a069c0a44add8622421a54dc1bf20f12a6636786cd152b17b43464a758a9213ac4014a6187ca108a361c6c30161294e0df87a094a3035c08b4a278d761dac35f4a23837646ba510c7950f7928560088424942312ec3674a098bce1a323cbc7a90f2d26b6348868c93530c141c349a7a4120722372c6e50ebd12560c7875e8323031c0c88495010d255e388875e929f0b3430c86d5211608b24a4c85b2205))) (q (q (ReplayFast.packedGroup 6 0x1ac034898b1a62354448986a11399262e47286d7110a21843b589130d4227342f0871b11ed1b5e035806500d21b5c33b89039206222236bc06500d2262c36b829a931701ac03289638fc6240e41d848491cb01ac03489630d261a8434c869f131e264448188e51aa22652472c06500d2222c3f2829b05c623924b1c96300ca01a44c586a30d361a5448289c7138634fc14d82e311d134fe03580690fba20846a889cc92c7019403489632276450434d869513b6243469882071a7e222a8a0d13b00ca01a44c889030d22081c4c7913f853a356c698513b8d3a1a8c4c8496392c644ec34b86a3131e34c42f0888510c21c6c472496380d20194103829d0fba2084698877912c544ee4818695121634c42f0888510c2235438dc2050e35258e4bd869512c523ee47d913b125524a608c85da9243152428a48fb8d2224a434c89231a62222441d806b00ca1a6c49084870d3a23ec034888b0fca44fc2fc829ca27f1a7447d869912461a444948d31110a21842f085fd0402236289ec6ff0e7d44ee3b5892ea2730e841cb48b18c9a22c23e8c64d040209ac6c8886b0fa144de01180170441439e06290e6a26b179c349860ca26702f43be46e1805e1b82897c30b07420e62896c3e5084d44ae528813ca253031c0455123851a116268dc4b50d061b2a3becd1b0ef9448625d81bf0b813cc60f38f30a23b012c082511b880236ca87cc0eb0802355a6f3d0f91bce3dba7b8c5930a2d224e016889281cb03947b85117818241e265cc0c1197144460f5821ea21f13b42c1510d8372274a6bac6831b95283e0f88282912702d44494a058bf2101a4ffc3a71ae927e61bf874093df27bc4fc89ff040a28124fcc1ff0402283a4f7c9ef13f2081c4f850d18b2e0eac868510783d208e2882c27d0581414630e9050a20716740ce50eb82e643aa3c5c4e10a09078e0f1878aa20315f40b1438f8baa170a153c38f054d43fe10d8610a1f701940358ef6a1f305cc0b68ecca1eb123c04350eb852601ea077c4fd01dd439e15b82f6a1c700d40b880ee8f2f00d405b8796a1bf0a4c03f50dd8f0e016286dc1e71101435e1698da2a1a70b4c8b450d18d3a1d7a831c3c91d0d1e2e11f906285d30ba43c550cf8bca183273bce771cc121fe033887e9ed742dc19246438c861bf431f479782e61e5a76ed0cf1ed605c476e50cf82e605b476450cd8a3e170a713c3a5079938761f484629c3708148e14e0d9c163874704816f1c35382e7058e0d02e2389a705c17302da382a3cbc07d0f2e03ba864c69b0d2211da68dc011000a346a840c3a5210142f634c860aa15f00cc90c90a3880e426e3eb8788a11f177c2fd508b8d421d7a825c37d0e8533661f28cd89af335e46c85047860608142ef8d910e4a43ba822c37f0441403e3968742a00f411480690070c2e403a822d04b208a1864823504b8c36187482550898e5a1d0273bc23f1ced36561d58d94a10316440ad8196a0ef186c70f50758496390a837c3a10ebd38e671b824b1c713e4e12882631f2538867a88e2104a23d12835c24904863efa6bac6a1042a35d419650698bca1902813c249204d418e16688808efb1df4116505d85120a0c188905b87460e62828c2db045940762cd85149fe317b43474fa39f4609247cd4fc189223e1e1f684749efb0b4405c91569ee315ec85f4f69a17608d27b2c3a520b93d662b6814e9e6b06ac16e91ea9e6715f46494f3185a608c2792c4b50cfe0fec23b4f23906a2162790c237003e02c242ac85502ed22a645484529e3706c492c4f0f8eb61d640cc8197008a0222330c5e50cc13c262418f01907621c276dc3ab0d46020c1624ed7881e106c0144ec584020b8414f4eb98ab635b254ac07300e22a52716cfe71ff219cc8004e0793aa193c47a4e058bc217f46bccd7910e5380e2b490709c031ca433387409bff01b403886a1042a0b1a6fec5610e8537ee20b845297ff2ffc02c4df98ce63fc26f6c0ad00e601c437e872918291986330860a9bd71ca43a04de9803e08d26f2c5690e85378e05680ab00e601bc37f85c30b11377e2a78dee9a3b159c3a149b5828a26d260ac68d0d1e1a4436749a59e663c8c0b78ea692e707040ba496f8bfa25ae41287f692cb0c0c190493b8b26151c6ae49259e5a05bc74f491185220a3478048dd9dca0a3c7e048bd917a07fc10388ea917b236c1008924917717842fe48a580e2229445d816f02e23cc245dc8a500da01c4751816d1dad22de22e86748e37194c2fe43b380e601bc2c683b288071fec42543b389da161a074c71b01d2100c6f2801d0156045c052806d00e20f2445e830711ba0d8c09583b3119e1cac1bf88b5117624441a287ff216e0c7c0fd820503fe231c45b82bf05fe245e334873e92231c8446946238c461c3a46ecde1118726143b789ec917b00740558117117a250c2aa8def0767048c08e83b2916701b40378f631e3e05cc75e48b184023642452c06d00e201bc75f8f6502e63c82074c0e90e3737944598947076a24da1a4c49d1a3903a66fd8403118602ac1e480e90806379400e8117014a01cc036806f069225bc2788c150b1216340ef85270766047438d8de306da245a38dc06f1f123e0c1b68dec876701b403783b19bd237aa1a4c71b060e01cc036806f028a3b147c3838910122004422834506da24441d885930b2a) (ReplayFast.packedGroup 6 0x37fe0578dfe9dc7006c1104e73827e34aa735c59512ad392e2a7872b0a6937fe14480271821378e20a86609bb306d406f81628a0f1bcc2834dd38e56154c29a4dd181a20bfa6e6c7290c753726388874d0e1e416c39683ce951737241b88365151537265568367173d36d61b88365151d13d627a870e9b1b1384695909f0a09362e3b48a3c9b1336243b7877b19d53626635876d18ad34de3b787751831302e6058d370ede2db21c6c38d2156470a619cd89186e1dac6194d898ede1de46594d799af232b63b7877b195935e6616876d186d19ee2f186b30cf533de6bc87790ef633da6bccd790eda1dac62e4d7998f61ddc6304d77988e35d63b68c3a98ef34dc5b6876f16892da63bc877b16d1316e5a2877716992d865b08c72976b316c3b78bb498b731dc62d4d718b061be43a58d449adf0d944b24c778eda31da6b2c41d042e18425bbcb770ed61de45a84b7796ee1dbc5a64d63980a1dbc5ec4cf799ee1dbc62e4d5181d6142c85281749a9b071c0ba4d3f8ed230d269bc77b0eda2d4268bc1f10511303628383630de60c82605cb4f14431da45a84a0f8c9235e24f2c0b7144127860de8c0c93b7069c6054271834e09c24e1c4b51ae926be05f90ea92233e4c7d148dd922223724d5c0651ef9266e0298dc8933302ec0e54995895a37421e2c2d50789253e125894e931f01b488b498b8d2e44124b1c0d521c5243601b90de91f7093483548e583523d6224bc0c7092d23560ec8d8c914f12946e64875806a345a437c2d510e921b605f886e906f127443645af835616ba3cfc1b922011d561d48d888e9f1cac6f146e78752362a372c6491b211b860df83ce8daf031c6e946778b2236d2322c0c7114d18fe03387490e9601ac6b886511ade01a46b291c91ac647bc6bb87030df619122abc74b0e9a059c012874902ca02bc60881b70085146e185913881cb06e40724485874e37fa15cc1b90f3d0646022819083f3155c4f0408b81161a4436b8693138e23ec472806500d601a434b89631219022e36b88fb00ce01ac0328069057218fc04581f91e2a3bfc76584850a3624344c7880b0ae625641ca8f0d0eca27a228dc06500d623943508676890b022c0fc806500d61a7434c88fb090a087477444858d321a7446a41f9811623ec36b82b911ca11fc3ac86e1090a24344c787b5101615cc4ac851b119a07e448286798952495a28dc06700ca05e407580e7133612a492b847709da0fb428d41f980ce01945078679096a12c414190ed004e07e423d815b0b063af47688ec90dfe191233cd25708ee009c1fc8d4d050d1216242808b00ca01a447d86d70dc21a6410e88d51dc5121647d86d70dc218fc472847f0eb61d643aa874f00d601940348a0f0db61b94254848508ee20dc1f98643104226e42f186788dbb18743be408b91f61b5c15c898b018e18fc36e88e508fe1d64033806b1bb2022c04480450dce24344c7880b10b215cc4ac8995135e15d469584dd0a36266a373c8e50d3211fc0448047007a022c0b5808f0002025c033806b00d234dc8108f7f1f7a39ac0be86e71f3a01643c687c10b96072a4cac15b0b09262e47d86d7018e239423f86e10112006c485c4a908ed24163ad87591207056c2c1870d210d23564f286e7840a07fc48246e18c7e1b76472806b00ca1a8434e8677938e240c698463f91ca01ac032806913b6242c34c8963138515ce03380690719155e05483e18506009c23b42b98dae23ec472875900ce01ac03280690b3e0ae44ed890b0d32270c103829d0fba1f8c84e883b0ae6121c4d583ff08022664276898a857323ec36b859f11ca155c33b8699132a18fc10e806b00d2019477f869911ca167c2ab847f1f7a0f8437382b9204600f4735825d13c90f86034806b1f7a019477f869911ca167c2ab847f202e0f840608e6b04aa27921f0c06500d201ac77f80671efe000404b808b011205ac0be803d1f3a39ac12a83e08c7f265447d86d70cee1a64472859f0aae01ac0328a0f0c7e0a0c876801903d61b7437380c51e2e43ec774824513c91b7634c806b00ca1b7487d8d511dd11b7634c88e508fe019c03580c1011a23540c083950dc118fe47d88e50dae167c2ab8a0f132a19dc34c8d3f0c7e0874725463f80ce01940358ecb0372283c87d86e70dba3c5c78c82830c3207e44dc9259096e18fa725c06500d63ba487d86991aa33c0c11f89e49a7f239469bc47f13c3022400c828291ab3de47b989e113c91b860b5806b00ca01a40be86e113c223a446a913f13cb23a410388d493c3278472582491f85278611f82431ce51b867d990031e923fb47cc8e5d04aa1b824cac8fb0dae23942cf855708fe019c0328069096611dc92b8027003615f41418d7d1d7d191630e8645137119de472859f0aae11fc48686770d49263e032806908f20a740ff88f08cef01ac0328069131e279469b8837107e20843f286770cf20a7435385dd0bc607ec4dc87290cbe1cfc30784390c75263e3b489e88aaf1d64033806b00ca1a8434e89c71a62222441d8849090e15cc1ff8401135e266c27685150aae15744dd877313c9242e4ed869d12151b5e47d898f0dae1dac4f0498f8d261a5c47d8995107e1f943b5898e932b23ec69b88e493231dac3bc8986931f01940348913139a081c14e4963840e258c14e498b8abe145236bc8e50dae)) (q (ReplayFast.packedGroup 6 0x1416331848786fa1d021f0c4f10a690f1e1818365063d0e462008079090d089e1f08579044e0e44523876f14590e461e38d13044e20bc282876f07c215e41e3874d1eb235e458084a9183630bc2c5847700f2081c4ab802700360fe404682230b063bb41c887651dc9141611383c707c21414417857918fe32d458a8caf00f2081c41f48718ad2425a41fcfc31af212a423b802700360fe404682231c963bb47738ca30a42158c775482f96aa1dbc59f45058e6a3d62113c3e10af2089c282873794ce1dbc51b4505878e344c1e383e10af2089c41787370a0a20fa410c20708023c2488d450588aa240c282876f146a178410384010952446c23b8869004e006c1f6882104463f5c3b086748a0b240c7e18a6b14be28f4254820708021dec23b911b14ba009c00d83f907da21c41118e4b1faa3f5c41e8a4d09be14842824903947e1dbc515483f94161dbc50147378af21cda417ca130ede28322bcc591074a240a113c3c71a260f1c1138aab01d605ac22a8579105e2c2403c883f0ede2ed4632858b0802121a41fcd010802121c2c58bb49073162c4ab482f878e32146b88c8d1936162c41f45798e6a3d22113c3c71a26089a2bbc2291df90f7e5958cf31641089e67880eb07c23f0c1e384551aae20e4417876d162e1d742c585770af20e6c84383ad06021c04385831116e601e41ef8ce917761c845ba83210fee1fc441a87fd19e60d0c67282270cc619025bac36715992dce3b68c8916e62e945ba85e10e421fc43bf84df1ba6320258bc3c719e220bc41c84551aae03ac0b58b170ede308441fc20720420f1c3a6904d0952255c23b802700360fe408282230b063d041c887651e7520be41c8455078e0f846788d5701d63f0c41f875d0b1615dc2bc908706020c445d3807907be2f0c5f58321105e1fda5f5c36715ad2e9e6508c9119162e9c3fc883d1b1e374c641483f907211541e38cf11aae03ac0b59021107e2c5e03c83df15e7134c6c4483f9f8632846488207185212a43bd84771916009c00d83f91c9604141118c831e7a3d0429085631e7d20e622a83c707c233c40758d7110721d742c58579210e0c04188883f0eda2c645798b1706421fdc412911b040a29ba58bc36714dd20fe58f8af508022c5c1b38a7890730f1c67884551aae35c4075816b10721dbc5838401107d2c5e5f58320907f1dbc81083c70e9a2c34254895708ee006c1fc83ed020a160c7af83910eca3d5a41cd021078e35c4075816b1f861d345958b1f12ae1004587877b163612a423b801b07f20fb408285831c963d747af813f07222c5c2908f5707b63542243c0eb090e20e441f88450f7214246a084dd027e160a6b8cb130ede2bfa6abc7750ed2355c614807918d60f7e103840107bd355e3b49196997f14ec29f8cbe9a27242c532c02700362992679c5e30d6619d2678c4d318ed32660fc83a502b6066408c819a990f27bc88d4c85990e1db464d4c0d8ff60c8a5bacba70eda2e945ba8b10974f2c4c5d38b75840e0c0c1914b73990a1db464843e1878e12a41f04a6587f60fb487f45f5808e021a1e3c3a30e9a3df46b883c70bea255c2bc839b210e1c2c18b8311079e029c057847700360fb404382c71ae608822facf591efa3d246b885f491130d0c44a89648beb3c5c51090230e2617d4075883ba0d61cde3ba8d8a8beb1cdc826883b0ede31a420085f5040a2aba41dcd05080217d41028ae88e6f1dd43b48c2918d6100439b85f5a23621c443987fb107a17d41914737840a2ac22fac6f30a11120e063808687bf446c7808486878f0f1c7ac8711204635e21e3c2791efa35c41d1874d07be1c444ab90230aee15e480b8bb504da115463b8d891a5a222441d8483078e29743b78a32878f11541368d891a5a221442287f501d60f1c33187290f3a1d0429b8c0c878f03ac22a826d1b1234b444287f504f217d41e38737172e25941b38aa68e6f1dbc6b78bbe878f09e4188905d078e37222fac3fb0be9120e3bd876d1852100424143df87be1c4c8118f168df30d9c55743df9efa35c41ef84a908ee009400d83ed020a1be467f8d1316e6326453284010eda03ac6ab902319e11be63b9876919e634045ba8c9b14ce43e481143df84da3df46b884551e2e162c81186f90b0604fc5108737209a0f7c835ca6b0ede28ea1efc3df18d234b4200888b911220ec24143df81d61dbc6828d2d0802221444587f5108a1ee428481750de60f7c190504d984e1dbc65047378ed21dd45108c29147a31ac20080eb0bc234b44428861108a17ec39b850aa02f19a48269017054218341fd890aa09b4134012890aa09b179432e860d0c16085c1f6907f08ed408e2c58d44a04313e40af8582a02f1bb425486d09b9b198c6e650038e5e18ea7e1c3f3096211da6b8c59102b635c27bec3a30e9a163c7be4fbd98aa41346234a498a7629227d9c77b0eda261a6a2c74d1a893e8e2548c109f3b02bc1e7405b80e6145428b83ed00b53e661f68f938ac214527bec75f0e223dca7bccf790ede1da46294f7998aa1dd46714f73899a3c5a7accf590ede34fa7accc370eea32d267acf590ef21dd43bd8cf49eb33d643b9877118b93d6663c877718bd3d268c0876f236d3c5e78b8f198ee61dd43b48c609e2f3c5c3b7877b19f13c5e63e876d18bd288678b877514413c5e5bc876f169d) (q (ReplayFast.packedGroup 6 0x307c17284e108ba16e4188872d072214dc82545b98bc231dc17284690ede30ec5cb85a70e4d11a633b8c6080b71c4404083a50e9a1db43bd86010b361d7c2dc86a5032e31546148bb5161e11748588b51040e016c3e6836308d1016e3b6877b161e2d441038c551aee16ec2d0805b043a3f6a2dcc6010b360e943a685b88c031dec3b688631af222ac8588c5518522d445da8cf7161e100422e85e1040e18042a98b0910d122ae0cb8863874a1d342ce85b9915a33da0cbc5b9032d1c9e4318bf88cef334c58d85e1177e330c5b682070606139439388ab078d16e633b83a50e2213c40ad872b120a0c442c885b91bea339a431c3030e4e218a5a9c66708bd1e2e200878a947f28fc5764b2b8c8e37aa282c7290a092c86396837b0ec9154e3958553212d11a62a58b2b1aba0ffc0738468962f154c3a249178b462dd2456c69b12ad1616103829d08fa0c920cbc59102b60e94456870d1622421c00c81970b0a2c842e180a9011204640cc49058e9a375458845858b22056c64c8584915b16440ad83a51a9e161c5908b5290b30a743f2c7e510e5187e114861e885b10b41fe4847897a483a33acf230ce913ee01384fa9043081c248439188ba10043c58d8d108e04fc41a8391210d08661fa843481033c5c5da80810e9a0e9467b8b730b220b9458b8c1f08ba24145d28d7909c2086463b88ad027e415c42b88590ad21fd441a879d1042245c5df4c1f983e1dbc6454905920633da18bc365154d02065d28d79062e2c5c0408f170ef61db45da8cf7148e30a4482845d16ba35dc2dd85390b4215a48244a678c16013c10d43178eee1dcc3b690b1043234520fcc0f9066502061d2815b190a16440408b2114ce33cc38683170b0e12cc23b801b07da065c08c81f921fd299e5338c9a96bb19b422f431989e610bc1fe42198cd60e941858b5d0432308434c8319198235243064d518966495a6a4c157237134b622a8e729a2743cc4114ce9a13a15c210cc10304320cca51bc30303fe28da64dc15b074a3c5c2c8808119d20c443968b11193600640fc8197025e1d02682ced70c1533ce1e7839894cf19b478b49178606299c51b8ad0915b321434c8669122e22b43064ce98d3e0e9420a891683f30e94590874d03323c3c03680a9212a2b740fc83c099cf0f3c84a4ce5896611da040c15b0b2202042c24cc18d32359a18cc66b0d32326c48b831706323b5a651c5e50c1d32862199002868b0c0c1a248ad809e22b264ec4e10ae1065e0cb819b0186022264dcc85193a1832610c5eb0bd23082646c4110c2132261b98b90990f321c1b6836f14f9321e53d83771659321638585eb16212a3664186f9951a0d9437c4c8386e60dd41b48a86964302ac5904c8186e60dc45674b538966170a597cb53167e0db45974c7f98360e5a5aec06f003e2c425abcb5716ca16845ae4b578b4a168c5ab4c6996a20ddc5414c3987320e6c0388c1a985f01bc038839a98430e9460d802902ae2c4260dc317063200a2546ca8d17d70dc45d04bbb9f4612625d3c3ed08ed2e962cd83a50e261d343af869919ed2dd62d28c3896e71a644ab450d8dfe143439f4b5583fe0c7a48bc60b122e184a595c4eb0a961452590c1bf21292c6634f8de2962f1c4c34f8a2c8af341f410d43fb87f6182a040c5910af2326434f808088f70fb423d4085808a021258ac69d1a89089e4b58d9080b7016c1138b150cf216642548c1107f23e6258ac22709da163402d8b151f32242a58ac22700b612242c684ed1f2520863b78cf318b1016e02d88211e2d2c4e2d385a319812c461419086961342747de4b058e160e5a580c37306ea2ac2579c0e702f129ce3bd8a5a94cf2c6c0ff8ad08cbb1a642f2865d0c1529966148079161d11a62348db280b73dcc11384ed0b1a160c78b84a908ee009c00d855b00b5241634c890494bb081c1028a6c949b20144144a479aa6334a51bc367063d28b63a68f64945734143b78c68941719bc838490594ca3e8a113c4c9044d221605482f690c3030c0424227844e19e2410c4cd0cf1089e11383de8e6f0d8c70143df89a635e21c8c26d1a59089e113869b0d3a115448283df0e6e1a6c3ac8aab104221841c88c9b0ede308a430c6991a021db42698ce690431a7458443df88aa33c41ef886110422212445c66f1c052216113869915e5218611388610eda1dbc34d84d3183d218634d84d319161dec61443df844e1a7434d890519e20f7c430876d0ed21dbc34e8b0d0a162c12430c22719e21a7434d890507be2c3c34e877b0eea2c6c595850b8ace1e721efc6990d3a11545158a2d07be281c4308a0a87bf100434e845501d628dc3b483df1e1210042f0869d223617ec10286470a1622146798a728a171fd4422850b0a1214dc379907106c60c821efc88b07bd28de34e8a37161d28fe1028a78946f1a743bd84d3163528b634d869d16261db42698b1094571a6434e8b1f0eda134c58c486199e622144308c86920b1d6464c890494070c0c4558d6e92e70c0c392877e883b184c306841d1a911246181831e88d325ac1924081874a163c234815b0af2160c384870d193a0e6430884910332020478d49178e163272481c37d1b0920fe39589168fb31f6451941d78ede1dec52e40818102075c0cc482f8f6e25ca283c7f5108a141c19142278992089a3b2c6630e81) (ReplayFast.packedGroup 6 0x3b0e8a18ec302e23d9a8a4c69f0c2524862758920a28f1b0467d5145867644ea74ac0711d29450e0b98ec2a28305cc0b68ebca27f40cc30d8ff2a2770b641174b9b98e22f741dd8b9a8dbb129436e50a380660f9c24090a3227302d402c4ee78e4a08a47734f37819e176a797c5590e7d3c9e7938eac9e3f3c7c7504f2b9d623cac0b78f389e4f3cdc0b78f269db3129476c4f1f9e3e05bc7974ed987ca220a761ced902da3b0a2bcc0410af137a66f480b09df7092477d50f9806243e2899c2632451446e0189218839b073488bc7c10fd9443e016807aa20b3a442b68e8ea1ff15ac0b150fba4460bb287cc25500b143de128861b0ef943ae1f4849d08492e9e2548ba6a1c70c1c1c450df80d2019c75f504d8c0a41321e1c1e5051a0f0a859c027004a0c6c1f750b18082088410d90a58d42182a850c3ab0d2e03725a2c36b06ce2d1284fc5e50cbe18320f8c1f10469425625883f308694226693842520ff002c0088880a0d748343674ce587da3392526ca4d0d753d663498f58a0bb129c35f505781d62592048c04f0122088a826c04f0445412e2a5873e912b22541e34b178e562c5a824c897005203cc197502b87420cca811c37b21114086196875b0c19405e1bd8740a01704042af8518a00712cc23a4fdb809e362a7ebd0a10ae10d1639083449fab15b47bb4fcb859a44ca640cc811f960d9c1b88ba29f972d441b58b3a9f7b014488f4fa380e201b415f88d69c9700bc06a816d0176052c72592189f33128c5304f9381961e0e0df87829efb12741f4842297bf12045ef4f738b9206944cc4f6581be1e7a3d3c02f0f4d3d7e1f2850308093d7606384a9091e021c00d84749eb3179c3444f578b1a443a6c7c9650806363a507c205141d3d262f68d3c9e830ebc8e84f3d8e021bfc2c1875d07313cee81d861d20653c8e0ad8f0f874a0e62784c68308ed228e05d88a29e03157c7fd4efd882e330273ece570c3a39f2773c307075e0d0a69dc3a31a752c1669e827d160934f634b8d3c86f3088410f83a706120de419749af806a26ba1e2c1a7078935963958ee69863020c6184ce1875233824c7c6a31ac9262e0df898e921b0e8c4c540b98172243243ac0b710e937562c58dd49beb1a846fa4db3874236ca6c1c58d1b05359e3a68d669ddb1cb41be8d1c9107187444190509dd71f2c3c68059000a08b2773c54f0e7d180e43586029dcb03ac8e94ec5874e1d7a74ac0cf235d3a062ad8f709ce701b403984989cdf39bc5d1836916a12cc65988b4306d22e52598c37306da2cc25bccbcf18fa0d945bc40c181820222669ccd3205e0f747d44e6f86da0dcc59d4b7396e62cba725d1130f1118de31b870e9beb17ac107860c99770564078819a96272c4c65d8cd0971b2e3463e41b18362064a6f5cff3048639ea279c02902ae30e21fec4f307f9224e7408fcb1126090c7fd4de39fbe3a54121900a82ff16c46ea817f0bb537562d889d69ba71d341d28ba49b1701cc6c54aef876e0ed45774dc9895a170a6ddc0a505ed330e2f3860d1986013c305428783d60a1a6d9c30b065d34860118d209b1b06640ce806f1ace03648d5804d0086362e1f680289ae712a423a4d718ce609ca6b3c02700461d2c85f90f7015e355e8ad80429aa70fe423a4c83808e35f2634c55b0a39306626f889c97c73e041eb8f6e971b30641d78bce953f164427c8159153e33942c34a9f8b22320c2c1847702b241fa1a2c3c7112a0d120aac1550b052a465c68be2951f00bc90c4a87951e2a7c1d78ab0950b2a445428a8691f731a472288fb1f61353e0ff82688e6740bc7e8828d203d13d639984f49a9303dc0144cc38bce1a348ed860c912f0c3418780288093012444b4c6998d2330a68ad0311d1609248024a91876e0eec5484be397c60eec5d04cbb8b4a32ea5dacc470b4231525b5cbb516d531a612a823f1cad2c066348b0115d20dc463e4cf39d0640ac1248ffe82a305440c94ce98eda2a9a673c19d0336074485f48939d02224c7854ce181f20cd25bfc3b5076e2dfa1a2c3b706ca0d12669c3d307aa3e82661cfe911f639ba64dd0370ada3e0a64ccbd307762e425c6c3b7076a2e32130cdbb04ca09841278e5481bb165c4ab40db81b603743874c8b8ad21cfa644c6970e921d7a5bacb751fd209447374c87833204c40cd4c6998d22de2618c59d186132163968486990716442c04c81950636d45584c29860a0c0c5c14c21845242325fccbcd075e305a5dbc6691e2d2ed66408c5f06ea2a9a5b5cb6b14fe0ddc5a2427183ce09c25bac24b04c6395a59ccb750df12a0634b83ab0e922e9237cc6f916722d3c1b58a80974b165c3af4b759906321a5b9cc890e6a0da4597448d891a1d7a584cb090ede2c6e3b58b0a96132ca43bc8b0e947f1dbc5bc4905814e0f3a456c5670e7d22ae394856310c7199c39f47658eca1f963b7877919c11d9662a876b18a11c9e45887e51d89133e87786e4897f133c25f80b08de707ac85946a58de615c233bcc5306ca2eda300c5491ab9016e02d8f168bc3427464e45b98e521d92234c4030a110e4667487f08103081c51f405b8102362402d81978aa633da02dd0b110c6016c3888081074a1d341c8859b0ebe1a940cb8bb5183e0b9422e84690e5a34e2234c2e508d216e43b784e518750e46858886300b60e940cb8bb51af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1d981370446191c8b8869903bd088e1d9822307920c463238c8485d31a7c20a8e7283bf02b436886ec826f088c3238c85026e01dc8b889df11ea0ecc4c280a505ee121449683710b52275400f8237015a01cc0ef903d0ce61b4481f41df815a185c30d86d1200104de1d9848700ee029417b848513aa1a6400f82370e2601cc00e80150c8e1a54174831103be04dc6fd8104862326141d58ba510cd077e1d989d501560294467831109a6077a188c06d00de382c83b83108d2b01b403781390266064c46783110c3622cc78f816d0c8305c476a45a98766275400f823700da01c403785a90c8204e409988a50326233a320cfe70c36406a243c0a505fd0ece11187310c8e121c461422380ee191c11180ad015602946f490690e52230a111c223076636ea2d4ce690c36394a1d9c0770d4212141d9899d0d290ece03680711286275447a8381125a1be44c2872504520ecc18185a507460eb4163834303f622521e4ce0713cd0ece05583c9003e08e44a18985125a25744ea8365075e44fa1cdc9e70ed627b2188cedd1e4d088e11180ab079d088e111807684df17943948641218e433a111c8c30c8e088c188876f00da01c44a383af04de245424286a1057e0b1449881fb075636d464588d3234a0ecc4da426f875e45c44f1807104de405417088f88623191c1cd8933044601b40388311090a0afc48d81fb11be0c0c1b2831f19161fc439489610ffa30844aa43118c8e0e6c188869912b6237c2b4864f0e7e1ca44aa43118c8e0c42111c6470736088c4a6439b80e201bc1cd85a50eb60c42111d17112fa24dc3238223120209bc1888699130216a403886d920290c4600a801f0ad241c46bd837f0435088e49b830700da01c424282bf123e07ec4718367063e322c3f889890e321ca43fe83bb1fde25e203bc0770446230c055801d0622154c08b43c19d3e17e4755431181560294036801500e2007c0378569079e0bfc34a87010e5237b4188839f027204cc1bf819304420f0445288c9118e193445a46958c8e322a1d9c07300de1bfc1d9874e8b83170c1d9c58b0b0d0c4632390708447191c64288c280ef01dc47580ab04460c444ea89d912aa0f344bc83b50e5a005400f8647202e08dc47682211cb209147234311844601dc47583b30c8e186c188864d0c92170438389ec8b8302ac00f872d079a405c11b88f911be170472c43118156007c4e78953079a25dc1da82371cb1088e03b88eb07660054038801f00de13c4188839d04461a5430d88d7120e22f411b8e3e91af0ecc30d8015003e088c475864d003e08dc46d88d7040e38fa34ac015003e13c4038806f06220e7411180a51382249c4848207046e23b417b90751c7d01de47583b3133a01dc30d89d90ede25e203bc01f047202b4055807100de394c71580770da2264c38583cf1cb20e7c1c2894d1bba24ca03bc01f047201cc72e849d00da383c0378e2b00e2394c02a80ab0c8e243c731861713aa274434586970d2a1cfc484898d079e268403c807713b639624d0c06f1c56035408f8e1e933b1c04055807100de0f3c1cf80e8932702b403980711829243e72986731cc523ce0b781ca91d7191c4758729165604ac39f45c1802a007c110807100de0ed44bb891f11c608142e048eb93da272c47a86530e0f279c269876d1379170671483851c811696038806f07460e6a278c07100de0e846b543c180da01c415f83c109e2194c4e2890704de254a278c8ef1f4609bc46f43c1921e2774137895a87670f0427880ab07661d6c2d283cd0b4a01bc0558071210e0c441e745a580de38bc0388e69004200547438c39070a25721d9c3c109e22a544ef80711cd201cc74786731d2602b41d984d3153113c632387290e820df430a801f046a396c00a8e4900e239a412284f122da434a278c0711cd2079c0378e2f00da384c055829121ae21bc1c19062878341141e0917709e202ac00e855306fa045a278c4f10c9a192447944f19392193c47543c19396193447a43b393da272c38380ad015601cc010801500de26f427883c10b82163c1d98993083e26742008e8c89e301bc71780731d2244142d289b1134213c42c451778c8e1d04056801f1bda1cb436882391d26186472d50458c8e27542b49071002a007c11b88ed1cb60914724d0451c91107634f841ca0431bf43809020a2eb1a7c30549578d3a255a8b9ca390ed628f20afc3a302be09e463f415f8052057c61c517180e201cc354490d84fa0e8c48680c5858e03140434d858f3636cc0258d84a2df1dc4621516980de02c28b3ca5f040a27f2378c6f1063d459610291a48fe71fcc3ff50ef81764862427d10b109d1fa63f48f7c9a3f43bc2fd4bab8fd2017a2a2c5410ee615125b9c0c70926347a4b9c5df12e52cbe5b98b2f17560d9461a516383aa16dc2ed5161837e176a8aec7111e2d3d7e01d8f5e9b0b09f413f821e8c3f1c9430f437b86f636125d7cbaf1a9d0fde38a83ab07ed38161028367060638128adc30d065945663508215219d4556350860ca2a312ec2598cfa9fdf08a418383429cef3fbc73b8e4e9fdf3fbc12482431f893fbe7db82551fdd2c6e58d8b0ea29f014405e82cb09c543ee87c825521f545362c5859702c5452e3ac875d0589030601e80c0a2870a9417c4d5d823a35727b3c04d0a290e1e1dd8307070d) (ReplayFast.packedGroup 6 0x7c422481211d3a3ad403b835906be0d447548ea707aa07d411b894700823a7c1e08ca304b62aa24a3c23706be110c0868109025600a425785ef0c7507d67538eb503ea07a474f83c10c1e04a412d8eb10e8a1ce456a4943870a053a49fc1a312670d64754420b8416032c704420b83ca07ec31c8ead0c523ad430a80b3015200c412e805906921e1c3c48eaf0faa03443e18ea5051a3684105867107820fb424484768fd70b2c3f54931a0aa08f475686150851228e05980cb088238248998eb4911b17042e2422b8ce20a22095c0c901610006759888d0a423ac40928e9d034a04ac753911500420cdc02880b300023aa41ac8ea1049a228c42d80090455228e05480a7126d00060d288110042042419b80510166029c1ea8001102a0344752400180ce02640008e9b077e228c1c1816b02c12236759910b004202cc211888d0016001c753921906a20d3c8c98ea113363aa2496c5bf1d552236010910b019e0d8c02b813d08460f942228eaa902b068c167885a871f01a416a91568043043424d838f126624b4088838f1266126c0868815086a00840584815902a0e3c49881231d4e382404a810d066e223475b84a1094e3abc75980731a31223630a8e950c723a8c7508f31049a22321c7c49b0222043421f8ead09460e3c75948158252205249bc2cd05a63a949328ea2924f12bc1c748158242249c7548443102a3ab2499c0cf019624c609e834f1d52249e74e8111021a3ac449380a501a2032c7528e09027a0f5c1a8837d1d4209245578aa30a7a414c55349278222043419b8095093634d469989311c1204f41a8835306963a844938ead0432185421b84411d563ad48ff82510f0e445489d49278936249a498c10d0936110c496cead124f12748f38eae924b09641218ea706a23a8248dc3ef1b55227e69a8d3321f2016474f802b03d200cc01483ef1d55223e1d28cdc910702a436743dd87ba073a440c1251d6121f67518e9f1d4a0afc146825714e1205625189251d651fae146889f169519662568eb286f3431c0f483788773431c74f439380a61e8c440833f0022119a177c06921b50b7e06f8dc2854f01a40358ea31d5e12a492c41b3845e1ab488a800121b904ee2288eb50daa229c30e84a5036602fc74e813b02723ac475387390cb221f48859115054d06ce2288eb50daa0b6c252861d114e205444786bb0ce21af43f580cb05be4224179819f07723aa41c982ef1d66220c25683e924b206cc75748a78496092475a886d88a2382240ac61d094a454c8cc82a7884a004482841b39d4a3a8c16981b31c1202f436e41e389122e9a0d9c4a91d4a3a8c16981e70c3a08b48cc87eb0f9e205425280730196114475a86d50d7a078c754886d0ece02c474e81b31d65078e415861d094a078c75982a71d3a04ec758852108510a9e05f81a5054d078e25481bf03c6229c74e81a112363a6c2be9256914f20ac4534925893a3abc0398f9283c70b2c0f3861b049608b43e7882b037e01a436a84a503c602fc2568e9d114f175c4534393894e0a9c0d281211d390bbe36a8619049601dc16681e1001200140f38ea305060a24145839505de3a6c3f5919300b238247c98eb3094e06a40f142a78daa186412582cd03c601a403380091d463a6c4a7822d072a0a2c3e790ed102a19c435d41e3859a014c44091d703c643640f081e7100a3a7c1458ea30d760a9c6cd82810ce20e4c58848b78c3222dc000800917fd247e0ee85c29237067c0e081a11d36037c2be8f65217e0e9488148a7a19a229a48ac4511d6a244612781271d4d116603b86d50f8a3a920e6c45907ae068c0e6462585660122311c6250c45242676189a4920f2e6c60783af178924065e18c6b075e302247cc8f917320eec5ed48f9876e0ed45c248f597360edc1da8b8691db23b45788af707762c3a476caef15ea0ebc57e48eb95222e32471cb9707762f6246fcc3718c214fc63e48958746225246dcc35147603ac5a748d78a661c3a0aac59102a902b627280ac91a70e1413b48cf87ca367a464c4d322b91dce3b98acc918f013c20f46c5816a1b12461c045020922f60268104916f0b6c1289246802b01b400a82c6916b376c86282c6916722cc7e68fff04863a0a459c8b304a2091472248b39f62097472b48a5914a3edc1328e3e914b096412d8e60912b0e740db839690cf219c44a8e110496383a44ac25104c63bc2433cf051df63862130c26116ea33ca40dc9111c7238f23a7c24504a23942383c7071f1a094471a470784ba091471b4675876a0edc5c1465b8ede33a2278ce2109e238941248f4a89e313c41258e1e826f39dc33a81370cb639dc33a81371c851be65d68bf1075e30da36ccbf517620ebc623469594fa297455446759cee095c12e82451ca9196e1258e3e8b531dbc5544077927e01da2b7c5e3116d121e21b860a8737379c7954015802a007c11040ad88ba19d42b74077873637c403b80ad0042191c243845f086913c612882631e89121e32383c98ad21ca439f439b80ee02b401086470736359445584348737134c1cd43b38d46417a188c07300e23fc20efc02d0cb644e440d879080ef01dc0ef88c28447249478e41719da63d840b88f2c83bf0c440ef88e30ede23e20efc0ab015a02946f48015003e0f3c07484f10b4a0bdc10d813784a2098c12e8fae80ef)) (q (ReplayFast.packedGroup 6 0x228c752414d803a043c05991ae800f037c74d81a7075a042475080e10142034c00e8023021e3adc00380b3016212ac25684a91d5a3acc757861d0ece15b40a685211d620714448883320ba20dc1cfc67105063a8a0e2c4ad1d6612a4757856d012a1ebc3f3814b0b5607141adc1251d3905366e789550b5d001e75b835b0216037c74d80670142069c0848ea100a60e7c8eb880521d2001c759814d0c3a1864756823188823ad20a6c767075a042475080e101be0284011905d0ce20a0c7518f31066e0532003c1091d42014c06f8e9b00ce02840d3839f22ae454c8eb90e9004a0b0c756861d000e3a9c19d8a150461001e0848ea10c3a014c06f8e9b00ce02840d391572326454c09380071c110e7e25384a509423acc7568eaf0a5e42521adceb702123a8402980df003a043c30a839f0dfa1cbc398814d06b6126c2538eb320a6170a1adc6710c2a3adc74d81a7075a019c0508025002e008c8eb84e3100a1ebc3e086bf0ece3acc1ad84b322a21a3c3ad869718720a021adc1a701a6007408780b10b8a170c2b585c703ba053c74e83b5039d053606f8e9b034e0eb40848ea100a6019c07080a101a6009401182831d46079c1c2814d06b60cec43782771d4e0a2c33981271d5e38241e284e305de1ebc124814f1d4a15ac4428c10873f185475b80df1d36069c1d681091d42014c03380e301c202840698025002e008c69a8d330e1e17b42f282831d460e7c0f3838506b621bc13b828b0ce63abc1e284e305de1ebc0a7821f0ad63a7c83d82011d661d9c60443c5804a0074087849b108e11da1adc0670142034c3ed916b0f5e47640a784a5094215ac75686511d5d0a0e144905b050505360d383ad00a6019c13683851e620e7c5c487cb233247a48ab86b507890426084814c8457119c1c1822a8143008c219823501423adc2198d351a660c541ad80e30c590d6e2198023046d0286319843300461a9c16b82d11d463a94050823719f61a448a140a18866008c11a863305ae3a8c34282dd1d521a9c27a8ead0866028404980231a6a34cc18a835b0e1e13e411b86150c7621b466c892c89eb18dc27a86bd1d5113d618a86330866009469a8d3305ba0b5475b8ea30c721a0427a89468d7b18dc1ac84328c6f053421946338866008c11a84330c663adc16e89328c6712bc219801d0046043c058863305123a8c16a8ea9046e082c74f8359218d18ce00e8433004a005c0118d351a66306c07182370c5b18cc31b44339d420b6c75b810f095e24da1c7c4b50cfe372a169c4210d4e2f24321428d85ae35c2003d219000e1092087c10f1d420a3470482d31d6a24441468e09024e0e3c1698eb5051a38240878ea11d4e06ec754843322890e3e3e7882b05a63ad41468e09021e3a84227844308923ac47568eab0c3644b4290838e8867186c4a642d390da0a3621982d31d6a0a34316462f89460f4e2208eac851b06bc74e80bb037a3acc1698eb5021e3a840cf824907ae0a340e785c9077f1134758428d835e3a7405d81b51d36019c0de8eb3021e3a8416c8053033e1ef43dd87c122d6216c77583d30946185475b828d1d590b4e16980bb035e3a72169c3bf021e3a84128819f05a63ab430d908905b210ca169c2d31d5e01ac0878ea104a206f475983bf2452464c4cd843383763aa2169c10f1d4209440de83bf033e10dc755922900661e243c787d70fde18bc75b86bd05a60b347518ea50d0610cc62746bd821e3a84029819f223e019c0da8e9a8c5f094416d88b6886710cc30a84371d5610fc7588fc30ca211fc263848b163218bc0f583c10cae32fc205462f85120a0c0ae85830e1a06ec82d444b83ee0a221dfc10f1d4209441e98eb7012a06f475984a31d5a0efc03043d3894e0e3a1dfd115050a02840878ea1077e1854869822d1d460784006819f015e06d40de8e9b1d66127c75783f30d060a24608838315c50efe3ea81bb1d520a341c7c1bd1d650a36050810f1d4202bc2cf849f1d5e0fcc84a81b51d36372c4e186711d46079c469425b817e02f474e81211c1108ce05e90f8822702f41e982cf21f60efc145828d1d460e0c3d5410f82263824086810e8227044c0d78e9d017601440de8eb3036a3a6c0dd8ea90466067c05380590f0e1e3c8c987d5224a043411a81f103c207a47518e9f22460e3c4378ea5094e0a2c17d86e31d6d044e0558d351a6600c40198e9f1d5607a411b82350e620d5c089891a821f08cc11a81f103e6110c7568ea3037606d40de810f02523aa474d839f1d663ac41c28521152508ce0cf81bb037a06bc7548eb31d3a08cc086823b218e3a7c09381291d4e3ac43d6825b0b923adc75a84a70ece112c3178eab12b63ab2119ce0912c23ad411990c51d3e0954316cbc91d4908ce4b08eb51c1201440cf80a70c2a18a4317862d1d6e3ab425281bb036a06f40d78ea91d363acc74e82dd0ece019c05d8cd923b2475c755916b100a1af43698233046a07c40f08ea310de0a2c17182fb1d4908ce0558d351a6608cc49283570226246c74f49619c120974132895d9d3e31b475347ad875a3ac40da8e9b021a049c863823b046a07c47538e9f0c5207cc751839f1d6a1eb41c2825b0e722a724adc5211f3216b44aac7e7104d254e03b80b0929f185c5d58428929b110c7564927837e249a4a3c4b908690f560dd811683eb) (ReplayFast.packedGroup 6 0x3ad4087835b1d6a0cfc0e28ea505de114470482cd00a6048c74e825b095e043c2238eab006602c4118806f03423a6a118c4af021e02c41538231223d0de62e681ce85df12bc08782ef114e3a821adc2ef1d410cfe0e28ea504b63ad436f84af021e3a9c2288441088e38247568eab04be48a41f287870faa442c88a833f019e0d6c75083791d2a3a8a1bcc0cf095e001c0878461066e045c066851f0462108a1adc10f0c52496486286cb1d463a7c3388da0867f3ad4226845102790bce31486ce85df18a479042d39d6a1b7c141c4af0d9d001605d8e9d04b63a9404a80930166043c03b91af0f8a1e841418eb71d5a3acc414861721d21fbc16982ef1d62048c75382650e72253c32b802b000a00c42fb822d1d3e0de475042ef81760d6a169c52111010a0e08780b300ee096c75291af1d6e1f140588ead0952367c1f48eae84ef0a0c13b8ea285070d640f84277894219cc41682770c2a289a13bc359047509c606891ae846301cc03b8eaf1d6a12741e941a78f7e464c877414f866e1b84754414d89860bc20a3c61d114e0456693907f0855042622089531d69028608787c4800f0074087814d01620bcc0d38ead028e3adc00e810f029a02c400384a71d6614bc829884709ae2652003c0df1d3606840848ea1034e3ab40a38eb7000e1864118400782123a8402980df1d36019c050801d021e053405880b323ae201427187af034e3ab408a8eaf028e3adc13880071d52038c07080d3004a34d469986ad05de0cdc75183d10706053c2b58c110ce21a1435d870f08b214cc75a862b0869069e0a38eb704e20074087814d016202cc0848ea101be3a6c050861d094a0cfa08ac1471d6e128400e810f029a02c405980071d520424750805301be3a6c03380a101a6069c7568277022a14bc1e88eb3070606a488488e484ef069c75681471d6e128422a8271003a043c0a680b10166001c75481091d42037c74d80e30142034c01284350c2a0b4c4468eb2834f051c75b81091d4218741c9414784e20074087814d016202cc0038ea902123a8402980df1d36019c07180e10142009469a8d33073e19c41e28eaf0866069c1c7870f0d020f3c7518337022a079c23087c7233245ac92d915704ee051c14141a7821e001c0d38ea8886734cc69a810f01c2038c0038ea9073e0f1475786150c620e4c75643c58cfe069c387439f803a043c0a680b101c603840128d351a661b4436686150c623ab41c98eaf09a211da1c9c271003a043c0a680b10166042475080df1d36028424e833fa1120684179c0cf1d390b4e029806703521ab427183370f5e0f441c188e4850719c42f68467128e0fa47564271803a043c0a680b1000e3aa40848ea1114e3a940958e09049a3a9c115c34f1209069e1ae83ce829b001c75481091d42037c07080a9029a069c11588a71d4a2454704824d1d4e43941ce82f6845705340d38ea3093602a40038ea902123a8406f8e9b014200742558a23095a3ab475b8eb30c3a06a4177414d82123a8406f8e9b01c6053475b84ab095a12a47568eb30b123abc30e856d045609c470480bd01763a9474e81251d621484169810b196d09c674d84a91d5e12b4759856d09563adc13884510c8509c675084ab1d5a1874563422b914e3a9411589151c1108ae12881c597923ad20d3c0df1d36069c0d48658834f12a406f8e9b00ce028424d81091d42014c27187af0f460cfc0d38eb722ae454c06980231d5e0714144838311ca3acc25b8ead0c3a0fa421241c59d5e126c03380a100a61e8c19f9157232619c40e2856d0cb1071624d846707d20f9c7568eab087a10ec7048eb504a248a20d3c49b01a6008c25c84bb096a3ab47598eaf0ada23941f4822a800f0424750805301be3a6c03380e10142034c01183ad034e001c0a681c50f5e09c424d84b9097612d43d18ead1d663abc19f856d11ca0fa41c2839f08cd09c60e287af000e053406f8e9b034e0eb40848ea100ce038c07080a1003a008c0878d351a6609c430a86310c463ab475a83c508663a8c14182f30ce21a0c7598eaf094615b41c94433834e0284069802503ce0e1417790d3029e12743e3856b1d5e45ac608867104ed0f16087824b04a23a940958e0885e70a0c34086830e1e1cbc2e084f484e3007408780b1038a1ebc003814d01be3a6c0d383ad02123a8407180e101a60094011838f086609c475783c5050641ec751856b128509c6012800708660bcc756814d01be3a6c03380a1034e0424750805301c2038c00e810f01620e3c3d1833f07d21b44029810f1a6a34cc33884670ad613d4387868104e113d629885c48867001c0a680df1d36019c05081a702123a84029802501c2038c00e810f01620e3c3d1833f038a1ebc1d680d3004634d46998eb308663abc2b688e5070a3a8c14186810ce21c3c23383e91d5a14cc4a344339d360f1460884770b1e160a1e2c0530ce21a0c138c2711d450e3e69a8d33078a3acc251849f1d5a3abc4a3838f11ad0f160878d351a660bcc75683c5093a3aba1e2c6cf09a21364792870f0a62170a179c52f128d071607080070f1a037c74d81a700ce02840848ea100a60534271801d021e126c05881c51d661fb43e583ad0046033c3d080cb1d3a3a9470483d704920bcc36988a31d5a127475786cf0c2a434c7518683050507162518ead01a2))) (q (q (ReplayFast.packedGroup 6 0x3bb408b438f8ab60e3a1cfc6a31a890e4e2ef861e871f24a449d438581d605d2191c5fd12d60c8a1bccce3028a29aa1afce6f16f10d6e2c7869f08d6104424c4359986e03ac51e431b81c20c6a1abc5990a290d4e690911c86a319a41a84323860a0c8a113c22706490d4634c860c869f0cb41a6c7010e8504ee2ef813a8697081c43590b70de217f21a4c37d1bc10cfe10e82210d3a478210cc45f0701082e10c820a862b1dac5744313862a06fc19f83cd02b6448426a8312867f389c0cc43158b22165c8904313837e12ec54d925900de2b72188c70b062a0c4c76b90bc861f177c39186f485e710548a442ef82c2059c0dc858085a70ea406e42a7894617242908423109e150204ac8230f12108c04a921884ef02fc1eb83850785099612e85f900be426c20441a7834e3dca12dc0d50f4d095e24f8db082c703640b1424f808a120a061c0c3047b0114043423189f213dc830422f8e2e225c6ab870e845b2dfc5c9422b962633e210cc8b3049e2292105c8b3114a09341208e4e81cb0e5407241f58046005c10f41e18d2e09f41d182c6838b1a6c82c41b3836640447f182431d3106ce3a78e6304ba3ee20d8cfb504a239320d5c7491afd053e3608f48829b19b48108744828f0e9c44b8332827710042fd411392d617fa087c75d22c50426254848f24ad03de389908a81530e9c18780f71ad1028614a847d063d018638b8ec480b31bf4380827d004234b484340218d2e09f43464011817e0bca005c1b70361001e36486cf096a1a32002c30b2055000600280d10276382475280071d4208bc3df800100163ab42978eb30a523ac475280050166033c74e81a50b920b4c0e78ea707ae08ac754400b9d4a001c75082cd0276382412480010a3e002c3c3910b222a04241168011084d002e09d8e091d4a001c7508249000a02cc9144007800234d46998111000e3ab429685331ed1001e00081111d4a0014059813b1c12001c3c390f90771001e00081111d4a147c00280b3027638248858007218e3df474f8eaf04aa43e40f08615085244b42528eab1d6e078c10586831d45001e885800102223a9428f80071d66128c00582d105963adc4988ea28017002c30a823a8017128c8858005016604ec70480510856002c06782a710b5001e002813b000e033c4f04001800a02cc052813b1c12001c0878d351a66045c01080591d5a018475280a11d420d641a8835f06ae3aa4753825f113e1e1c408800101523a7c0f4891b1d56336430a90c481530cdc00280a9027638240878113127e247c74e40a180b23ab408480611d4a0b3409d8e09049201647568007021e045c010800501661df2030c0d10009016621f8007021e045c0108337000a02cc054813b1c1234d469980cf01a23a7409e8ea506a20d3c1a9834b1d423aa410c8249059a068c30a81b2800b00140308eac800b001c0878005013e028428f8021022d001602c8ea102120014166813b1c12092412d877c8213187408440a1828e12740508eae828f001402c8ea1059a04ec704824904b604540a381098c36053c75b40a1821e44c202cc0050276382408791311d5e0184756805904aa097c4ae4061821e12ac0844059800a04ec704810f00c23acc256925901623a8c03b814f1d6e19cc02c8e9f218a0c444774061893a01ac002825b02763824050814f1d6e0b4403087811f7a1854018823080c304ec70481ab1d5209dc03040a187d2001412d813b1c12043c03b80b1095e3adc6cf882b0f2244ca002cea5038a043c03b8005047a12ac756861704e23ada002c13b1c120014128825d04ca25747504005829a3adc03b810f000a0bbc7504005800a053475b80770276382408780b101423ab42548eaf07d2367c415879103ea431c5fd8e9e83eb04ec70483e91b3e20ac3c880770e6207d402f40a180ee0282002c077021e0cfc750823d218a3a7c002825702763824018834909523aba19fc14d1d6e01dc08782ef81620b6c03b813b1c12043c24d80050efa095e3e28eac800b04ec0028e08829b01dc0a641f5827638240038d351a6600cc0188eab1d3e431c0f48357123505360878270827704ec75b84511d6a01dc08780cb235d04ee2288eb50276185c4a6413b88863ab42288eb503ea3a840658077021e04ec752814d016107d60fa89b908863ab425284511d6a112475583e5084a20ac065805500ee048474e810f1bb63a8c16b823b127e1e8c12d8ea501624314261823705de37d417d41f58886114475a86a700ee001c32181f5008207a401485ef0c761cc486341f58d4e114422186431d5a129475a84491d560f942129153019601540908e9d021e3a7c65182ef03ea07c492c8ea50986096c36a825711e224fc179c2d122ad0bbe2288eb508920f0474f84431d5a129475583e5084a208c8b580cb00ee043c751887d03ca02c425484c31d5e0bec145828c85a7096c1ee42a7834a3a7211ec10f1be507868628e9f0f1e44943c387d503c23aa41a8823d1d46033c8918e9c83c3431474f810f069a08e411e81e10fd63a8a118d0c51d3d08be124825b11350166018825b00b21e1c3ea810f1b424964751414f9d6a0b4c1df8eb50c4e3ab430a8231019638240e28ea5095e1b7c19f812305e63a8412482cd1d3a096c9148eeb1f961e1c3e0809f0c5e44541bc8eb3045e0f5c0a74231895e) (ReplayFast.packedGroup 6 0xe16404880d108a1edc42490a9070a172464e43eb96a60e6e0008f16871f35bc85585fa871316ac6a68cf886f3180465543698eee3142104c77914b105d60008f18821f00041d38c0a80eb1f0c104403781ce287c59e80eb0c022f4a000c3ab074e00dc00080750eea043a0b2c4b508e9043e073893b14421dbc65a80eb14d501d603a803702ca0ebc1838001032e0eac1d38175147e0d9419087f12312043c87141758eea00da0b2c3a300020da203ac03700ea00043b78775179d000603a8037000214dc0cb83ab074e0e8c3ae8379071e2e3c6ef83631772287459d814502ca474c0ba87f9105e176a0b2c0e7127605920bac59f16760c1450e8bb9028a377c1b191d302ea1fc48c483db07110e3e1bc8037000214dc0cb83ab074e0e3c1d7839b14262d94541814521c62024400853316e21e745bb439b860e377c1b1839b13fa2b2c0a28f4110121fd41908ee501ce24ec55e439b875e377c1b183eb0f3a20fc1cd87ff0a66298c66d8cfd028a45921cdc3af216e0e6c8b383c687d70fac3bc8a6887d70ebc1838ddf06c635941cd87ff0a661f940a28f41234a202410287f506423b94073893b195e197c658439b860e42dc403832121c6039c0a2893b07350e3e1bc8d65006e0e8c337838e8737329c0758b64872332e415f42b7856e182a1c7c779182d0de63b7803686d334dc01bc037000214dc3ae82d90c4d03d607a8b5086bf31ac1acc76b18cd0aee09185da840705147729091070900de000803704050ade6a382170c250ab66fa8d0484ef110424342038a6e1d742ed86270246377a07ac76b169900de01b80758692189a01bc1970746167c00085370a3e0eac1d3828b055a00dc03a80f50ed6134c5f040f58b8e03d41018b2d172a2e44075814509c20e448e942038e6a14dc1dd82b7185625a459f89671542150c0a2885104ee469427484e7040607f400942b78e420eec15b8b43154a03ac8e987f10ffa3fbc3b58c4d0f3a314215bc14509c209da07ac76b09a628e203ac3ab00ea20ec69f80f51ef101d6145876920e500de1b18def08762cbc01b807501eb13840a2857110ba203c8da80f4855b2e8c51e8be516a2315461b835909c205142b888570fea25941b18def06bd09de7eb90e2839f2dec82b8b3c82cb2cec50e80eb1759043e3b7837881eb1da45d04075942e28341b48a3a806f2dec59e836920e500ae2f783ea80030e8c0cb83ab005605942a883a7000200dc6f780f51f0900de08883a3032e0eac01581650002154403a82b71d9a0ac47ba80370b8e0a2c1e58f8902463dbc0d189e5023a0e6a03ac1110aa20e8c0cb83ab005605940008f810b8e0f2c7c480751f0a043c0918be2821f0b3c1d3828b021e08640e784511c65073e1d38381051602f487d82491eea3dec3339106821f0b3c08781231edd01d61b18074821f068c0e740759bde0e9c1d181970756059459c8f848057154408740018aa21d7400085db024637bc08883a301d23cdc06684c51b7100062a883a7005600046f780751e1603d60888b3880eb154407a85d700020eac1d3862b00e9073e05f82ed222e073a03ac13d0216230a000c02b0bae16d42db806701ea15442e3819707560e9c03a8051071e00047708f391eba0ab415d82b711862dcc7d68f9f1f1e3e840698fab03ca00c46d682328003171c2a885b70b6a175c0158075071e0e8c088811d079600047ad82ad05760adc7a68f3f1e9e095413b438f874600bc08880e90c5a02ec450838e8bdf17bc3148a3c8c5b3b8406380b0871f06840b6899880eb01d42a885d700560e3c06a83a30f7a444c316816d0222049c1e58e171d120ab456f8e6c80eb171c2a885d700560e3c31681a102da072c05f812700e918b60938e3a8c57131c65c40759c2e0adc73a402b8bae03d42a885c7051600ac03a816f0342279401a802d071f04740938e2280eb01d42eb813f0aa204741cd812717d238ea015c3a71bde0e8c1d5828b0222042c1e5802b06be0e3c3158fa8871f05bc41d402b9f4e05bc0d089e5005600d40828f5481eb15441d583a707461d743ab8753051613ac49d838f0c4603d488685d716e604446ae811b0a6203a485987cd01fe10cc85d8b391f0a3e9c785816f112518ae3b48a908c530eec50b462389d6361a0bac1750f661ec43fa909d0d4a0c820cbc623032e189e2698db88c47065c78b460d816e01fa2fdc3af21c517be1da83af1439065e1d583a3032e31246ea45c386c637820ebc1d70fb117061b18dee85b335743e642d585b20b547f345af91f224022d5c3b523a1163e07083d485df0bbc2c345899626338a07fc0f501fe00a2215c1a108550e3e2c9838e8b03068472541a78066069a299c36b1dcd14b6034914e8a5302f489944678046119a230c74d08c105fe2cb817e89eb127470e43bf8abe0efa279c2a90de5138e3a490a089ab07bc82644d1816a2e0225dc5211f31030e0c280c289731a4c59244b78d22451a24cc06521bd120e0da90e088fb164c634446b874a13ca233c017153d11863a98d8c81030c740404459843a08840f5914a88772cc433b8b628867012c85a442b816e23ca214c28f221d109e0db9258884b1a0c64a43f78202180219fc33f05910f76395904a87a71a741fb43d18d4628b21e2c7251fdd0f0e25680a70b850f061d58956877f03fc20c85188773)) (q (ReplayFast.packedGroup 6 0xd068888340862b0c545724007800e1a221a0c6890d1601cc31a42919f623bcc1488fe6848f0d0412382490dc10d061a0901309ce40b21a0c24d06811c1e11a8de285430a8464a46f584be09641268fae86830d0473c86731cc91bce7f28df91fd91bc64878e5c8d4712b42ed4485956a1174564429d83f60a72163c07100da0b1a199c2150d460ccc242870b1919121610a84850666051c385898e8c3f178c359861e802b1a7403880148dc339fc74286731ccd0cb610a8485074e27fc196840f0836225a2c3c2790b0d1b7602591108d9b081424846cb912e0cb235fc9bb1a5e23320fcc21103f1167e836859e8aa31d2c2c585508d7b0924812464394ba1a541008aea8a9f02d435e42bb8a9e0aea214c0b5085110762c7841c8b8716442e142238cda088a233c02508cd11863a884608b1f17a432144c580ce13121aac3550b1d099601882648d7b00e45ef426f8cbe09ba02cc3a300b11aee05f8814839b02fc0e646398d2e24322d2c69319850c46335831082bf16940af4587985e31fa29ec6390a7e14f452042ef85de11dc05789d30b0d0ace1598d968d6b035c09e41ab8e9a06aa356c5491abd1a961db8a7a8d3f0bd415088948d3723d448346419e3e45043208f628d1f3f0c0f184528d030ea460383350206225a16dc2db06650546108906105b6054233fc04b005119de2af8d828c6f18dc160466185de35b207fc0ff0c0119663f887fd2119195e3b78c668b7b06f42de40f7875603da321c41122e918ee31d8db6855b1a84156462b814e0bea1edc3db0c5518ee2698f188c73292452146378bea0b12319c5a119dd07163a681c48c6331247ab462f804e006c10f45879eae12cc177c4ed0b1a0bbc06c85868c5b130c26b80b08c572adc29e8ab886c32f9c1b046298372161a311cf670a2d184e3b58c6a8c1b0e8c58245478a8e188a2eec0830b3a06621e9c5950bb906ae1e987150b3606aa2ffc8550ae906ae1d281aa8bdf0bfc15f45cb8756172a267c4df099d17961bf879a828b25ac0a245e18cc627e20e2c717038917763518060899f177c39184ce8b971a8c04182c689f7008c27d45c3874a358216dc1031a910ade16d82b6835706ac02d45c18d2e1a2214fc079053d16de32690468b6b1c1c7c88e3d04863e6a2d6c81b02e6219a2d5c86b216e1bc438d459f8756020c35182c88aab15547e44571848e390a2aec7290e85155630e8fce8aa31a7403041c5874207122a1cdd710d114ee20a91748a6719b427cc55d0e7d13a633683738e7e1bf430742238dfa1bfc2ae8d4a81b71c5406d850f086505c60b8822284132c04589820906e6245a273c673205105c60b8817302da3aea104cb5704122d7a262c06500d63b2a11bc11b046d0c2659482e118f508de0f48309046d121e17082eb164d0e6e034806500d63bfa184c30903d21124228839b06fe121c25ac4d31e2d121e0f4844908a20e6c184837f1b710cbe1dd8be086130c2470086651b710c2622481e900820e6c1978309046910ee28182a6881303fc28c4403988e1dac62143eb8a0600ec20443778e961c3c27c84f700510db61b68377142e0dbc51d437786d60ddc50d436d93e627ec1b689f48737010411085e521610cbe1cd832f0eb619821edc53b0a7e2afa1ecc76f19950e6e0f483d904420e261d3832e870b31e43b58c7c86f32b9453b82e7155d0aee2c58ddf0b620aea187c205181a0c3a1b4c37d0e5a37f21a8c6970be609ec3444349896a3c22191c07120f10ade05a86dc805700ac2f78a28828b177c102814484132db42d38b58840717c42f980fe810302045418201040a2bb20e7c0690596455a0cbc6a10cd60adc6fa8ed682eb020c3518bba828b19342ff410f86e2386a01bc55f100500061d5800102ea00dc0e78a73000205d40cb81cf006e043c1d383a30406300c5b5875d041205140738378828b33440a291d30fe21fe48c487b723a20f6c85c420999a205140758ee50fe21fe48c487b70711080e3bd8036839f00dc3bd819700020eac3ae83a307d60b6401b810f0516073c6678bf7158a293c65283711dca1fc43fe853306922eca0e7c75d05b2073c5128bef180203ac1a48c291706170c19087f1152e1ff46108c04839f073c5218a5709c20c141a48a190e4a27dc29987ff216e22741e385dd0bbe07ec52a83510411073e0a281cf19520d245d48f4110122ae44008532839f051428f84e101d6170c1018ee503861fc43fc909d23121edc41e8d2b0ae216ac6a08509093e120401c860d0b5a217c3c94037821e0fac0ba800107560e8c3ae803717b228cc62f8c5905b230b407581cf16ba315a0e7c5df06462a9a01bc1970756043c1f5817507461d7401b8c53146231345eb82d9185603ac0e78c4b154a177c191c2050c9a0c8a0e7c037032e05d4629845f0cd20da201bc39b006e1d7416c80011af100de087817500020eac1d383a30516073c0eb875d01d642a4420884b213a1ee41c2803720e50e160a290b90b9632720e7c777021e0eac1d18537039e1cac6f7873f06c6100c1c2866f17c1100e3378a38870b05141018ee50b9217843f841cf822205d41459073021e0eac51d814509fa0e9c46d838523a200041d18a9111bd00de1a485550b82287c01b81cf080642a2087c001074e043c62d83a7021e00045b442d98aaa0b62087c553021d) (ReplayFast.packedGroup 6 0x3fe47bb81c301b226ac3cf84a71ff9040e0688fe905a2032c72b8051018e3bcc0168065019e3e540598da51b4e10dc7fb84a5088a43bc3c387890f1e442c35d885b0f2a44947f981a503423ff47bb80db1f62028c14981c303560bb206dc0cb019e04f406f80a501b6147c298852b08460f8c21940db81be032c06780a7014a44ac1aa835d12360fbc0f7907d01b615ec27d40f1837a3722054c21d05f23f12041c6a10e260eac04180a91b2a177406c80f107a20ecc38184611ace182c14487a6815316741d587130b1202a2078c0f10bce263c8b8820f0b9600a2078c41108d902a605481570206082407881f90cd2167a078c10302ae03c420e41578b3a0ba2078c10303a2020c2ce83ab0e2603c40cd815702b20f340ba85bf00860652104c1d90df107e6041859d0756181c1078cbb02e9040e041859d07561c4c012858f08220d6c618865107f211440ca81d103b21d3437d90c119ce41942d68c87025e1e643828743041102a60548073082a30c2054c6a1042a0ccc05482db0c22040c20881f9005111ce27080eb140511ae3448476800f1a8413e800687f7343c3b58d0b0eda134c67643e1817625221bbc30b072d0d162be9002866b147c18fc56b0b750c6e0df9258849b3fac1268e70862308a417fc365146e0b845d742ad8c9e0b8c1148baf146d098e1dd83c484631ca42f0422f920a0bfa108c7ad0421085e32b8d028423319c55482e3160d083e10b820f005107b63138b38821b14f436140e389a61a6419a84b909523e1c071831f097244d4027871300e6179c18884d70d320ddc0f5810d0ce9038e34c83350972111421b84a91f0e098c10883e100e612a434c83350bce44d425c8f8707da013c108822f088a425c26b8efd089210dc13180e301ae047401482ad117a07b40f48f2305ee2ce413087db07f5038e25c9135009e179c3a480e2845f08c411740e381c6306c18d40e38e261c3c071877c863707b418d421189ae1a6419a85e71dfa12e42249135009e07ec2548f8704c601cc37f90c708e6008c0f58211041e3d6433a80890dc6055445e81b50dfe05540398f3d019a11ac3ed83b113ea27f44f9834513e111ce0398fdb020e18b2235c4f104950fee81b8e7b206640947f9903909461faa19ac90b03c60fea131c1bd00e618b2128c539075d092e68a824b04c609447f5424b9ce2092c72c431f8e5a3c5a180ccc10bd2179c48542b780aa01ac24e91568437190c34a8b4703fe2c1a0d5c25911f505461bf833480171324005805b89a619bc78b400b89a636f40d581512222012c0238dbd00b6006c2e183a50082013c0fd80711e2e36246bc845f1ae612dc45485370c5a054c0058193225e0e640e08c7706021c042398363063e1fe441e88530436307c3c582e484371db43bd8bb50b9d0546389869902a2374c6de41518cd607ac038805b0972013c2078c8309ae130c6de846b0c5a3c6c0a8821a850f3fcc73d90331e0e0adc81d405b80b60a1a3f6cc590eda31c2010cd550e1600820a2c76b1795043e0a2810e857b011c36b8c83057a419a3f5c0bd059a43da246c52f1b39122e245848c8fcf029c17f42b5856a0be23edca85150d1f663bd8ab08f9f07c41cb47cb8452281a0d8c1b10f8f3f8474b824320191f0e89e851889e313c401547bd94de01e455947af9fee128c7fe47ad8f5a0b8458e47ad94e20b9c56947a797923b6a20ecdf50052085c20e45eb8d4217ac1078610800f179c00346f5808e21820cac59d0329189e3d386f50c4d1e9e37a8f168f472ba43268d0e806f00dc17747938f261e86573876f15591e4e3b5877915611e063bd8aa08deb0d8c3968de48ae31db462344738cde1d0212cc2410dea15c471f424184a6090412c8e54885b11cc206842c88db11b461846438bee190a162c07100da0b123bec3810969172e13d85ca8eeb009c77146f9899233d2056c5a701591b362b58c92872719341c9466586ce1b32299c6650df10cce1d38332889717c42254223844614ca104c20916d505460558150860b0c143f983c48cc31bb40c8844d0a31153611d8136881313ac2a6840885df19846b68d8307da0bba235c41b081e11aa234c0eb08d2415a3abc75d05911cd60dc80b0896b04f40d7811685b70ea438585e90bd60b6a12ec58b0b0509166f58fc6836306c412e82451cbd121e25a8db886f3121c1bc445d97da11745fe45ef80e201b405285ee890f121c63c84870e691d3e6478cd508ba33fa3a2c1d903390c366138c7508ba314a0fcc3a9061a07e2159c04705651ce61ff8d1e8e6b0b8c58647238472441c8ad43db87b62b3c561853915751b0e52d8a450a72292a1a0c1f5068105d62ce81748c731de468141e18c7201140f046758d861a221d7c3af0cea238a37cc6c10bda32821dac3b5076e2e2a1cbc397079e06de1cb81b7210d01d603a87888de71dbc62c46d9837a44aa1d7cc0518c20ebc5df422d8db208b41dd8b7f17a90b062528422818b031416046f18c7628aa32bc76b0cad1b8637c8c99076a0edc5be468b974618f63b58b9e8b131d2431e444b88da2d6a115cb13045616242d08ccc857f0afc16486970895091e12386f31c5a097c37845ad823e14d20b8c1711c1912162428ae089e316b4278417182e2090c320461b9fa640141218e8a89cf139c30c861b207d139e7fb86172001)))) (q (q (q (ReplayFast.packedGroup 6 0x369c24584da82b310043c08ab882073ffc26887890fae02d47fa8039095201cc016810308fe136c36983010ee6077a081d0af08160f8c1f290611fee2b3421f8ffb0a7214fc5608b1715a903c67ff8ef309a21e243ca802d1f6217e4078847f099202e636280b905160a447f4862b24b103c626d863b0da6077a042c085023e3fea042c0c71fea046c72b803301e2040c779808521de03ec0c28f94810b040c779802d0236395c0638ff51ff20f9c3c3878d102e1f0404281bd035e06d47fe8f951eee3dcc12b816b08fe08f2042c7890fae040c77980f11ffe01dc01680a50236031c29b84531fea395c0198ff907ce36946d38159047a021423f8a051f610566078811b018e14dc22984ab02063bcc0abc045092e06446d28da70929021608d80d7010a230c5e38879064e098421783f507b61cb408b410381e23ffc03b811b018e14dc2298e571fea3fe41f3854f016a120436290af051617dc2fc8fb1009604648888f951fce05bc1478f771fd206d43e240f18236395c0638ff51ff20f9c2208ff7093a03c477984d1090202cc3c3851f0a42205c7fe831f08c503c60638ff5005a046c72b806d020605ac0c28f95034e03c2081cff908823fdc24e80c71fea00b408d8e5700660f9c08c823d1f2a11fc87787872216205c25d8a6108c60cd47fe40fb9cae017c268826104162f1c77940c7888e3ffc03b804d014a00b4063848907da12a426d841f17ce038a063c1191f2a10dc7fb84491cae11147fd8ff901f606d4081816b0302031c7798ffd0166043625690cc820706d45b98ef30166147c2908dc91ff903ee7fc80a5088e04647ca84371fee112472b84451ff63ddc07d8b731de602cc0b7851f0a4204347fe8c850db103ee01684471ffe01dc08c8f95086e3fdc7fc84491cae11147fd816b018e03c67fe84ad01b706f405840c78a42031c7b940d1860619646b740c7a2323df2061c1191f2902960618ff5014a3fe41f380c709fa00b407d823d1de600e4240840510261e4426880cf8236395a052cf01018e00b425484db018613f429b8d8308ea354c64983e30a2a3fdc067851f0149033e0c88ef31fee3fd406784510dbe395c80084d1094a1e1c8858a60819f3fdc29b84a91ffe114c067812d1f2a0a9c0de8ffc8187143c2238fff018616fc25480cf037a05547ab815d0c61033e03b802d0161030e2238fff0892395c063802d086e3fdc2888ffb0a26143c02684fd1ff2030c7fe84ad09b6033c28f85bb0c523722067cda51b4e3df4059882b1de61e4436b852915f23fa2061c3e90a420a9c0598f9501863bca063c55f018e3fdc20983571b061bfc275874321063ff431d822a818f157c7fd84fd02323e540638ff506ae360c1f284eb054e3ff425e85bc818f04647ca855f1ff613f424984891de63fe41f4811b1cae02cc153851f01e23ff2059c7e909a1029608c8f95054e16f47fe40a3980e1e6c0b0409f8b023dda04ec16f0ad6058c7bb407f8ad63e1a03ec1eb0cfd00b605980c701963bcc72b802d24321e243ca878722161f5403f90010196395c0638ef3005a033c7ca80d11fd202cc6d28da7014a028c04e809f034a068c0d08ffd1fe63ddc1898c4905be037c7b283831fce01f47fc8da309023ec47fa80db014f10dc7fb40a38f1a1f043c487950f0e0a140658e57019e3e540638ef301a23fa405980a31e8e05cc4d78875039210a47d8828b07ae3f9c6de81eb1fe60e0c6cd86c71eed028e0528ffb0f121e543c3910b00fe40040658e57018e3bcc01680cf1f2a03447f480b3014e040c0ab8ff702ea11fc0ca84471fea12ec7fe819b00f6028c214828b02b1066e0b5816f1eee036488041958f121e548c98e5700a2114c34785bf0d063f9c0e784290f5e05bc2be8f7682eb1b1405c828b051e05667d884251fcd055e05283f30f121e543c387d500fe40040658e57019e3e540638ef301a23fa4053844109961a3c1a486711fce0b2c214828f02d605bc13a8f7707061ad40b041038f121e540658e57018e3bcc0688fe91ff2040c7fb8441086e09847fa848119be428c05c828b051e17dc7d886dd1fcd040e0528ffb0f0e442c03f9001014e3df4875851f0a4218547fe8a1109b23722052c0b3018e3bcc0678f9500fe40040528103023e3d1a081c78d0f8205cc4d340a5834a068c7fe8ff30a4e249a03fc0cb1cae031c779802d016648640528ff7094a040c7fe80d11fd20b440658e5700a2031c7798065019e3e54059878700fe216c0d08f76814b02947fd81031ffa175429283c28207033c7ca81a5018e3bcc0658e57094e03447f480a51ff6040c7fa80511356464c683844d1ffd02960688fe905a2032c72b8051018e3bcc0168065019e3e5405990ef0f0e02947fe84a7034a216a052c0b301a2032c0638ef3019e3e540818ff51cae00b487781570f121e548c980511fd201fc7bb816f0342153c214807b04b626ac7fc8fe705163d1c2528c9500963fdc342867d04ee444203fc7890f2a1e1c0818ff501a23fa40658e5700a2031c779802d00ca033c7ca80b3014a1aec7f980df00fa12047fc857d1eca120c0b58429072a3f9a03ec07f00fa0a3c0b58dc31fcd029605380a5094a12847fb8ff91e6615f425f908482af1e3c89287890f2a464c7f482d11cae01440d58fb1135e02e405182931e8e12040b5816f05da) (ReplayFast.packedGroup 6 0x36a01ac067034205b41f04033806a3e540868032806b12a401a4033809e00cc042843d1fe90216044816b00660fcc25880851eee03347fe81a900163d1c06a809f1de63fec47e87a5050a052c2b5848f08e9022604f8ef3009e00f401690f48067027c779804f007a00b487a80cd1ffa3fec7fb804f00163d1c0428f7701aa05ac01980c2810b027c7798455091e02140b58cb901210216053857f1b4e3694016809f1de602247fe848f1ff602140aa81ad19722dcc7ca8e57034e3fd2053cda71b4a00b404f8ef301123ff424784a91ff6002c7a38f5d1f82324c23a817d1fea3fdc1f1843b1f290226247857d03720d140848f5d004a006c2f88183217e022434b8d3d20ce46b204fc0a71f2a027c7fe80cd837a0212053c121009d02962818544813f1154048800b1e8e3fec05b81a502e617240e584490f7e3fd48a984bb020902460278ff880bb002c7a381af036a027c7ca404f8952002c09e803580e600b4066400f8172002c7a38035005a02942688be908fe1e1c3c4828b1022442c14290f302623fa40078f7701aa258c07684fd063a1354048805d0c12002c7a380d5005a029c6df82a107061a1c898819f0291003e7f4828b00ee002c7a3804f01a6400405384371fee367c1f1800f01de231a053d0011eb2078c7fc80a707d2367a069c02d00bb1b8c17e404f9fd20a2c02781fb00163d1c13691111b7e0a840f58d9b0c1218141c18ff300ba3ff406980ed052e1f7c3fa84911e6a04d480040d381a6362c3438135836a09c2098c28b009e002c1478fe723b607ac6d98280821b043401681b5226104360058f47089e395c01780bb1142113c72b80bb00163d1c7bb81a102da269a042c02d226101362b585be807302fc22d40338976344c47e400b810a3fdc0268ff50072002c22184411cae00cc07d40b58e023472005c7890fae02147fb804d1fea02d401c800b005a110c26384d30882395c11e8fff20e200cc779810d07c60fcc2188ff90902192c203410d810a3fdc2208fff00ee02d4838844301ae01347fa8da51b4e043438687010e1610cc7d8820b0c1e18ec2fc8ad4821b02147fb802d0072002c263823d1de611047ff80770f1a1f0425585c702323e542158f77021a14bc24682c30e620d82086c00b01ae06d48a680b5125104162218ff6813b00cc8774085810a131c0054085816a3fec0268ff5007200b411e8ef3010a3fe4240811b1cae153c26880b30f0e148440b81191ffa13d47ca81bd013902160168039047a3bcc05a8ffb009a3fd401c811b1cae13443c3910b09763ff47b28084809b02d47fd80390016171c01684371fee2dcc779804d1ff2112472b84d101661e3429087c11ffa12b42eb81bd1f2a10ac8b48f76809b112472b83ed0912078c039803916e63bcc21b8ff7009a13443c687c10fc2043427e841f088e44d406b90610209043605a8ffb0072002c2e385410a42035c08c8ffd0f3e3ddc2158f94819f2dcc77940b58aca002a01cc0b51fea00e477981851f2a06047bb81a1001605ac2e3811b1cae00cc063c0bb1142072a05ac0391de606147ca81811eee06840b5800b086e02d405cc4491cad02d62e380bb03961efc3e09193016a446c7d840b58092124c6d28da70c4a0aa415e8fe91fce1ebc296403981723ddc0678f95018e395c01c8ff5001602d4081c4451ff502d603780b502d6171c01684d10f121e343ca87c103963dcc0d18ffd1fe612b42138a531fce10a47f440b9819e3e540638e570016171c05c842a819f076400540c78072030e2248ff481731efc8c984d0807300e406780859eee002c2e384d10f1a1f0421580c2807305ac01681b5007212048988ff88017031c7fa8085017205ac005847f091e3bcc01cc039019e029626880b51739002e05c816b010a12a401684db02063bcc05284510dd6395c7f48be90516002a052c0850172031c052810d1f2a05ec0c48187026204b4254802d09b641c47fd8da71b4a2be4229826119260f6c29789d6821b3ffc04284a9005a136c0818ef3017205ac0638ff5021a3fdc1f281571ff604d472b84d117d21e1c145910b1b3e40043718fe900170a4c1478fb100163f9a0abc0c71fea021405c8103021a14dc08d8452821b3bcc0b5843f08863fec72b84d1034e1e347fe87c11e663ddc2e6842a820702e404284a902ad02e6042802d0172123c11e40b98172033a078cc3f0c9a30f205ccef300ca021425480c71fea00b402884d1016a1e1c8c9910b01e211342208ffb1fee12ec1f28ffd0172056408184db0dd61b7c7f4900105a212948ab8a61033e04320acc0b500ae00b47d881ab0dd6136c23f86c5040242ba05cc0f11de613443c791250f121e5404284a9005a05647d8815d09b611fc05c415d8da61bac36f8fe920020b448af4159818e3fd42208ff707ca13443c3910b089a3fec04284a9014a00b408184db0cde1b7c1ed90010a3e0b02081c085014a36946d3847f0d8a0a2c1a9832b091503c606b8fff1de613443c3910b00ae021425480a5005a03c4130820b223a040c26d847f0d8a0a2c17d41038096021403980c71fea132418086e30dd240044678ff707e63f0c43c834081e33bcc04284a9018e3fd405280f10096447419581030bee0564362828b0c5e444410f8fe703de0a3c7f4815d0952132486486e308d50576254802d1b4a)) (q (ReplayFast.packedGroup 6 0x8a41b38102821b1dbc61f41099b7e36141504105845203ba081c303111103ee394886281ef177c33282050c9a25ba077c723001503b6102860281b7165c07b402d8d3200b432e40bb8d8202ea068c36501a103561b382ac81a713bc21640cf8c4e3202066c627151503263ac8660818f377c061c7470ace3bb42ed84510db102fe5cb876f177d02ee348866301732fcc37640b78c9a22c440f861e814f029c3138a89062e29fa053c627168a2e5c1b88b32814b0c2457340a385c60b9c558409f8cde0dfc701409d86fe37f204ac5e71df9024e2ca839e8123159436c408988ba304a036c74d00d9021e35e8e7a808f01140238004810b090c2aa408184361dbc03dc08115ae2c7c0ff8b6e80eb0d8c3a081ec80db1c5c837405f8c4e2f3c0a28627179e1db42698bbc80bb189c3b68ba280ab1de45e6404f979e0dac63e400d801a2b6a024cdef096900c61b18049218e0d8c02781f1167200ec28d87db151a3384036836d00aa3a2401882350032007c011802703e61b2c1d390e721fa42640518df6806300c480f81e5205e1ccc03a823280ab0d8c59c804f03e200ec28d87db00aa1ccc11a8fa306c6006401381f30d960cc41d3812d19a629b202ac2350192006400f802705ee0e9c365404f86c6013c59c8055218e08d400c801f004e1b2c1d38bf280ab07c41b1804f167200ec28d805f00ba094c03681f106c6013c59c803b0a3608dc02a8e8880db01547e8405d83e20d8c59c803b0a36017202fc1f106c6013c59c803b0a36097c02ed02f00ab18ec475404f86c601262ae823a80770f2c863879a80733a14124902c806739f4742402d887209ba009ccad1859003e1fd88eb227e40e2006c6af0d562b62005c0130072003c7fd800b1e8e00ec72b802f002600347ca80331ff236946d383e70a0612ac2208fff04ca3ec4016878909a2017c07d8ef304c2062c023818d0566119424b402d80163d1c0078ffb0a0600ec72b80331ff20f9c009802f08823ffc1328fb1001a3e5401687d721e6101423f84811de617d40b5817d010a23f201dc443002700347ca81211cae002c7a3802f009205ac01d80331ff23fdc1f48055001a3e540358da51b4e02cc7be80951de620ac879817d0f223ddc02f8a8f01aa02f400980ed1fd207f40c68fb1008e1912024c03b001a3e540198ff91fee002c7a381211cae04947fd80b31de63df45b988271fea1f84052403b801a3e540d78ff70a3e003c7fd85211ffa37247fb800f1ff614847fe800d0bae3e52007c00d024a3e52006c00d034a00cc7fc800b1e8e003c7fa803b0092013c227843f1cae3fdc05d921923260ada027cffb00663fe4035800f1fea003424f81a5009201ec72b800b1e8e140c1f38443054e3fda024c00d009e012472b8443089e3fdc2908ffa8093013c049800f1fea00cc7fc800d093e01b47fb8cd90a423fec226804900ba3ffc7f4807704e2139a036c02d095611047ff8077016201760198ff9036a3f5402e404f8126013c72b800b1e8e003c7fa803b00663fe4006849f24321e1c3c6910b0fc229847fb843f1ff617246d7404f80663fe40078ff507ce00340058f470886113c7fb843b1ff5012601682cf05960b447f98fe7200201c4511400f8206003c00681a500163d1c2e480b9007b00bc063400f80163d1c0b58173019d00360198ff9001a12747fb800f007310dc7fa400f9ffa013c0198ff9001a3fec0058f47001e395c01790ef0f121f5c24d802d0a060f9c202848108ae3bcc2c0806d0e6a3dda007c0331ff2003424e8104801b0034800800f1fe6068c0278ffb1ffa00cc7fc806b00163d1c01680391cae00bc05d90ef013a1e243c682cf05aa1e543e08fe90646027c0dc8ef31eee0a8c0b6825b00923fd201cc00d2002003c7f98ffd005a00f4048803905aa06f4191403d9ffa02dc05f8ef31fd201b40de82708073003c7f981a3009e3fec0198ff900d6002c7a3802d22ae476442d881d0f2a1eec04f8ef3007a00e40b5808708fe110c2248ff71ebe3fd201cc1a300663fe403591d90f2a216c3dd809f1de6455c40e80391fd211442248fff01123fd204fc1a300163d1c0b9887500720a2c5f98fe8813b014404e400d801e3fcc16e81a300663fe4035800b1e8e003472b8051005e02ec04ed0d521dd0036061800f1fe60b740d180331ff201ac03d8e57001a024602a8104801b00cc7fc806b009e3fec0078ff303460b7403d8e57001a02dc05f8ef31fd211447ff80891032442c4678104811300cc7fc83e700163d1c281803b07d610142fc847f05663ec2006c0331ff201ac0d182dd00f6395c1f3800b1e8e140c01d915723b234943d4881d22d61eec202847f09023bcc01e8cb9018205ac145803911fa3fa40068dc5051a3f9a03dc0510176435404e400f809e0704005813d00163d1c0278ffb001e3fd42818ffd00663fe4016807b2002262c54d8ef300de12043cb808581aa3dda03dc00b1e8e003c7fa803b1ffa06fc01684ad24b23f9c0e080331ff20b5c03d8a5300de01b47bb819312123bcc457848110fd01ee2288fe91fce0b5c0198ff90ce63fd47ff86d5020a233c30b8a4c801f02e405d800b1e8e00bc7fe81bf005a12b492c8fe721de1e243ca80851de605cc03d842905160a447f4800f1b823ffa042c02d00da1e0a027cffd005a12b42268fff00ee) (ReplayFast.packedGroup 6 0x3ecc03a89b311a226fc000899f1a5621743dc8d4102f224bc07383a706fe02d46c940019f6601d44df800511a2018c4d9806700d6019400089a309ca15d42ff885d03821ee40bc80e7013501d67d980750ede25c203ac4d30ede26444bf406f8e52197c456406380ea018c03a806f125e15444c889e880df01d4031806f00ea257c1d1831d01320014064808b107101be03a800511a201d44c3838301321c4400280c9012a032c2c689bf0ab23604073806f125e0e9c1e98c8905dd01be033806f071e189c4a240cb812a01d404c806700ca26fc4cf858b0576032c40687b71a8205dc49781c106fe030a065c09900ea261c03385fb1dda251204ac0750ef6261a03acfb300ea1a5c04c8711000a032403380650ede23044b8858b1a8a01844a5891d0ae620343db8d4112d22bcc6c0407580ea1dbc4bd4075812a264403a80cb01be3ecc06640df80ce01a44ac838b12fd03360338069019a0e2c4b885511239033648c85511ac5032e03a80950ae61dbc4a54075812a264403a809900d601a4405880d106a1edc698867b1372032c06e80cd12b225443ce89030059032e04c80cb12ea271c6978551136d032e35080ca81bb33c449540cd81321ca403380651a8203344ba89c7132e34bc3318f2f136d033604c806700d21a8484f81fb071a0d8c2dc80cc80eb0264002806700d601a445f88cb119a037434e880b106a34c433d88c5137219a484f872922b201d40fd838d11710376002806700d222fc1c588c0812b1dbc04a40cb842a427a04ac3a301320014064899112fe255c2c580948137164c2ad847d1d022dcc2df85db05721312002c0050133260c3b789ea800b001401e40978eda25c204acfb312e1023e1db83bb129500f67d9803c80c73ecc4df403d92e200263b789be800b1c44033806b00d2165c01e84e30756018c06e80050dee0abc0048f7f0302138c03183ab02a20252004c4e300c61c441d9867909c61c4403183b308ce23542d985b10771001638884e300c60ecc0028499073603e433c839a800b159c00484c500d601941d584e300c603741558ee9054a3c0c2cb8f1301963c542ed8f3703a605ec74a80df1e2214840478ef71a2e001404a408f80d60194788808f0136025c04c823f197a045206fc4ab24b1032e032806b001213141d584e300c603741558ee9054a3c0c14580df1e1a13140dc806500d6165c2e3816b03b23b7c35181cd24b209540658e1481bf1c440728d29072a1cb415f40098756138c03180dd05560a9438883b30b2e002403380651f86037c76081991d763b240e981db0216345c75e823f02220c8c6728ed11db23b1a088c4e30e22018c1d9810f8cf2242c27b825c82170eac271806301ba0aac2f2809481bf138c03187110766037c0ad8d5111a9037e27180df01f315f446a40df9bfe0502031c63f1ace1d341449212807b01ac0328069007a18fc1129210807b00f426383a901be165c3a280631afa320c00d837f0d01037e07c803d8116131c2b1859701ba134c08585db007a06e41d280df090605fc1dc403d8b2e158c2ed83a51156171c0b5810f031e03046be8017003600f40de83b902fe35ca01ec09700ce01ac7948f6d007a38c2087c9b900ce01940348ebf098a1eac68d8ebd1da2187430c8ec908823b3a085c4c100c6350a07fc4d30ef224aa069c76f122503262ab863e812b022c06e408980ca01a41008d311ab60a62037cd590ae500de0338065002603ac6a085070f6500863b58c6e801f4784164400194ea000427583bf00422484356867720161d640078679006e0b1404484090bd601bc0c8845881131d64000842f02921dd4037c191059100de01b80210a8e11041ee8f16806f152401086ad02362f24229400f89d6008480586770d5a0efc8568a750222000403780370a6602542a980150406102421780d3011208ec17a81ed070208840dd863b03c21bac007408980421ab453a867700de00dc04a84eb2016000400a820308120c6449080890d0606441f84089804200dc04a89210eb213ac80583bf0002032409e406f804e03fa01bc089004204743564021806e0444085806f00e60084074410b94ea103401b810b0b1a03fc27583bf02c503fe34b85f301fd042e0a5803681ff09ec0aa4037821e057420684eb077e000407f801f0216161c01b410b8202051a01bc03702c213ac8568a7501fe043c1df815900021c540fb80c50eb21a7416c8db881131f346dc403781fe057485680890e5e00da044c93b023a377c087863b09d6134c08d81590e2a42ec223820b062900de53a8549006e11ec31d841707fe0444395808881ff043c20684170002042c1fb80ff002a17ba085c10f081a144c0858156821f057420684eb077e42b4000810f1872057c6ec41618e563c5a087c001022205640ae8161081a13ac1df8715021e41f40b1c10b0051043e085872f0e5629d48568549006e11ec000811102ba0584206841707fe13ac1df8029041a18ec044c3fb11d607b41c08a21206a12143a7830d021e02220b0cc2f01d105760dd8111079d056653a81110ea224843a4874b08f6010e865804282af000430086ad0eb21064163802882ab1a240b2868c8297000438a8c88810b021401941498bd20ff20a2c23b036504f622c82c8826b182410e413186061c943fe834680830b240208458824b))) (q (q (ReplayFast.packedGroup 6 0x3104581814f22dd02ee05d80c78c76311205dc0f1011630f410280310176011c063803101ce360403a80eb145e07647769081172608b41828bd48177022c61e80bb00ea156406480e71ee213742db83691725032661e80f1040a00c4063c227011502ee04584e10b6e3bb45c940b5803a100a055c76b188d023e0478a80814f023c86840a5811e15e2051c08f1ba502860478b14813f023c3af409d845a0ebc34d85a1200d02660478d44812f1ca44fc4047808e134c3b2409584520342049c08f012500b6102802c811f1c444648db8805b00c42d5401d8cd23214334869908be00b400e90fd0ad2222c6bd837f011d02463ec8ad0805b027c33486990dda321401684af0da219a400e86990dda12bc642845f005a02443549135097216fc2378d2107aa038a048c6d10d061692016c02d0f39023e6908116803b023c642845f0122045c00e862c812302ac0838196811f134c5db408d8ed631c2045c10d198d01d61ef8c3280d319bc811405f8bda1b043ce843f1b99004601890a680030004008405d80023ef2027c001224d00ee05280a3161e0bac53c403180be0dbc1b5804f0c4e0d8c024809700621c8c3948d1d014100c63138049012e1c5c3a980310e1a1c047b440318092189c11a80970eba189c02481f106c600ec28d805f06de07a4198810100ba23ac3708de1045a047c08c8031018e094202ec04903d2025c1d3801907520d8c313803b00ba01a403a889911b901d604b83a70116017c1b58b1a80d30174313804903e240541298fba80bb025c024808b0c4e0d8c86382350032007c01380690d95012604b80490c4e0f2c1d08074809f022c1c2404986c6013c02e808b0c4e15a402487e71bde045a033c067074e1b2c106904880cf0e9c1098dc68093013c2b4809706c601241a686e68093023c136808d009e199c2b4809706c6012419680650122019c6d9809502420262033c08f04da023402786670ad2025c1b18049065a0e9c032808b023602640338cf68133090402f836b009e022c313836301320cf419c86e10b5e1a6c2ef809b0ed61b94434877f09be37bc623409b865e31ea04cc241011a191c045805f06d6026463782291cb2097c7f5409980be0dac309805f06d61dac5f28c71060e150c6c84095809e025c02f83631b66026c62484f301320ec2048c08b00be0dac8b9408f812e013c1b180490ad2017428d834d0c4e03a4046866706c60e9c04587551b26312408d811901fa023c04886970c6a112c2e088830c6d0246046866701160d8c364809d048e33dc31383631bbe131c048810e8093025c027805d0116189c1b182f9012a012408d811901fa096410f91110c5e07bc0508ddf1156031c26381170eb2162c05781551ae61b3c123809c8143022c67b409d8116017c1b58b608093013c02e809d0ad20d8c3138048813b1144046409b866206ac38081290e850266313833b0c8200aa04ac04f0cda0232047c0fd10f21b2a027c05f06de022c1b58c7900be0dbc313876b009d017602f805d01ae0d8c070808f06620252047c0d701c20d8c0478389012f017c02e809581160dac07a408f81ae02341b18d2103ea36cc228866d01160be402f836f0c4e23ac1bc824c811b1cdc6dc808b89a63c5c1b1888a80eb189c1e589051f3a00dc1bb405f80ea18ec02f40758c4e0d8c2b48a0b00ea2e7c044c76f179901d631387790ed62e8a038c79b0212146a02ec37500b901a61d382f880cf0d8c68e87011bbe189c6ce839880cb158404e81010dfe1c0428b875d1b250176032806706ce0dc402e406786ce0dc418e862706c6029c5d1856720e2189c337863c80cb189c1b38bea808f011c3b682e480c728dc3d0404798aa291c26987e4807b0e9c1bf80ee806f01c45f3400985564442002c0470119000600084d30079000600087690ee227a2000c00911c20014004891d006e24d400088ff00ca01a451b81ff0bb100160048037126a000447f809900ce0194034837f130e00143da87b108f246248da894b053a1e6a002c0630012019c0328fb312e22bcc00488e1006e24d404c837f1a3a1ca44dc82290e02261c000800500ca1f241988d930796023c883875d1dea1bd406340378012261c00480991dda025a004c00101a600243b788f68013019403482e10012022414d400980c6071c0048099006e07ec0ff81c101fe01ae2b3837f069e1d74063403785c200dc031800500ce019403482950fbe1f8c3fa87b71a5e02240e080751a820dc40358325127a24e40738eb90135022603187e30f6e019c032817680eb01d43b7892e80eb018c170806500d20a543f187b71a5e00dc04c877906fe022403a87dd231201a4827876f13d2257c2dc83a1020a26e2044c36b00eb24f42698940806f1de401b808900ea24ac0ff87a080eb02644818089006e01d410381ff11d1022601b809901160dec044877b1dda239a044c2010111022e3b789e8806f0264002806500d200dc3d082e1052a1f8c3db8eed0d7d00de04c806500d200dc1bd8b21204626e432380890bbe21642fe40898ede273201bc03701b901d646c806500ea26e4393892280eb000404c80bb16422aac46c892305c2022201bc0990e5a018c776836906fa1d0c29b877b006d01ae1b2830300ca01a417081ff0141018e00288c10ede2342000c06301320014033806b00ca) (ReplayFast.packedGroup 6 0x121a04cc73d090d025e3a1848681230f2424340819916121a03fc37d090d01ce3298cfc80e3117c243406d81f6121a035c6a514f9019e09f8b6701e90186030809080cb159c243406195621de426987a0809b33c45bb404b81ca0262023c48706fe0022022c71d0e3e022a014c0f51e1d00260048cf71116121a00dc569090d00566648d091a02133c6884009890e005401483ad0e8e19b400d912f0a3636cc06c804b001201b40da914c8037121c00d80151156441c2b18a0b00521f6c34d8031001608a43458779028500a6243874708a2121c01487470cda222c00d80151a3a1ca488386fd0df60114023804d0062002c043920d056a0be48358109056239ac3448100808f121c68e8ddf0dfe159c00d801501ca030c03081f5096a012c888851b1412175c0234061890e377c07280c303ba0754039806701fa02c2022c487008a121c01487470cda222c00d80151a3a1ca488387010df6159c6ef8031001640d404387e7056a0be4038912b00c20e2450485d319360392026c487008b222c3c94029890e006c1e583a11a3a1c0400a87470cda1f2402586fb0052027c00483968053121c00d83cb0f9203cc7ce89051a3a1c0437380e5006e045200dc4870ac6366200ac4870ac60d3c1d3814d201e1e6c1e58a0b00360be43a18701066200a400a87928053121c096806a80370be43cd87db0b5e23b401882011f7e0b8c1708168802b00c473d8fc704aa4092007c487008a1cfc37f807f001e1d74032810d003a005400d90710e5a1ca411d810f01de164c18f87010b362dcc26180b5009a10dc05d86e31b3a048c01491370d3e0f5404e809680ff121c0228065021a007410e80ef0b36164c04085992252043c18f803f00fe114c05a804d1fbe3f847778fd91c9e3f7429080b280ff121c086804520e200fc26b84c300ca1cfc39687290dfa0d8c077859b0b2616643ac86cd086e1f0c073807f05ee1bb203fc487003a087411d86e30da204dc4d680cd04da075c63b802b0222161453c4045890e19bc086403f8196121a015cc770eda1dbc62c8b9701ee2a9a014c00f16e6121c086866f001e043420684c3090e1d743ac82c906d2166400d80c5058e1e7400782f50056041c014402b81de166403f8ddb021e164c18f8513004609e407f83cb089202d404b802b02e21f6a007c5150eba1d646c383570a32407400d824f007e011408c8dd1001e0ca41644119890e011401f824f01de1d743ac810f01961e7418f8121017622d437186eb0e7e22a439680270eea04bc09385b5028a04a408c81b08253362432687070f8e17243b08c7701ee2efa093c65b012104860328486808b121c01f824f0eba1d648388bc90592019422c403f8446121a00dc487021e006c31180fb0832146401f804b008a22a45e48004823f27d41028a3482174584085411b89be1c7c3bf40c781d6031a08cc08b0b4e18ca050c0e5014104561d0830b0229043e0878486822b06dc87f9086821f152c08783dd088e357a088c7bd0eda1dec532410f823a1f32086c59319ed042e2ed86a30209031e26f8508816f12cc08040b58c8e121c05a872909f102d606380ab016a105c37840ab818e02dc085876d082e1bc432680aa818f042c086810f0eda1dbc0638c58821f0434085810f19de1934568410f821a1dec638864d15610436086801d02163622086c10b19ed01a603480ef0a2d042e20b84d30216085c086864f0ed62b5a086c77918c5042e08587790c920232085c10d021631ba086c76f1a1a042e32687a0820b15ac2e241018ad6495a07fc56b02cd011e2c1804681fb11c402340f98b62011a07ac15b008d03c62c8804681df163402340e58b16011a071c74b008d037e0188d4e80231c9400840dd80620f1206bc03104d1034e018826680a300c45aa403580a200d2043c031010d03460188a0e8093012412240cd8b522b5a065c451089e049c83840c997ba04ec5e840c78c9a2a9a05dc69d067d010665c8040816f18ec1fd40b58c761e8a055c63b159d025e7c590430ada4102034c4ed008d017e3b78bc2809f0eb469d85ae807b4204023402d805a0b841718a38805b1f2c50040058eb21d5a001c05f016a02ac62180031726001462380c700d22d0455180bb1ae900160558c43018e000c2828b92800702ac62180c7009e2d0400182310115000e0278b41188e2a8c00180ab188602d461e803d160615c40168c3b0ffe0714002403d954608a430a804f16820cdc01e80c6809f2a8c0558c43016a30f44b686650fee1fc441287d310621ff46238097011622c40274097818e142c6ba404f8e420814326822907260044135826905a21adc1de80bd009d00161318bd4800735dc60e80c70156310c05a8c3d012e2d0403482311546311c5c9808b04520324581802d016e1f443ff88771882000c13183930d220b4c5ea8761145e01b418583a10f9e001403c85d11df103260558c43018e025c5a0806917262a8c118808b045200f204bc0ab188602d404b850b018d02d605a80c6805b21ac10088b1005a022a04bc0bb1545017e0188aa2805b00b443588bb1882100c623805f0ed23112016c02d1682191c32a8097188900b60648c450e5200b43298871188500b601890b7040a470c5ea886b11760d2c6208b03029e00b462140c9806242dc10291c317aa21ac32a88bb0696)) (q (ReplayFast.packedGroup 6 0x1fdc3fc87d3107a015c054808b0452035c1758003018e28f2045c08b018e298a02bc7f9107a015c3bc80a99996031c534405798f6193c6384051801e32cc3278cb0806333dc057803b01360c0c030806f00fe07fc02887f70fa602cc018805701a500c603080af00de01fc0ff8047021a1bf4018860f218600da03fcb290c9e2c8a018c06100a601bc0238afb006204d42a64031813603143f887fd008e043438c830300de009437d80af00c200c4059807f0152325c3278c9e8153026c06287f708f200ec0308053161202a414f8069014629a2059c06104520462057ccf700de018404d80a501531de458480d518e1029663d8d0d06222ca2018c58f021200c4179841516321c2437e80a51151026e0298054812b00a451c408781ea021c001406980d205a2043c0f507b101a61da8bf880cf27bc0544063801e01d2019c03306bd01762568104801f157c00780af019a147202dc0671e1d00d605880ee8057134c015401f8eda1bca009c76f0025005e0298b9e8027014c00986af173e134c00b4013808e1dbc00986af19e22d32009c76f0026007c35780350b6e01a201ac01300ba007c18184dd006a01d400785170a2a039c1ff806310e61fec043403589ba004c04a805d006a007c35986af0d4e137c270800300b6108429a80f90165018e323908e80b7191c2ef83030e3a026c310887b0f0a01fc02d8062813708a4034c05b0f41004e3b7807100d21dbc00f80130c32187404d871d060601c4001884d0bbe25cc3f880cf01ce347c1ff87610a4614dc281810100e902ce06c8cf68157044c062409b8ede004c30c801f0e3a0c0c2ef889d09ba42dc11480cf01ce026c03a8e8119d1026e85b83030e3a177c44e80cf0a0213fc42140138ede00d400f85df06061acc357871d0d4e026c00983ad0776018c06c84c900d225cc43480b300ea039437f80aa8167185409d80c91846183457f40ab8abe003c39c851480d3000c27284df00ea157c03440138e3a01fc3ff889d00e2000c3b684e509be004c03a8069815e01a204dc01f0bbe0c0c38e809b00fe1ffc44e84dd015601d426f8071000502ae30a855f001e02aa04dc617003e193401a85df06061acc357871d0c2a1a9c3b38063013601d42af800f01ca1bfc055c0ab0a29026e06c800309be227442685230a72134c5534063875a31cc585860d013500d600f83030e3a02d410387f70fe220943fe8d910c321d8c03f401f8d661abc353803505161dbc00f8c6718ca016c34880b8803f02743b786af0d66007463986a70d2600d47ac826d00c61fc48c4838717c2007c2f3828b063a299c89a4063803a018a01ac6b30d6e1abc35c86a701fa1dbc30a8035003a31cc5858f59000e09b404d8be11352335c0084035866e08a430a8c65160e0d4411c810317b616bc06e87ff216e201c5838c65066e0c0c043810307962f6c2d791d1016600fc3b68f97006a3962081c60d1a7a09f41e7870b112903f6357876f155200743d040cd8a2e111c066402f805e363a07dc02f026103c6017810281d300bc7b540e1805e11a2067c02f12c903160178490817b00bc82b40018432000205ac02f104102ce0918000815f047400040998266000204bc139000102560598000810f00bc1904085805e0c9203fc02f068501f6017834680bb0264000405380fe0002009c0650abe004a024c76f023d00de000806500fe011c10c88a880671dbc31c4031813a14ea017c3630003006c000402580ca33da011c0f101f5005e3b68b96801b1ddc633400b80060254045400997821de45cc40018016002400080b5013a087422880fd021e003408a87a1047606aa006c0011b8202d2005c76b019d000607e810f000200c43c9400182220314005810f0242367401b8001015e126c9068a51022e038482d800d0fb639ec7c190251ea60b3405e802f00ba06a42569036801b00240d58261013a44da000c0370242043c088800b022a0a2c0628097000200cc3f38283022e009421a801700461f6c00690191e7619c4432402380160124042869a802f031408780330fce045c00b80230012088404e80b48067000404b80370242043c088800b022a0a2c0628053024e10d4367803280a7043c3ed8e7b204a406416680bd03ce48a43c387d504e619c4364800c8003025c01b8121021e045408880c50d9e000401286b5020e10d483680330fb6348c14340338016021c019869a800303a4087800b00a6031408b84b5033e1f9c0d780010356049c03e4001821e033c3d087db1cf640ec8128fa50d62221c0004097806e03146ce83a3012e0e6201bc0c51b3a3e744828355079600dc1ce4127801209840d5809d0ee9025e38080968243114405a400d819e00343ed903a822303f408a823a819f043c08a8009019e018407e823b0016044408ccc7100731de46864033801600e4019861d204d04560588096803f008c00f80190c6a09fc34441118452015602a8ba28123027c048406f80de121a00ec01d090d043e5058486821b22b4243410996ba121a080c7c3090d03fe1b9848681fb403c24340fb8782121a07bc4e9090d03d66b2848681e722ac24340ef90e2121a072cd39090d03662a98486819b143424340cb91aa121a062cdef090d030e6bd84868177425c24340b5a0e2121a059c73b090d02c63948486813f199c243409d8cda) (q (ReplayFast.packedGroup 6 0x400f8002800b1dbc001c001008e000c01c80030ef6134c6774001808e0002001c0030da60014000809f0119000e0008029000600d400087ec8007000407984d318dd000602980150022002400b8615173208a4000874d21e216bc11d8da88003003c0088075000e005400b80010016004c62b8539000603640064013814e0d7a003c001001600240088017002a2e64114861506be006c00384d301b231ac11d8c57063e168c804400b802a004400b8c6b001e005c008804d0012004c03a8a3501d60004392822901e202f43f88359001e0c0c19b80750c2a31ac07780d90e02002c027811b0bc63192009c011002e0064008801d00a61a2a008c0150ede008c02980110002005c52f80130196023c00380a7099a02dc0214023802e3622009c0170c710046008804d0012014c3bc8089001e01d411480bd01f61fc2008c00f00ea013407580090002005c00e876f00a62f0c3928229017a03c43f885af213a00446758065014211cc2f180bb00b23402008c00f00ea0074075802f01b23312004c0170011000600b800100131e4c01180608003000402680110026014c0048025142e035451c4025802600440028647009a0c44004800100a61dbc50e4009801e004c029804d03fe00440028647002e01d407580850fee1f4c00a821101be08a400440139612004600b801d2126005c000801d009a014c008805f05c207fc00e8a370ede1fdc52f84790ef60a7c67584cd1921004600780d90002014c0268017003a01d45cc8a35000603ac01784d318ad000602980011612004c030804d0002015400286470c2a035405240018026018400b804d003a2c7c635807b17860f1c11482ff0fe2191c84e87fd000202042698011198a1c0467583ad00b616ba009c01700261e4c011c01d0b51004e3b7801300460074029863c8047005c009801980a62e62009c013002e1854026833704521dbc00c83bb002a2c1c10e8bdb0436035411d8c671f72362436d80a280331dbc3b580110ffe42dc51b8b07003a2c2a00bc06300a600640118ba3002e1dec26980be8047005c30a802a802f006401280170ede008a012c0190ed60152011c05317990066026801900c2177c3268205015616dc11482050e4a0c0c28080e90ffe01f200cc04d0026008c32682050b6e0e4c00c850101d221da011c7930ede134c674401981da21dc1c94015803a0274002400781c6008a002c0150ed6011c5bb800f00ea009400a8019000a001c3d080150ede317407a810d000602c426f85b718dd00963b68014800b33dc01d8025000a011c861821d0f420054029806f220e009c3ac875b0d2618243648037012e0264060819d0ede309451c8b0b18de01e40098576804f003c0298005008e08740379107021a1bf40128afb002a182c1ff8087004e01d426f876f001e01d45a680e11471009e3d08053014611241e580690495009600c8014800f005400380198ede005a003c02d003200940138c6700a61e8400281fb018a1fc43fe802718de00440348015002630943fb88350d42001c639856f009633da012c019001e009403a87a1002a014c0198cf70ede01c40378093173e28e40228c6f00d203ac0924025810600ca002c0150ed60094002801b00da1e8432680150ede31ba012c025005b02c40868cf6804b00c4019800f0f42011c012801500a644d40138075169a2e7c6378c7306061c8400885e302121ffc60c8002804b001400a8027005a1dac01240318ed60052012c025075a014c0348c67006231bc0378cf68063003c89a8c7300a62e7c03a8077002a004c2f1801b021203dc179841b081e000c1ff8c251836137c07080ad012900b60138005002a1dac3d0864d0053006c0368c6e804f1dbc00a4025802a014c023806b004a0edc59b864f003601b459a4025808e2d34327801b00da2d22002c047000a2dda00cc04716ed00163c98031002a014c002876b00d1001601883ad19ee043438080b101ea014c00c85ef0126416c11d8025004e00146e88136800b019404b8cb905e200142ed40278372414a012c0cb0052054c02e4019804a33dc08680b101ea01940298afb098e006404b80990182223c0164019801e04dc11c8019004e107c454402d804a33dc08680b100a6026411d800f15f60434058802d00ea03ac7a58f43047e3d42016c01500a6011c0248067005a3eda018c0310077131c67b4031804a33dc3c9810d016200c42f7803b1fa600f430d9005047e40c490687e7025500f6029823a8077011c08680b101ea019402983cb120a08bc7ce83a30a9a025c04c803b0bb6042c18d803d072100ee3ac8597008100c608680b115f6014c01f854c804b33dc08686fd01620194029915501fe2bec224854d0f2500560238b7719ee009404d8061008e03d408680b1002a2bec01d821d00f63f1403f805100ae03540394015801e01d408680b101ea009404d806100ae02a4030809b004a03d408680b100ae00c40478303040a194c702801480af332c6868d0309be16da018c00f021a02c407a802501360c0c0308075006202f407587f7104a015c0458ccb1a1a0c3c681408b81620c0c04580a98ef231aa045c77901a231c202bc6ef09be331438d8cca8063297c53480d114c50096007809b00c2009401886a119ee03d4086806f01861bec37e81fb01b6429403a83ff018a) (ReplayFast.packedGroup 0 0x24400384d30002000c0028020800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32438 : (runProg 6 (evenMask 217) (s32438,get4 s32438 0) p32438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h75 h76 h84 h87 h96 h100 h104 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s32438 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7596,(R u1 Z4 1)⟩,⟨Z877,Z4922,Z877,Z877⟩,⟨Z1729,Z5567,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6672,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R Z1070 u87 87),(R Z5086 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨Z2758,Z6844,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z482 76),(R Z4204 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1235,(R Z5237 u96 96),Z1235,Z1235⟩,⟨Z2145,(R Z5859 u127 127),Z2145,Z2145⟩,⟨(R u121 Z2957 121),Z6983,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R Z4460 u96 96),Z683,Z683⟩,⟨(R (R Z1442 u84 84) u96 96),Z5423,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨Z3322,Z7349,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7675,(R u65 Z30 65)⟩,⟨(R Z914 u84 84),Z4968,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1765,(R Z5602 u96 96),Z1765,Z1765⟩,⟨Z2637,Z6737,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z316 7),Z3841,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5117 u84 84) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5752 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z4271,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5305,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z7056,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4616,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),(R Z5441 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2402,Z6404,Z2402,Z2402⟩,⟨Z3388,Z7440,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7785,(R u65 Z64 65)⟩,⟨Z972,Z5012,Z972,Z972⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5621 u96 96),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z361 71),(R Z4071 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,(R Z5159 u84 84),Z1124,Z1124⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5800,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2852,Z6921,Z2852,Z2852⟩⟩,⟨⟨Z603,Z4359,Z603,Z603⟩,⟨Z1359,(R Z5343 u96 96),Z1359,Z1359⟩,⟨(R (R Z2264 u12 12) u36 36),Z6060,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3119 u128 128),Z7092,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨Z1577,Z5496,Z1577,Z1577⟩,⟨(R Z2451 u127 127),Z6472,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3754,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z988,Z5047,Z988,Z988⟩,⟨Z1888,(R (R Z5637 u96 96) u127 127),Z1888,Z1888⟩,⟨(R u100 Z2695 100),Z6816,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4139 u84 84) u96 96),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1193,(R Z5188 u84 84),Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R Z5836 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2911,Z6942,Z2911,Z2911⟩⟩,⟨⟨Z646,(R Z4420 u127 127),Z646,Z646⟩,⟨Z1389,Z5393,Z1389,Z1389⟩,⟨(R u76 Z2284 76),Z6240,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 Z3219 64),Z7293,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z811,(R Z4719 u127 127),Z811,Z811⟩,⟨(R u64 Z1626 64),(R Z5518 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2512 57),Z6568,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7564,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7627,(R u1 Z13 1)⟩,⟨Z885,Z4934,Z885,Z885⟩,⟨(R Z1736 u36 36),(R Z5576 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2605,Z6713,Z2605,Z2605⟩⟩,⟨⟨Z296,Z3808,Z296,Z296⟩,⟨(R Z1075 u87 87),(R Z5095 u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z1951 104),Z5736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2767,Z6852,Z2767,Z2767⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z4236,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R u121 Z1265 121),(R Z5243 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5865 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6995,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z691,(R (R Z4468 u96 96) u127 127),Z691,Z691⟩,⟨(R (R Z1470 u30 30) u61 61),Z5427,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2347,Z6340,Z2347,Z2347⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3649,Z7691,(R (R u65 Z34 65) u67 67)⟩,⟨Z926,(R Z4978 u127 127),Z926,Z926⟩,⟨(R Z1790 u36 36),(R (R Z5607 u96 96) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2646,Z6765,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5121 u84 84) u96 96),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5769,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2826,Z6892,Z2826,Z2826⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z4299,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1328,(R Z5311 u127 127),Z1328,Z1328⟩,⟨(R u75 Z2224 75),Z6004,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3046 121),Z7062,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4633,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),Z5466,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2417,Z6416,Z2417,Z2417⟩,⟨Z3415,Z7457,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7837,(R u65 Z68 65)⟩,⟨Z976,Z5022,Z976,Z976⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5625 u96 96),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2667,Z6799,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R Z5170 u84 84),Z1128,Z1128⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5813 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6925,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z620,(R Z4369 u96 96),Z620,Z620⟩,⟨(R Z1367 u11 11),(R Z5347 u96 96),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u100 Z2270 100),Z6092,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7101,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4684,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5505 u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2461,Z6492,Z2461,Z2461⟩,⟨Z3501,Z7524,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z992,(R Z5055 u127 127),Z992,Z992⟩,⟨Z1899,(R Z5641 u96 96),Z1899,Z1899⟩,⟨Z2703,Z6822,Z2703,Z2703⟩⟩,⟨⟨Z458,(R Z4167 u84 84),Z458,Z458⟩,⟨Z1199,(R (R Z5192 u84 84) u127 127),Z1199,Z1199⟩,⟨(R u57 Z2102 57),Z5841,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2920 104),Z6953,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z651,(R Z4431 u96 96),Z651,Z651⟩,⟨Z1398,Z5400,Z1398,Z1398⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6256,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7298,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4727 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5537,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6588,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7578,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,Z7632,(R u1 Z17 1)⟩,⟨Z899,Z4948,Z899,Z899⟩,⟨Z1744,Z5581,Z1744,Z1744⟩,⟨Z2611,Z6720,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z304 7),Z3822,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5102 u84 84) u96 96),Z1082,Z1082⟩,⟨Z1957,(R Z5742 u127 127),Z1957,Z1957⟩,⟨(R u126 Z2800 126),Z6866,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z4248,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u121 Z1274 121),Z5261,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,(R Z5870 u127 127),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7016,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z696,Z4543,Z696,Z696⟩,⟨Z1476,(R Z5433 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2384 126),Z6356,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7703,(R u1 Z38 1)⟩,⟨Z943,(R Z4983 u96 96),Z943,Z943⟩,⟨(R u100 Z1794 100),(R Z5613 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2651,Z6773,Z2651,Z2651⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z3914,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1113,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z5782 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2833,Z6897,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z585 76),(R Z4312 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1338,Z5319,Z1338,Z1338⟩,⟨(R u75 Z2234 75),Z6028,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4644,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,(R Z5480 u127 127),Z1555,Z1555⟩,⟨Z2428,Z6436,Z2428,Z2428⟩,⟨Z3451,Z7491,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3726,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5031,Z980,Z980⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5629 u96 96),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2677,Z6805,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4119 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1139 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2072 104),Z5821,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6931,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z626,Z4399,Z626,Z626⟩,⟨(R u75 Z1375 75),(R (R Z5351 u96 96) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u76 Z2275 76),Z6112,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3198 126),Z7126,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4696,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5510 u96 96),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u104 Z2482 104),Z6512,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3509,Z7535,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z5067 u84 84),Z1044,Z1044⟩,⟨Z1908,(R (R Z5646 u96 96) u127 127),Z1908,Z1908⟩,⟨Z2719,Z6830,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z467 76),(R Z4179 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1206,(R Z5209 u96 96),Z1206,Z1206⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z6960,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,(R Z4443 u96 96),Z657,Z657⟩,⟨Z1405,(R Z5411 u127 127),Z1405,Z1405⟩,⟨(R (R Z2318 u46 46) u61 61),Z6272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7304,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4905 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5550 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6608,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7587,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7643,(R u65 Z22 65)⟩,⟨Z910,Z4959,Z910,Z910⟩,⟨(R u100 Z1753 100),(R Z5586 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2620,Z6729,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),Z3830,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1099 u54 54),(R Z5110 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1975,Z5748,Z1975,Z1975⟩,⟨(R u126 Z2809 126),Z6883,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z4259,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u121 Z1280 121),Z5292,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z5968,Z2186,Z2186⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨Z702,Z4575,Z702,Z702⟩,⟨Z1496,(R Z5437 u96 96),Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z6380,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,Z7417,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,Z7739,(R u1 Z42 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4988 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z1846 100),(R Z5617 u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,Z6782,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z4059,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R Z5150 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5792,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2843,Z6917,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z589 76),Z4331,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1342,Z5325,Z1342,Z1342⟩,⟨Z2243,Z6044,Z2243,Z2243⟩,⟨Z3091,Z7078,Z3091,Z3091⟩⟩,⟨⟨(R u71 Z746 71),Z4655,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5487 u127 127),Z1563,Z1563⟩,⟨Z2440,Z6452,Z2440,Z2440⟩,⟨Z3458,Z7500,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3738,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z984,Z5039,Z984,Z984⟩,⟨Z1874,(R Z5633 u96 96),Z1874,Z1874⟩,⟨(R Z2691 u36 36),Z6809,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4127 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R Z5183 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2076 104),Z5829,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u64 Z2896 64),Z6936,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z632,Z4411,Z632,Z632⟩,⟨(R u75 Z1384 75),Z5383,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2280,Z6144,Z2280,Z2280⟩,⟨(R u126 Z3207 126),Z7139,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4708 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u64 Z1615 64),(R Z5514 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u104 Z2495 104),Z6536,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3521,Z7550,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z267,Z3789,Z267,Z267⟩,⟨Z1054,(R (R Z5072 u84 84) u127 127),Z1054,Z1054⟩,⟨Z1921,(R Z5650 u96 96),Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),Z6838,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4188 u84 84) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5227,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z5852 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z6968,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4452 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R Z5417 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2330,Z6296,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7326,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4915 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5561,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6648,Z2576,Z2576⟩,⟨Z3569,Z7591,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7599,(R u1 Z5 1)⟩,⟨Z878,(R Z4924 u96 96),Z878,Z878⟩,⟨Z1730,Z5570,Z1730,Z1730⟩,⟨(R (R Z2586 u54 54) u58 58),Z6704,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3801,Z293,Z293⟩,⟨(R Z1072 u87 87),(R (R Z5087 u84 84) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5724 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2761,Z6846,Z2761,Z2761⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨(R u57 Z1239 57),(R Z5238 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5861 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2958 121),Z6986,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z686,(R Z4463 u96 96),Z686,Z686⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨Z2344,Z6316,Z2344,Z2344⟩,⟨Z3326,Z7353,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7676,(R u65 Z31 65)⟩,⟨Z915,Z4971,Z915,Z915⟩,⟨(R Z1787 u36 36),(R Z5604 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2640,Z6744,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5118 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5760 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z4291,(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,Z5988,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z7058,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4619 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R (R Z5442 u96 96) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z6408,Z2404,Z2404⟩,⟨Z3390,Z7442,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7794,(R u65 Z65 65)⟩,⟨Z973,Z5014,Z973,Z973⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5622 u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2664,Z6795,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),(R Z4072 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,(R Z5163 u84 84),Z1125,Z1125⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5801 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2854,Z6922,Z2854,Z2854⟩⟩,⟨⟨Z606,Z4364,Z606,Z606⟩,⟨Z1363,(R Z5344 u96 96),Z1363,Z1363⟩,⟨(R Z2265 u12 12),Z6068,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3120 u128 128),Z7093,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z761,Z4679,Z761,Z761⟩,⟨Z1578,(R Z5498 u127 127),Z1578,Z1578⟩,⟨(R Z2452 u127 127),Z6480,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z989,(R Z5050 u127 127),Z989,Z989⟩,⟨Z1893,(R Z5638 u96 96),Z1893,Z1893⟩,⟨Z2697,Z6817,Z2697,Z2697⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4140 u84 84) u96 96),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1195,(R (R Z5189 u84 84) u127 127),Z1195,Z1195⟩,⟨(R u57 Z2093 57),(R Z5837 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2914 104),Z6947,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z647,(R Z4427 u96 96),Z647,Z647⟩,⟨Z1394,Z5395,Z1394,Z1394⟩,⟨(R u100 Z2285 100),Z6244,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u64 Z3220 64),Z7294,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4720 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5519 u96 96),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,Z7566,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7628,(R u1 Z14 1)⟩,⟨Z887,(R Z4936 u127 127),Z887,Z887⟩,⟨(R Z1738 u36 36),Z5577,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2607,Z6715,Z2607,Z2607⟩⟩,⟨⟨Z297,Z3809,Z297,Z297⟩,⟨Z1076,(R Z5099 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1952 104),(R Z5737 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2769,Z6854,Z2769,Z2769⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z4239,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R u121 Z1268 121),(R Z5244 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6997,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z692,Z4531,Z692,Z692⟩,⟨(R (R Z1471 u30 30) u61 61),Z5428,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6344,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7695,Z35⟩,⟨Z938,(R Z4980 u96 96),Z938,Z938⟩,⟨Z1791,(R Z5609 u96 96),Z1791,Z1791⟩,⟨Z2647,Z6766,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1109,(R (R Z5123 u84 84) u96 96),Z1109,Z1109⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5772,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2827,Z6893,Z2827,Z2827⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),Z4303,(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1331,(R Z5312 u127 127),Z1331,Z1331⟩,⟨(R u75 Z2228 75),Z6008,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z3047 121),Z7064,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4635,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),Z5471,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z6420,Z2425,Z2425⟩,⟨Z3441,Z7464,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7852,(R u65 Z69 65)⟩,⟨Z977,Z5027,Z977,Z977⟩,⟨(R u100 Z1860 100),(R Z5626 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2668,Z6800,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4107,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1132 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5815 u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R Z2874 u87 87),Z6926,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z621,(R Z4371 u96 96),Z621,Z621⟩,⟨(R u75 Z1370 75),(R Z5348 u96 96),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2271,Z6096,Z2271,Z2271⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7105,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4688,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5506,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u64 Z2464 64),Z6496,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3503,Z7527,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z994,(R Z5056 u127 127),Z994,Z994⟩,⟨Z1902,(R (R Z5642 u96 96) u127 127),Z1902,Z1902⟩,⟨(R u100 Z2704 100),Z6823,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z459,(R Z4168 u84 84),Z459,Z459⟩,⟨Z1200,(R Z5195 u96 96),Z1200,Z1200⟩,⟨(R u121 Z2112 121),(R Z5842 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2923 104),Z6955,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z652,(R Z4432 u96 96),Z652,Z652⟩,⟨Z1399,Z5401,Z1399,Z1399⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7300,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4731 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5538,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6592,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7579,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,Z7633,(R u1 Z18 1)⟩,⟨Z907,(R Z4951 u127 127),Z907,Z907⟩,⟨(R u100 Z1749 100),Z5582,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2612,Z6724,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z305 7),Z3823,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5106 u84 84),Z1088,Z1088⟩,⟨(R u104 Z1963 104),Z5744,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2803 126),Z6868,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4251 u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u121 Z1276 121),(R Z5267 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z5871 u127 127),Z2180,Z2180⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7023,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z699,Z4548,Z699,Z699⟩,⟨Z1484,(R Z5434 u96 96),Z1484,Z1484⟩,⟨(R u126 Z2386 126),Z6360,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7734,(R u1 Z39 1)⟩,⟨Z958,(R Z4984 u96 96),Z958,Z958⟩,⟨(R u100 Z1799 100),(R Z5614 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,Z6775,Z2652,Z2652⟩⟩,⟨⟨Z334,(R Z3922 u96 96),Z334,Z334⟩,⟨Z1114,(R Z5141 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5787 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z6898,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z586 76),Z4316,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1339,Z5320,Z1339,Z1339⟩,⟨(R u75 Z2235 75),Z6030,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u121 Z3060 121),Z7072,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4647 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,Z5481,Z1556,Z1556⟩,⟨Z2431,Z6440,Z2431,Z2431⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,(R Z5035 u127 127),Z981,Z981⟩,⟨(R u100 Z1868 100),(R Z5630 u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2679,Z6806,Z2679,Z2679⟩⟩,⟨⟨Z387,(R Z4120 u127 127),Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5180 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5822 u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2878,Z6932,Z2878,Z2878⟩⟩,⟨⟨Z628,Z4400,Z628,Z628⟩,⟨(R u75 Z1377 75),Z5380,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u100 Z2276 100),Z6132,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3199 126),Z7128,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z788,Z4699,Z788,Z788⟩,⟨Z1611,(R Z5511 u96 96),Z1611,Z1611⟩,⟨Z2484,Z6524,Z2484,Z2484⟩,⟨Z3512,Z7537,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨Z1909,(R Z5647 u96 96),Z1909,Z1909⟩,⟨Z2735,Z6833,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z469 76),(R Z4180 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1207,Z5215,Z1207,Z1207⟩,⟨(R u121 Z2123 121),(R Z5849 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6961,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4444 u96 96),Z663,Z663⟩,⟨Z1407,Z5413,Z1407,Z1407⟩,⟨(R (R Z2319 u46 46) u61 61),Z6284,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7314,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4906 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6628,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7588,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7645,(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z4964,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1754 100),(R Z5598 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z6732,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z310 7),Z3833,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5112 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z5749 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z6885,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4260,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1282,(R Z5297 u127 127),Z1282,Z1282⟩,⟨Z2187,Z5972,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z7053,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z703,Z4579,Z703,Z703⟩,⟨Z1497,(R Z5438 u96 96),Z1497,Z1497⟩,⟨(R u126 Z2393 126),Z6392,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z7421,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7740,(R u1 Z44 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z4989 u96 96),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1847 100),(R Z5618 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,Z6789,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1119,(R Z5155 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z5794,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z6918,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z590 76),Z4332,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1346,(R Z5326 u127 127),Z1346,Z1346⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨Z3106,Z7086,Z3106,Z3106⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4663,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1566,Z5488,Z1566,Z1566⟩,⟨(R Z2448 u127 127),Z6456,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3469,Z7503,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3739,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z985,Z5040,Z985,Z985⟩,⟨Z1876,(R Z5634 u96 96),Z1876,Z1876⟩,⟨(R Z2692 u36 36),Z6811,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4128 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5184 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2080 104),(R Z5831 u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2907 104),Z6937,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z635,Z4412,Z635,Z635⟩,⟨Z1385,Z5386,Z1385,Z1385⟩,⟨(R u76 Z2281 76),Z6160,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3208 126),Z7141,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z799,Z4711,Z799,Z799⟩,⟨(R u64 Z1616 64),(R Z5515 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2503 u128 128),Z6548,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3522,Z7554,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z268,Z3792,Z268,Z268⟩,⟨Z1056,(R Z5073 u84 84),Z1056,Z1056⟩,⟨Z1922,(R (R Z5651 u96 96) u127 127),Z1922,Z1922⟩,⟨(R Z2745 u61 61),Z6839,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4191,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5231,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2131,Z5853,Z2131,Z2131⟩,⟨(R u121 Z2954 121),Z6969,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z679,(R Z4455 u96 96),Z679,Z679⟩,⟨Z1424,(R Z5418 u96 96),Z1424,Z1424⟩,⟨Z2334,Z6300,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7328,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z864,(R Z4919 u84 84),Z864,Z864⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6652,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,Z7593,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7603,(R u1 Z6 1)⟩,⟨Z879,Z4931,Z879,Z879⟩,⟨(R Z1734 u36 36),(R Z5571 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2596,Z6708,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3805,Z294,Z294⟩,⟨(R Z1073 u87 87),(R Z5088 u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5732,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2764,Z6847,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4231,Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z5240 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6990,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z689,(R Z4464 u96 96),Z689,Z689⟩,⟨Z1461,Z5425,Z1461,Z1461⟩,⟨Z2345,Z6324,Z2345,Z2345⟩,⟨Z3339,Z7358,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7688,(R u65 Z32 65)⟩,⟨(R Z916 u84 84),Z4972,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1788 u36 36),(R Z5605 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,Z6746,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z318 71),Z3861,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1106,(R (R Z5119 u84 84) u96 96),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z5761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,Z6890,Z2821,Z2821⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),Z4292,(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5309 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2220,Z5992,Z2220,Z2220⟩,⟨(R u57 Z3033 57),Z7059,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4624,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),Z5457,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2407,Z6410,Z2407,Z2407⟩,⟨Z3412,Z7444,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7830,(R u65 Z66 65)⟩,⟨Z974,Z5019,Z974,Z974⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5623 u96 96),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2665,Z6796,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,(R Z5165 u84 84),Z1126,Z1126⟩,⟨(R u104 Z2064 104),(R Z5806 u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2857,Z6923,Z2857,Z2857⟩⟩,⟨⟨Z609,(R Z4367 u127 127),Z609,Z609⟩,⟨(R Z1364 u11 11),(R Z5345 u96 96),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6076,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3121,Z7096,Z3121,Z3121⟩⟩,⟨⟨Z773,Z4680,Z773,Z773⟩,⟨Z1579,(R Z5502 u127 127),Z1579,Z1579⟩,⟨(R Z2453 u127 127),Z6484,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3498,Z7520,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z990,Z5052,Z990,Z990⟩,⟨Z1895,(R Z5639 u96 96),Z1895,Z1895⟩,⟨(R u100 Z2698 100),Z6818,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4147 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R Z5190 u84 84),Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2916 104),Z6950,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z649,(R Z4428 u96 96),Z649,Z649⟩,⟨Z1395,(R Z5396 u127 127),Z1395,Z1395⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6248,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 Z3221 64),Z7295,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4723,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5520 u96 96) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6576,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z7567,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7630,(R u1 Z15 1)⟩,⟨Z895,(R Z4939 u96 96),Z895,Z895⟩,⟨(R u100 Z1740 100),Z5578,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2608,Z6716,Z2608,Z2608⟩⟩,⟨⟨Z298,Z3818,Z298,Z298⟩,⟨Z1077,(R Z5100 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1953 104),Z5739,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2770,Z6856,Z2770,Z2770⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z4243,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u121 Z1270 121),(R Z5245 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z5867 u127 127),Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z693,Z4536,Z693,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),Z5429,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6348,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7696,(R u1 Z36 1)⟩,⟨Z940,(R Z4981 u96 96),Z940,Z940⟩,⟨(R u100 Z1792 100),(R Z5610 u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2648,Z6770,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1110,(R (R Z5124 u84 84) u96 96),Z1110,Z1110⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5773 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2828,Z6894,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z583 76),Z4308,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1336,(R Z5314 u96 96),Z1336,Z1336⟩,⟨(R u75 Z2230 75),Z6020,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z3048 121),Z7068,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4636,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5472 u127 127),Z1553,Z1553⟩,⟨Z2426,Z6424,Z2426,Z2426⟩,⟨Z3443,Z7475,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,(R Z5028 u127 127),Z978,Z978⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5627 u96 96),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z368 71),Z4111,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2070 104),(R Z5816 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6928,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z623,(R Z4372 u96 96),Z623,Z623⟩,⟨Z1372,(R Z5349 u96 96),Z1372,Z1372⟩,⟨(R u76 Z2272 76),Z6100,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7114,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z782,(R Z4691 u127 127),Z782,Z782⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5507 u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u64 Z2473 64),Z6500,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3505,Z7529,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5060 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1903,(R Z5643 u96 96),Z1903,Z1903⟩,⟨(R u100 Z2706 100),Z6825,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4172 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1203,(R Z5207 u127 127),Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2926 u128 128),Z6956,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z653,(R Z4433 u96 96),Z653,Z653⟩,⟨Z1401,(R Z5402 u127 127),Z1401,Z1401⟩,⟨Z2310,Z6264,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7301,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4732 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5540,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6596,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,Z7582,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7634,(R u65 Z20 65)⟩,⟨Z908,Z4952,Z908,Z908⟩,⟨(R u100 Z1750 100),(R Z5583 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3824,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R Z5107 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z1965 104),Z5745,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2806 126),Z6879,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4252 u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u121 Z1277 121),(R Z5276 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,(R Z5872 u127 127),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7024,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z700,(R Z4551 u127 127),Z700,Z700⟩,⟨Z1487,(R Z5435 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6368,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7413,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7735,(R u1 Z40 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z4985 u96 96),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1817 u67 67),(R Z5615 u96 96),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2656,Z6779,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),(R Z4052 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,(R Z5146 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5788 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z6899,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z587 76),(R Z4319 u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1340,Z5322,Z1340,Z1340⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z3071,Z7073,Z3071,Z3071⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4648 u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1557,Z5484,Z1557,Z1557⟩,⟨Z2432,Z6444,Z2432,Z2432⟩,⟨Z3455,Z7498,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5036,Z982,Z982⟩,⟨Z1871,(R (R Z5631 u96 96) u127 127),Z1871,Z1871⟩,⟨Z2681,Z6807,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),(R Z4123 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5826,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2885,Z6933,Z2885,Z2885⟩⟩,⟨⟨Z629,Z4404,Z629,Z629⟩,⟨(R u75 Z1379 75),(R Z5381 u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u76 Z2278 76),Z6136,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3204 126),Z7133,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4704,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1612,(R Z5512 u96 96),Z1612,Z1612⟩,⟨(R u104 Z2485 104),Z6528,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3517,Z7539,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,⟨Z1047,(R Z5069 u84 84),Z1047,Z1047⟩,⟨Z1919,(R Z5648 u96 96),Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z6835,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4184 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1224,(R Z5221 u127 127),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6962,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4447 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1409,(R Z5414 u127 127),Z1409,Z1409⟩,⟨(R (R Z2320 u46 46) u61 61),Z6288,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7316,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4908 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z5558 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6632,Z2556,Z2556⟩,⟨Z3566,Z7589,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7646,(R u65 Z28 65)⟩,⟨(R Z912 u84 84),(R Z4965 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1757,(R Z5599 u96 96),Z1757,Z1757⟩,⟨Z2632,Z6733,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5113 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z6886,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4263 u96 96),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1288,Z5300,Z1288,Z1288⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z7054,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z704,Z4584,Z704,Z704⟩,⟨Z1498,(R Z5439 u96 96),Z1498,Z1498⟩,⟨(R u126 Z2394 126),Z6396,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,Z7428,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,Z7748,(R u65 Z62 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z4990 u96 96) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u100 Z1848 100),(R Z5619 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2661,Z6791,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R (R Z5156 u84 84) u127 127),Z1121,Z1121⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5795 u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2850,Z6919,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z598 76),Z4343,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1348,(R Z5327 u96 96),Z1348,Z1348⟩,⟨Z2248,Z6052,Z2248,Z2248⟩,⟨Z3117,Z7088,Z3117,Z3117⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4668,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1572,Z5492,Z1572,Z1572⟩,⟨Z2449,Z6460,Z2449,Z2449⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3741,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,(R Z5041 u127 127),Z986,Z986⟩,⟨Z1879,(R Z5635 u96 96),Z1879,Z1879⟩,⟨Z2693,Z6812,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),(R Z4132 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨Z2908,Z6939,Z2908,Z2908⟩⟩,⟨⟨Z641,Z4416,Z641,Z641⟩,⟨(R u75 Z1386 75),(R Z5389 u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u100 Z2282 100),Z6168,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3209 126),Z7145,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z802 76),Z4712,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1623,(R Z5516 u96 96),Z1623,Z1623⟩,⟨Z2507,Z6560,Z2507,Z2507⟩,⟨Z3527,Z7555,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z269,Z3793,Z269,Z269⟩,⟨Z1058,(R (R Z5075 u84 84) u96 96),Z1058,Z1058⟩,⟨Z1923,(R (R Z5652 u96 96) u127 127),Z1923,Z1923⟩,⟨Z2755,Z6841,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z480 76),Z4200,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5234 u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2136,(R Z5856 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z6970,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z680,(R Z4456 u96 96),Z680,Z680⟩,⟨(R u76 Z1430 76),Z5421,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z6304,Z2336,Z2336⟩,⟨Z3318,Z7334,Z3318,Z3318⟩⟩,⟨⟨Z866,(R (R Z4920 u84 84) u127 127),Z866,Z866⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),Z6664,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,Z7594,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7615,(R u1 Z7 1)⟩,⟨Z882,Z4932,Z882,Z882⟩,⟨(R Z1735 u36 36),Z5572,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2602,Z6712,Z2602,Z2602⟩⟩,⟨⟨Z295,Z3806,Z295,Z295⟩,⟨Z1074,(R (R Z5089 u84 84) u96 96),Z1074,Z1074⟩,⟨(R (R Z1949 u46 46) u54 54),Z5734,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2766,Z6849,Z2766,Z2766⟩⟩,⟨⟨(R u76 (R u75 Z520 75) 76),Z4232,(R u76 (R u75 Z520 75) 76),(R u76 (R u75 Z520 75) 76)⟩,⟨(R u57 Z1248 57),(R Z5241 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5863,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6992,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z690,(R (R Z4467 u96 96) u127 127),Z690,Z690⟩,⟨(R (R Z1469 u30 30) u61 61),Z5426,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2346,Z6328,Z2346,Z2346⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7690,(R u65 Z33 65)⟩,⟨Z917,Z4975,Z917,Z917⟩,⟨(R Z1789 u36 36),(R Z5606 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6764,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R (R Z5120 u84 84) u96 96),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5767 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6891,Z2825,Z2825⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),Z4296,(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R u75 Z2222 75),Z5996,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u57 Z3034 57),Z7061,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4632,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R Z5463 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6412,Z2413,Z2413⟩,⟨Z3413,Z7449,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z7831,(R u65 Z67 65)⟩,⟨Z975,(R Z5020 u127 127),Z975,Z975⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5624 u96 96) u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2666,Z6797,Z2666,Z2666⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4100,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1127,(R Z5167 u84 84),Z1127,Z1127⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5810 u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2872 u127 127),Z6924,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z615,(R Z4368 u127 127),Z615,Z615⟩,⟨(R Z1365 u11 11),(R Z5346 u96 96),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨(R Z3123 u128 128),Z7097,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z774,Z4683,Z774,Z774⟩,⟨Z1591,Z5504,Z1591,Z1591⟩,⟨Z2454,Z6488,Z2454,Z2454⟩,⟨Z3500,Z7522,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z991,(R Z5053 u127 127),Z991,Z991⟩,⟨Z1897,(R Z5640 u96 96),Z1897,Z1897⟩,⟨(R u100 Z2700 100),Z6819,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z440,(R Z4163 u84 84),Z440,Z440⟩,⟨Z1197,(R (R Z5191 u84 84) u127 127),Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z5839,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2917,Z6952,Z2917,Z2917⟩⟩,⟨⟨Z650,(R Z4429 u96 96),Z650,Z650⟩,⟨Z1396,Z5399,Z1396,Z1396⟩,⟨(R u76 Z2287 76),Z6252,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3231,Z7297,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z823 1),Z4724,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6580,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7568,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7631,(R u1 Z16 1)⟩,⟨Z897,Z4946,Z897,Z897⟩,⟨(R u100 Z1741 100),(R Z5580 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2610,Z6718,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z302 7),Z3821,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R (R Z5101 u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z5741,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2771,Z6863,Z2771,Z2771⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4244,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨(R u121 Z1271 121),(R (R Z5246 u96 96) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R Z5868 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2964 121),Z7005,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z695,Z4539,Z695,Z695⟩,⟨Z1475,(R Z5430 u127 127),Z1475,Z1475⟩,⟨(R u126 Z2382 126),Z6352,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7407,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7701,(R u1 Z37 1)⟩,⟨Z942,(R Z4982 u96 96),Z942,Z942⟩,⟨(R u100 Z1793 100),(R Z5611 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2649,Z6772,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z331 71),Z3898,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R (R Z5125 u84 84) u96 96),Z1112,Z1112⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5778 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z584 76),(R Z4311 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1337,Z5317,Z1337,Z1337⟩,⟨(R u75 Z2233 75),Z6024,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z3058 121),Z7069,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4639,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1554,Z5477,Z1554,Z1554⟩,⟨Z2427,Z6428,Z2427,Z2427⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,Z5029,Z979,Z979⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5628 u96 96),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2673,Z6804,Z2673,Z2673⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4116,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1137 7),(R Z5176 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2071 104),Z5818,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6930,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z625,Z4392,Z625,Z625⟩,⟨(R u75 Z1373 75),(R Z5350 u96 96),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2274,Z6108,Z2274,Z2274⟩,⟨(R u126 Z3197 126),Z7124,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4692 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5508 u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6508,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3506,Z7530,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5066 u84 84),Z1032,Z1032⟩,⟨Z1905,(R Z5644 u96 96),Z1905,Z1905⟩,⟨(R u100 Z2709 100),Z6829,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4176 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1205,Z5208,Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R Z5846 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z6957,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,(R Z4440 u96 96),Z654,Z654⟩,⟨Z1403,(R Z5407 u127 127),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z6268,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7303,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4904 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6600,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7637,(R u65 Z21 65)⟩,⟨Z909,(R Z4953 u96 96),Z909,Z909⟩,⟨(R u100 Z1752 100),(R Z5585 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,Z6727,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),Z3825,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5108 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),(R Z5746 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2807 126),Z6881,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4256,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1279 121),(R Z5284 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z5956,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7025,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z701,Z4567,Z701,Z701⟩,⟨Z1495,(R Z5436 u96 96),Z1495,Z1495⟩,⟨(R u126 Z2390 126),Z6376,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7738,(R u1 Z41 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4987 u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5616 u96 96) u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2657,Z6780,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1116,(R Z5148 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5791,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2842,Z6900,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z588 76),(R Z4320 u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨(R u64 Z3088 64),Z7075,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1560,Z5486,Z1560,Z1560⟩,⟨Z2434,Z6448,Z2434,Z2434⟩,⟨Z3456,Z7499,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨Z983,Z5037,Z983,Z983⟩,⟨Z1873,(R Z5632 u96 96),Z1873,Z1873⟩,⟨(R Z2690 u36 36),Z6808,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4124 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u7 Z1145 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5828,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u64 Z2887 64),Z6934,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z631,Z4408,Z631,Z631⟩,⟨(R u75 Z1381 75),Z5382,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u100 Z2279 100),Z6138,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3206 126),Z7137,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4707 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,(R Z5513 u96 96),Z1614,Z1614⟩,⟨(R u104 Z2489 104),Z6532,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3519,Z7543,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z263,Z3786,Z263,Z263⟩,⟨Z1049,(R Z5071 u84 84),Z1049,Z1049⟩,⟨Z1920,(R (R Z5649 u96 96) u127 127),Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u61 61),Z6837,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z472,(R (R Z4187 u84 84) u127 127),Z472,Z472⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5222 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5851 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2950 121),Z6965,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4448 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1412,(R Z5416 u127 127),Z1412,Z1412⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7322,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5559,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6644,Z2560,Z2560⟩,⟨Z3568,Z7590,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7656,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z4966 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,(R Z5601 u96 96),Z1763,Z1763⟩,⟨Z2635,Z6735,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5114 u84 84) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5751 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4264 u96 96),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5302 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7055,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z705,(R Z4587 u127 127),Z705,Z705⟩,⟨Z1499,(R Z5440 u96 96),Z1499,Z1499⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3386,Z7430,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,Z7753,(R u65 Z63 65)⟩,⟨Z971,(R Z5011 u127 127),Z971,Z971⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5620 u96 96),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2662,Z6793,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z342 7),Z4067,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1123,(R Z5158 u84 84),Z1123,Z1123⟩,⟨(R u104 Z2058 104),Z5796,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2851,Z6920,Z2851,Z2851⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨Z1352,(R Z5342 u96 96),Z1352,Z1352⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,⟨(R Z3118 u128 128),Z7091,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4671 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,(R Z5493 u127 127),Z1574,Z1574⟩,⟨(R Z2450 u127 127),Z6468,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3471,Z7512,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3750,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z987,(R Z5046 u127 127),Z987,Z987⟩,⟨Z1885,(R Z5636 u96 96),Z1885,Z1885⟩,⟨Z2694,Z6815,Z2694,Z2694⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4136 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1182,(R Z5187 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5834 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2910 104),Z6940,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z644,(R Z4419 u127 127),Z644,Z644⟩,⟨(R u75 Z1387 75),Z5390,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6236,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7149,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z808 u96 96),Z4716,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u64 Z1625 64),(R Z5517 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2509 57),Z6564,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7562,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z270,Z3799,Z270,Z270⟩,⟨Z1067,(R Z5081 u84 84),Z1067,Z1067⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨Z2757,Z6842,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z481 76),(R Z4203 u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5236 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2140,Z5858,Z2140,Z2140⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z681,(R Z4459 u96 96),Z681,Z681⟩,⟨(R u76 Z1436 76),Z5422,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2339,Z6308,Z2339,Z2339⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨Z875,Z4921,Z875,Z875⟩,⟨Z1712,(R Z5565 u127 127),Z1712,Z1712⟩,⟨(R Z2584 u58 58),Z6668,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,Z7595,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32438 ok32438)
