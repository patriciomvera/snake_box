import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s17745 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1103490771497566246) (lf 155659) (lf 155659)) (node (lf 15235375299) (lf 882796790993518630) (lf 15235375299) (lf 15235375299)) (lf 15772237994) (lf 963856090218020892)) (node (node (lf 112710479093893) (lf 936823494652723208) (lf 112710479093893) (lf 112710479093893)) (lf 44535388921925) (lf 3211543) (lf 128649974775860)) (node (node (lf 85232590831888008332066826) (lf 7674521151578461880332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1531270608053633044) (lf 3514795) (lf 1053959967663112264)) (node (node (lf 7046832167) (lf 7305658333195195957270) (lf 7046832167) (lf 7046832167)) (lf 6913040483) (lf 954875280517398604) (lf 125352379449440))) (node (node (node (lf 1335443) (lf 1103496271203270726) (lf 1335443) (lf 1335443)) (node (lf 1026932878448541828) (lf 891820483057057840) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 679987) (lf 94562832269356)) (node (node (lf 2214731789) (lf 7453232278088559411208) (lf 2214731789) (lf 2214731789)) (lf 990906280989769924) (lf 3309873) (lf 112158239719478)) (node (node (lf 120956816408716) (lf 6272640659568023879692) (lf 120956816408716) (lf 120956816408716)) (lf 47834326425623) (lf 3342703) (lf 954875279242330188)) (node (node (lf 26941055131685) (lf 6272631660065350516762) (lf 26941055131685) (lf 26941055131685)) (lf 1603338648727093284) (lf 125353386082400) (lf 1103464381204840456))) (node (node (node (lf 11074183301) (lf 7969624018563054534664) (lf 11074183301) (lf 11074183301)) (node (lf 40136939708425) (lf 7969930297422576746566) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 981879284820557868)) (node (node (lf 12013707411) (lf 7453367386077380771848) (lf 12013707411) (lf 12013707411)) (lf 1712209) (lf 3350935) (lf 126451891093558)) (node (node (lf 12013854883) (lf 6272586620770541846548) (lf 12013854883) (lf 12013854883)) (lf 53332287332425) (lf 3383707) (lf 981901275053113428)) (node (node (lf 3288719405) (lf 1044926379994693664) (lf 3288719405) (lf 3288719405)) (lf 128108608413863) (lf 131950456012912) (lf 134699569905676))) (node (node (node (lf 352267) (lf 6124994647185017716744) (lf 352267) (lf 352267)) (lf 57730333745161) (lf 3383707) (lf 117653516124212)) (node (node (lf 954848892909928580) (lf 972852293685411848) (lf 954848892909928580) (lf 954848892909928580)) (lf 1728595) (lf 3342673) (lf 8053850170)) (node (node (lf 1026915284114751620) (lf 936830091722620948) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14832853205) (lf 94567328907308) (lf 1026938370838528086)) (node (node (lf 1396180759362289686) (lf 7674611236765148987428) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 8121032805) (lf 85768349859868) (lf 1103490770423824406)))) (node (node (node (node (lf 1106053) (lf 134703328297008) (lf 1106053) (lf 1106053)) (node (lf 46734412161093) (lf 1044926379994775590) (lf 46734412161093) (lf 46734412161093)) (lf 13503521126143398363182) (lf 1035913683048071196)) (node (node (lf 7527046280383705464964) (lf 6125057697579801018376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1495239061920104460) (lf 3326231) (lf 126451891093556)) (node (node (lf 119857170497674) (lf 7231817308207136849932) (lf 119857170497674) (lf 119857170497674)) (lf 121510599237829) (lf 3457381) (lf 125351037239368)) (node (node (lf 7046733833) (lf 891795194289455126) (lf 7046733833) (lf 7046733833)) (lf 15772459235) (lf 112158239719435) (lf 1080992560946430048))) (node (node (node (lf 872488965) (lf 1103509466014089296) (lf 872488965) (lf 872488965)) (node (lf 47833655337027) (lf 972886377069330480) (lf 47833655337027) (lf 47833655337027)) (lf 2007219) (lf 94564442914860)) (node (node (lf 3288604689) (lf 747672312316477448) (lf 3288604689) (lf 3288604689)) (lf 5436465227) (lf 3473717) (lf 116556286296118)) (node (node (lf 2080595991) (lf 7674593209172499939340) (lf 2080595991) (lf 2080595991)) (lf 14564384967) (lf 3424627) (lf 1026932871938179148)) (node (node (lf 1351104630041640972) (lf 7305793443383040573466) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 128108474179749) (lf 131950455947360) (lf 1103473177297993736))) (node (node (node (lf 73735) (lf 666607513789169672) (lf 73735) (lf 73735)) (node (lf 57730333745223) (lf 8560262142076933308496) (lf 57730333745223) (lf 57730333745223)) (lf 991345) (lf 1080958476085887020)) (node (node (lf 14161207443) (lf 882780301137838088) (lf 14161207443) (lf 14161207443)) (lf 62128917192781) (lf 3260743) (lf 6443040826)) (node (node (lf 8338730055520019054755) (lf 747678904554356756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564384981) (lf 9060483083) (lf 1080980466318442580)) (node (node (lf 1466419) (lf 891820483057057824) (lf 1466419) (lf 1466419)) (lf 127558852591782) (lf 774704901438930972) (lf 1103490769752735756))) (node (node (node (lf 1400971) (lf 7674521149379438624776) (lf 1400971) (lf 1400971)) (lf 58829979623499) (lf 3244301) (lf 8053653556)) (node (node (lf 14429642899) (lf 6051198665889813790732) (lf 14429642899) (lf 14429642899)) (lf 5839151171) (lf 3473749) (lf 131949449314362)) (node (node (lf 6912663591) (lf 8560181044298291658772) (lf 6912663591) (lf 6912663591)) (lf 14832803997) (lf 9329115188) (lf 1026940568519573594)) (node (node (lf 1414162721943142426) (lf 972867685371478052) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7584161865) (lf 954848888547246108) (lf 134701314785312)))) (node (node (node (node (lf 1597573) (lf 134705744511024) (lf 1597573) (lf 1597573)) (node (lf 117111747289283) (lf 882796793812254758) (lf 117111747289283) (lf 117111747289283)) (lf 16175136976) (lf 1026906485001322524)) (node (node (lf 647215) (lf 7453223270889304653832) (lf 647215) (lf 647215)) (lf 121510062301387) (lf 3211553) (lf 6442926134)) (node (node (lf 15944730714125) (lf 747674506507845644) (lf 15944730714125) (lf 15944730714125)) (lf 9003002018649834406084) (lf 3457383) (lf 8053850184)) (node (node (lf 1400875) (lf 7674755344256643710998) (lf 1400875) (lf 1400875)) (lf 15504007363) (lf 116556286296075) (lf 1035953266674679908))) (node (node (node (lf 2483200005) (lf 5682227753418909384712) (lf 2483200005) (lf 2483200005)) (node (lf 98531217821735768159698950) (lf 7674737355146901635140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 134155586912434) (lf 94566053642284)) (node (node (lf 14026940557) (lf 7453250292487068925960) (lf 14026940557) (lf 14026940557)) (lf 7449731147) (lf 3408183) (lf 119853210615862)) (node (node (lf 1297089471455674384) (lf 891789696731316236) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 972895731106496662) (lf 3408249) (lf 112158239883340)) (node (node (lf 11611226252) (lf 8560226083593100328986) (lf 11611226252) (lf 11611226252)) (lf 1099005867796758692) (lf 8053850123) (lf 1103492968507588616))) (node (node (node (lf 1122439) (lf 7305577260705321746440) (lf 1122439) (lf 1122439)) (lf 57729796874309) (lf 3195139) (lf 1053936878858616876)) (node (node (lf 46732801187861) (lf 8560181037701221892104) (lf 46732801187861) (lf 46732801187861)) (lf 101553901350691461298487312) (lf 3162443) (lf 1026937269984591930)) (node (node (lf 6778429477) (lf 7674584206371291693076) (lf 6778429477) (lf 6778429477)) (lf 190221619183642) (lf 85771235524636) (lf 1053958869091172436)) (node (node (lf 3959873587) (lf 6272640672762163413028) (lf 3959873587) (lf 3959873587)) (lf 57731273498697) (lf 774704905868115996) (lf 1103473178103300116))) (node (node (node (lf 80999653353768227677749252) (lf 7453178234893030866952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 129207314784459) (lf 3244303) (lf 116554675683380)) (node (node (lf 1777815) (lf 7231790286609372577804) (lf 1777815) (lf 1777815)) (lf 14295916691) (lf 3490135) (lf 963886874261880904)) (node (node (lf 11208507526) (lf 1044916484793237524) (lf 11208507526) (lf 11208507526)) (lf 1794255) (lf 128652189450298) (lf 119854821277786)) (node (node (lf 13356277955) (lf 7674737337554715590692) (lf 13356277955) (lf 13356277955)) (lf 15638249700) (lf 918820092333621276) (lf 1103473179177041956)))) (node (node (node (node (lf 1597575) (lf 1103496271069052996) (lf 1597575) (lf 1597575)) (node (lf 125907840311429) (lf 7969903258232626429990) (lf 125907840311429) (lf 125907840311429)) (lf 974931) (lf 94562832252972)) (node (node (lf 1695889) (lf 6272640657369000624136) (lf 1695889) (lf 1695889)) (lf 121510062301381) (lf 3457321) (lf 117653516124214)) (node (node (lf 121506572230797) (lf 972854491231813644) (lf 121506572230797) (lf 121506572230797)) (lf 9003002018649834291348) (lf 3457387) (lf 126451891093576)) (node (node (lf 128654404575370) (lf 765696601867157530) (lf 128654404575370) (lf 128654404575370)) (lf 1876069) (lf 117657073287254) (lf 1080990362460094566))) (node (node (node (lf 13221568645) (lf 7231754255613330292744) (lf 13221568645) (lf 13221568645)) (node (lf 1035945575865442438) (lf 7969930296323065118788) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147479) (lf 954857687056285740)) (node (node (lf 1543675923) (lf 936823494652854280) (lf 1543675923) (lf 1543675923)) (lf 1712335) (lf 3440955) (lf 128649974775862)) (node (node (lf 11476967587) (lf 7969885229540465754124) (lf 11476967587) (lf 11476967587)) (lf 66526426882133) (lf 3539321) (lf 963886874932985940)) (node (node (lf 3288719399) (lf 91262686642208) (lf 3288719399) (lf 3288719399)) (lf 65427854647335) (lf 126452897874022) (lf 134699302109192))) (node (node (node (lf 9740205138888510980100) (lf 8559955857719852957704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 57729259970569) (lf 3326211) (lf 6442926132)) (node (node (lf 14295408787) (lf 7969930263337716285448) (lf 14295408787) (lf 14295408787)) (lf 131955422773452) (lf 3457357) (lf 125351037239354)) (node (node (lf 94569074278532) (lf 8560036929110215540756) (lf 94569074278532) (lf 94569074278532)) (lf 121510733373595) (lf 85770967646236) (lf 1035945568885276758)) (node (node (lf 1387137825643986964) (lf 7969741127546529169444) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8121032807) (lf 85769960456220) (lf 1103500665894404116))) (node (node (node (lf 95118293082253) (lf 74770012176392) (lf 95118293082253) (lf 95118293082253)) (lf 8634058124478226456714) (lf 3178773) (lf 119853210615860)) (node (node (lf 118757323341960) (lf 7969660049559096819724) (lf 118757323341960) (lf 118757323341960)) (lf 8043744303020015894674) (lf 3490139) (lf 1080980466318344264)) (node (node (lf 3288653861) (lf 882787994900365334) (lf 3288653861) (lf 3288653861)) (lf 6510288929) (lf 9060483144) (lf 1080983765390327898)) (node (node (lf 13624729795) (lf 936838889829171236) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 8486457122796149047324) (lf 1103500666968145956))))) (node (node (node (node (node (lf 548875) (lf 1103500667102363686) (lf 548875) (lf 548875)) (node (lf 8338874188302428700867) (lf 891803990382477350) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 129207784521898) (lf 981870487116922908)) (node (node (lf 112711552966797) (lf 972852292208558088) (lf 112711552966797) (lf 112711552966797)) (lf 42336231399437) (lf 3227927) (lf 131948912312372)) (node (node (lf 85772310036618) (lf 6051225687487578062860) (lf 85772310036618) (lf 85772310036618)) (lf 1531272257522401300) (lf 3375461) (lf 117655797940296)) (node (node (lf 7046750217) (lf 7674593214670058078230) (lf 7046750217) (lf 7046750217)) (lf 7181475939) (lf 981896878281670732) (lf 1053968763756265568))) (node (node (node (lf 1597587) (lf 1103500669249847366) (lf 1597587) (lf 1597587)) (node (lf 1026937276495052932) (lf 909834881834975280) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1666396739890462770) (lf 94564442882092)) (node (node (lf 3288473613) (lf 7674593206973476683784) (lf 3288473613) (lf 3288473613)) (lf 936861435992506508) (lf 3375413) (lf 963886874261880886)) (node (node (lf 120956816359564) (lf 7231871351402665394188) (lf 120956816359564) (lf 120956816359564)) (lf 65426780905495) (lf 3482023) (lf 963882476886474828)) (node (node (lf 26941055131661) (lf 7305658335394219212826) (lf 26941055131661) (lf 26941055131661)) (lf 128108474425541) (lf 125351037239307) (lf 1103466580228128776))) (node (node (node (lf 13221666949) (lf 630578722004631560) (lf 13221666949) (lf 13221666949)) (node (lf 48933703852103) (lf 8560226107782356140102) (lf 48933703852103) (lf 48933703852103)) (lf 1693419988264484952) (lf 1026915279752134700)) (node (node (lf 14161191059) (lf 7674728314962298044424) (lf 14161191059) (lf 14161191059)) (lf 53331750412361) (lf 3547567) (lf 128650914381878)) (node (node (lf 15235080355) (lf 7231817312605183361044) (lf 15235080355) (lf 15235080355)) (lf 66526963769429) (lf 85770966892555) (lf 1026937269984690260)) (node (node (lf 3288702993) (lf 107756703318048) (lf 3288702993) (lf 3288702993)) (lf 127558852821190) (lf 131949449314315) (lf 1103472078054785036))) (node (node (node (lf 614411) (lf 7231799291609604079624) (lf 614411) (lf 614411)) (lf 99135754527527676485877828) (lf 3227913) (lf 6443040820)) (node (node (lf 1237015) (lf 5534689831825006821388) (lf 1237015) (lf 1237015)) (lf 5839167571) (lf 3375445) (lf 125352379449402)) (node (node (lf 125355869642884) (lf 7305793440084505690132) (lf 125355869642884) (lf 125355869642884)) (lf 14832853197) (lf 94567329103916) (lf 1035945570093285462)) (node (node (lf 11437512780695877238806) (lf 882795691481890852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7047258185) (lf 1035913683047727132) (lf 1103509462121775126)))) (node (node (node (node (lf 1138821) (lf 134703462531120) (lf 1138821) (lf 1138821)) (node (lf 55530505183301) (lf 7305793449980110340134) (lf 55530505183301) (lf 55530505183301)) (lf 1974385) (lf 1053928081825988636)) (node (node (lf 7527046286980976582794) (lf 6272631650169745866760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1495237412451287052) (lf 3162395) (lf 128650914381876)) (node (node (lf 1286173) (lf 7305604284502109274124) (lf 1286173) (lf 1286173)) (lf 121510599237781) (lf 3506533) (lf 126450683084872)) (node (node (lf 7046832137) (lf 972859988790083606) (lf 7046832137) (lf 7046832137)) (lf 15369789635) (lf 112159515148364) (lf 128650914381920))) (node (node (node (lf 1409359877) (lf 1103509466550960216) (lf 1409359877) (lf 1409359877)) (node (lf 47834058006599) (lf 1044943972181000240) (lf 47834058006599) (lf 47834058006599)) (lf 1859795) (lf 94566053527596)) (node (node (lf 5436088337) (lf 765686706665242632) (lf 5436088337) (lf 5436088337)) (lf 5436465223) (lf 3506485) (lf 117654187327542)) (node (node (lf 53328528777233) (lf 8560036924712169029644) (lf 53328528777233) (lf 53328528777233)) (lf 14564384919) (lf 3506547) (lf 1035940071327137868)) (node (node (lf 95119232770189) (lf 7674728324857902694426) (lf 95119232770189) (lf 95119232770189)) (lf 1099005867797004484) (lf 131948912312331) (lf 134699301601288))) (node (node (node (lf 188423) (lf 6124985639985762959368) (lf 188423) (lf 188423)) (node (lf 48933166964745) (lf 1044953868188581976) (lf 48933166964745) (lf 48933166964745)) (lf 991329) (lf 94566053838892)) (node (node (lf 12013756563) (lf 7453376393276635529224) (lf 12013756563) (lf 12013756563)) (lf 62128917192777) (lf 3342663) (lf 8053653562)) (node (node (lf 1351717) (lf 765693303332274196) (lf 1351717) (lf 1351717)) (lf 14564376788) (lf 126452897726475) (lf 116556286394452)) (node (node (lf 3691421747) (lf 936856480001851424) (lf 3691421747) (lf 3691421747)) (lf 127008761233574) (lf 7822194192156302082076) (lf 1103496267310956556))) (node (node (node (lf 1663115) (lf 7969669054559328321544) (lf 1663115) (lf 1663115)) (lf 99739700883462732043010058) (lf 3260685) (lf 112156629106740)) (node (node (lf 117657878806662) (lf 6124985642184786214924) (lf 117657878806662) (lf 117657878806662)) (lf 14430150867) (lf 3490133) (lf 954875276826345544)) (node (node (lf 30239724199971) (lf 7674755343157132083220) (lf 30239724199971) (lf 30239724199971)) (lf 14832738461) (lf 9328918582) (lf 1035947767908532314)) (node (node (lf 4765294659) (lf 1044925280483147812) (lf 4765294659) (lf 4765294659)) (lf 8121032777) (lf 85768350007324) (lf 16442064928)))) (node (node (node (node (lf 1138823) (lf 16442572848) (lf 1138823) (lf 1138823)) (node (lf 125908377182403) (lf 7674737338654227218470) (lf 125908377182403) (lf 125908377182403)) (lf 1974504) (lf 1035913684256079900)) (node (node (lf 81605370723245044590002182) (lf 7969732104954111623176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 114912724082829) (lf 3244321) (lf 8053538870)) (node (node (lf 18143888187405) (lf 765688905285763084) (lf 18143888187405) (lf 18143888187405)) (lf 9003002018649834406036) (lf 3359083) (lf 1035953265466703944)) (node (node (lf 58827831877675) (lf 8560226081394077073430) (lf 58827831877675) (lf 58827831877675)) (lf 15504007331) (lf 116557561659476) (lf 1053967665184194660))) (node (node (node (lf 4630683653) (lf 630578716770140168) (lf 4630683653) (lf 4630683653)) (node (lf 127008023109831) (lf 7969885260326791331908) (lf 127008023109831) (lf 127008023109831)) (lf 2007269) (lf 918828888426643500)) (node (node (lf 14026940553) (lf 882780298319101960) (lf 14026940553) (lf 14026940553)) (lf 7449731143) (lf 3522871) (lf 119854821228598)) (node (node (lf 2617548835) (lf 7305793435686459179020) (lf 2617548835) (lf 2617548835)) (lf 1777753) (lf 3449251) (lf 1026932873280389196)) (node (node (lf 95119165653132) (lf 747687700647411744) (lf 95119165653132) (lf 95119165653132)) (lf 57731273252903) (lf 9329115232) (lf 1103496267042521096))) (node (node (node (lf 1237127) (lf 7453151213295266594824) (lf 1237127) (lf 1237127)) (lf 44535120437257) (lf 3227907) (lf 1080958476622889004)) (node (node (lf 10182836931262867980292) (lf 891787500392595464) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101553901350691461298454544) (lf 3195211) (lf 116556286296122)) (node (node (lf 55528894341157) (lf 7231871355800711905300) (lf 55528894341157) (lf 55528894341157)) (lf 190221619118106) (lf 954848891969896476) (lf 1080980466855444564)) (node (node (lf 12013813906) (lf 747687701318516772) (lf 12013813906) (lf 12013813906)) (lf 7047274597) (lf 954848888547082268) (lf 134700106907668))) (node (node (node (lf 81000833945388945089052676) (lf 7674539163777948139528) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 129206509461699) (lf 3260687) (lf 116556286296116)) (node (node (lf 1220745) (lf 7305577262904345001996) (lf 1220745) (lf 1220745)) (lf 14698602707) (lf 3359067) (lf 116554675683400)) (node (node (lf 126455045701766) (lf 7231817313704694988822) (lf 126455045701766) (lf 126455045701766)) (lf 1761487) (lf 8053538827) (lf 1026940569861783642)) (node (node (lf 13624713411) (lf 7969885242734605287460) (lf 13624713411) (lf 13624713411)) (lf 16108036326) (lf 918820093944234012) (lf 134701180649508)))) (node (node (node (node (lf 1204363) (lf 1103500669115629636) (lf 1204363) (lf 1204363)) (node (lf 125908377182341) (lf 7969930279830390702118) (lf 125908377182341) (lf 125908377182341)) (lf 974899) (lf 94564442865708)) (node (node (lf 1695883) (lf 747672308155727880) (lf 1695883) (lf 1695883)) (lf 114912724033677) (lf 3375405) (lf 6443040822)) (node (node (lf 121506572181645) (lf 6125057699778824273932) (lf 121506572181645) (lf 121506572181645)) (lf 1761367) (lf 3211631) (lf 128650914381896)) (node (node (lf 1053936882281627786) (lf 882790193923620890) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1603338648727339076) (lf 119856096346202) (lf 1080992561483350122))) (node (node (node (lf 10000375941) (lf 7305541231908302716936) (lf 10000375941) (lf 10000375941)) (node (lf 44535120453701) (lf 8560226106682844512324) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447) (lf 963864884700430380)) (node (node (lf 1812111379) (lf 972852292208689160) (lf 1812111379) (lf 1812111379)) (lf 13893198023) (lf 3473723) (lf 131948912312374)) (node (node (lf 12013838499) (lf 8560226075896518934540) (lf 12013838499) (lf 12013838499)) (lf 53332287348809) (lf 3187075) (lf 8412679184486756958292)) (node (node (lf 7449485359) (lf 882796790993436704) (lf 7449485359) (lf 7449485359)) (lf 108203214782563847118798886) (lf 126453166309478) (lf 1103463281961631756))) (node (node (node (lf 79174032212100) (lf 666607519023661064) (lf 79174032212100) (lf 79174032212100)) (lf 57730333810761) (lf 3350935) (lf 8053538868)) (node (node (lf 10537312389) (lf 8560226073697495678984) (lf 10537312389) (lf 10537312389)) (lf 114912791199888) (lf 3490125) (lf 126450683084858)) (node (node (lf 125355869642914) (lf 747678909386244116) (lf 125355869642914) (lf 125355869642914)) (lf 14698569931) (lf 85769960259595) (lf 1053959967663194198)) (node (node (lf 169328347742228) (lf 8560036937906308562980) (lf 169328347742228) (lf 169328347742228)) (lf 7047274569) (lf 85766739247132) (lf 1103509461987557396))) (node (node (node (lf 112710479126669) (lf 882780298318970888) (lf 112710479126669) (lf 112710479126669)) (lf 8634058123378647646346) (lf 3195157) (lf 119854821228596)) (node (node (lf 1269787) (lf 8559955859918876213260) (lf 1269787) (lf 1269787)) (lf 1744981) (lf 3539291) (lf 116556286296136)) (node (node (lf 2617548809) (lf 936831191234117654) (lf 2617548809) (lf 2617548809)) (lf 6510223393) (lf 9328918600) (lf 1035953265466703968)) (node (node (lf 14161600707) (lf 765703199339659302) (lf 14161600707) (lf 14161600707)) (lf 1630361895557480490) (lf 8634031075386093895708) (lf 1103509463061299236))))) (node (node (node (node (node (lf 548883) (lf 1103509463195516966) (lf 548883) (lf 548883)) (node (lf 1613893) (lf 909818389160394790) (lf 1613893) (lf 1613893)) (lf 61030076833871) (lf 981870488727535644)) (node (node (lf 6346382602072256233604) (lf 1044909887320227848) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 44535388872717) (lf 3277079) (lf 8053850164)) (node (node (lf 119857237680266) (lf 6125012663782550487052) (lf 119857237680266) (lf 119857237680266)) (lf 119311307530389) (lf 3391845) (lf 119853210615880)) (node (node (lf 3288637449) (lf 7969741119849947774998) (lf 3288637449) (lf 3288637449)) (lf 7181492323) (lf 112159246516300) (lf 1080990361923141728))) (node (node (node (lf 1597603) (lf 1103509465343000646) (lf 1597603) (lf 1597603)) (node (lf 8412670172895966150788) (lf 972885277557686320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007267) (lf 1026915279751790636)) (node (node (lf 2214731785) (lf 7969741112153366380552) (lf 2214731785) (lf 2214731785)) (lf 990904631520952460) (lf 3391797) (lf 116554675683382)) (node (node (lf 2214846491) (lf 7305658327697637818380) (lf 2214846491) (lf 2214846491)) (lf 12618104419557713788998) (lf 3359091) (lf 963882478497087564)) (node (node (lf 26941055082509) (lf 7453250302382673575962) (lf 26941055082509) (lf 26941055082509)) (lf 128108474425509) (lf 126452897726560) (lf 134699301470216))) (node (node (node (lf 13221798021) (lf 5534689829625983565832) (lf 13221798021) (lf 13221798021)) (node (lf 57729796874311) (lf 8560262136579375169606) (lf 57729796874311) (lf 57729796874311)) (lf 2007261) (lf 1035922479141093420)) (node (node (lf 10403111059) (lf 7969876220142187741192) (lf 10403111059) (lf 10403111059)) (lf 53331750395977) (lf 3211591) (lf 131949449314358)) (node (node (lf 12013887651) (lf 7305604288900155785236) (lf 12013887651) (lf 12013887651)) (lf 66526426865737) (lf 116557292929035) (lf 1035944469373648980)) (node (node (lf 7583703085) (lf 108856349163552) (lf 7583703085) (lf 7583703085)) (lf 127558852821158) (lf 131950724448368) (lf 1103473177566429196))) (node (node (node (lf 1155211) (lf 7305586267904576503816) (lf 1155211) (lf 1155211)) (lf 99135754527523827993837576) (lf 3178765) (lf 125351037042740)) (node (node (lf 10256632915856606773254) (lf 5682263784414951669772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6107603027) (lf 3391829) (lf 126451891093562)) (node (node (lf 3691307043) (lf 7674728321559367811092) (lf 3691307043) (lf 3691307043)) (lf 14832853149) (lf 9328918580) (lf 1053959968602800214)) (node (node (lf 172627285393450) (lf 891802890870849572) (lf 172627285393450) (lf 172627285393450)) (lf 66528037642313) (lf 85769960472604) (lf 134700509429786)))) (node (node (node (node (lf 1204357) (lf 134704133701680) (lf 1204357) (lf 1204357)) (node (lf 55531042054213) (lf 7674728331454972461094) (lf 55531042054213) (lf 55531042054213)) (lf 62129856913489) (lf 1080949679992864796)) (node (node (lf 7527046286980775231620) (lf 738665108900970504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1495239061920055308) (lf 3490077) (lf 131949449314356)) (node (node (lf 18143888236565) (lf 7969687071156861091852) (lf 18143888236565) (lf 18143888236565)) (lf 119311307415701) (lf 3539301) (lf 128649974775880)) (node (node (lf 1333122667527847972) (lf 7453367393773962166294) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 15369789603) (lf 116557293027412) (lf 131949449314400))) (node (node (node (lf 1409392645) (lf 5460866824533992112136) (lf 1409392645) (lf 1409392645)) (node (lf 56630687899719) (lf 972888576092618800) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 954857684640268332)) (node (node (lf 5436219409) (lf 7231889363602151653384) (lf 5436219409) (lf 5436219409)) (lf 7449747535) (lf 3522869) (lf 1026938369496236086)) (node (node (lf 1297054836638056464) (lf 7453250294686092181516) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 14430134471) (lf 3252619) (lf 1053954470105055308)) (node (node (lf 11611226276) (lf 7453376403172240179226) (lf 11611226276) (lf 11611226276)) (lf 1099005867797004452) (lf 131950724382816) (lf 1103489669972656136))) (node (node (node (lf 319495) (lf 666607514862911496) (lf 319495) (lf 319495)) (lf 57729259986953) (lf 925793) (lf 1026915281094344748)) (node (node (lf 7748434236364146507923) (lf 7674737322161552801800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 53331750363153) (lf 3408201) (lf 112158239719482)) (node (node (lf 3557138469) (lf 882786895388737556) (lf 3557138469) (lf 3557138469)) (lf 1794139) (lf 131950455947275) (lf 1026937271326900308)) (node (node (lf 3959857203) (lf 972886377069330464) (lf 3959857203) (lf 3959857203)) (lf 1908841) (lf 774704904257503260) (lf 1103509461450686476))) (node (node (node (lf 1155085) (lf 693629111553441800) (lf 1155085) (lf 1155085)) (lf 99740291179273090748661770) (lf 3162383) (lf 112158239719476)) (node (node (lf 1237141) (lf 6272559594774731063308) (lf 1237141) (lf 1237141)) (lf 14698586323) (lf 3539285) (lf 112156629106760)) (node (node (lf 56628003266595) (lf 7969930269934786052116) (lf 56628003266595) (lf 56628003266595)) (lf 995415378645057692) (lf 9329115190) (lf 1053962166686449754)) (node (node (lf 5033730115) (lf 7305793448880598712356) (lf 5033730115) (lf 5033730115)) (lf 132506789404901) (lf 1026906483658915868) (lf 134703328296992)))) (node (node (node (node (lf 1204359) (lf 1103490773510832196) (lf 1204359) (lf 1204359)) (node (lf 125908377247941) (lf 7969885243834116915238) (lf 125908377247941) (lf 125908377247941)) (lf 1974480) (lf 1053928082765594652)) (node (node (lf 1187979) (lf 8560027915313891016712) (lf 1187979) (lf 1187979)) (lf 121509793849541) (lf 3277089) (lf 112155286896694)) (node (node (lf 1279038238836817932) (lf 882782497342226444) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 9002984002601856041108) (lf 3391851) (lf 1080989262411497544)) (node (node (lf 129204227498147) (lf 738675003700281370) (lf 129204227498147) (lf 129204227498147)) (lf 15772442819) (lf 117656804655190) (lf 1080989262948466788))) (node (node (node (lf 9463472261) (lf 6124949611188743929864) (lf 9463472261) (lf 9463472261)) (node (lf 963883583311200390) (lf 8560181070686570725444) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007253) (lf 918828890037256236)) (node (node (lf 114358941221000) (lf 891787497708060680) (lf 114358941221000) (lf 114358941221000)) (lf 14027448523) (lf 3359035) (lf 125351037239350)) (node (node (lf 2886000675) (lf 7674728317161321299980) (lf 2886000675) (lf 2886000675)) (lf 53332287348821) (lf 3473785) (lf 1035940072535146572)) (node (node (lf 11611177100) (lf 90163174998048) (lf 11611177100) (lf 11611177100)) (lf 56631493189671) (lf 125352379449355) (lf 1103500665089097736))) (node (node (node (lf 1368199) (lf 7674512142180183867400) (lf 1368199) (lf 1368199)) (lf 57730333745221) (lf 3285391) (lf 6442893364)) (node (node (lf 10182981046450943836164) (lf 7674755336560062316552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132505178595533) (lf 3342667) (lf 117655797940282)) (node (node (lf 125905692565667) (lf 7305658332095684329492) (lf 125905692565667) (lf 125905692565667)) (lf 1558295504352788506) (lf 85770967449628) (lf 981902374564741206)) (node (node (lf 169328347856932) (lf 7305658340891777351716) (lf 169328347856932) (lf 169328347856932)) (lf 7584161895) (lf 85768349843484) (lf 1103489670777962516))) (node (node (node (lf 81000834017446539126980612) (lf 738665108095631368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8043708269824413548682) (lf 3293455) (lf 117654187327540)) (node (node (lf 1777813) (lf 7453151215494289850380) (lf 1777813) (lf 1777813)) (lf 14430134467) (lf 3391835) (lf 1026937269984591944)) (node (node (lf 15436406918) (lf 7305604289999667413014) (lf 15436406918) (lf 15436406918)) (lf 14631485646) (lf 9329115194) (lf 1035947769116541018)) (node (node (lf 14161584323) (lf 7969930278730879074340) (lf 14161584323) (lf 14161584323)) (lf 16108036324) (lf 7896161312436369653788) (lf 1103490771363348516)))) (node (node (node (node (lf 1335435) (lf 1103509465208782916) (lf 1335435) (lf 1335435)) (node (lf 1026937276964839618) (lf 8560262118987189125158) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811091) (lf 1080958476085526572)) (node (node (lf 1695879) (lf 7231871349203642138632) (lf 1695879) (lf 1695879)) (lf 121510062301325) (lf 3457325) (lf 8053653558)) (node (node (lf 86321998758028) (lf 7453223273088327909388) (lf 86321998758028) (lf 86321998758028)) (lf 48934106587159) (lf 3285391) (lf 131949449314376)) (node (node (lf 128654337392778) (lf 891797393312579610) (lf 128654337392778) (lf 128654337392778)) (lf 1603338648727339044) (lf 119854821228555) (lf 1103458883646619656))) (node (node (node (lf 11074117765) (lf 7453115184498247565320) (lf 11074117765) (lf 11074117765)) (node (lf 48933166964805) (lf 8560262135479863541828) (lf 48933166964805) (lf 48933166964805)) (lf 7986798679) (lf 963864886311043116)) (node (node (lf 1812127763) (lf 1044909887320358920) (lf 1812127763) (lf 1812127763)) (lf 1695947) (lf 3506491) (lf 8053850166)) (node (node (lf 15235063971) (lf 6051225691885624573972) (lf 15235063971) (lf 15235063971)) (lf 66526963769431) (lf 3219847) (lf 8855401042256591503444)) (node (node (lf 3154468903) (lf 891803990382395424) (lf 3154468903) (lf 3154468903)) (lf 108203214755541699262988326) (lf 128650914381835) (lf 1103464381473275916))) (node (node (node (lf 106507) (lf 5682272789415183171592) (lf 106507) (lf 106507)) (lf 48933703852041) (lf 3514795) (lf 112155286896692)) (node (node (lf 14295474325) (lf 936823496666382344) (lf 14295474325) (lf 14295474325)) (lf 131955422773392) (lf 3178833) (lf 128649974775866)) (node (node (lf 1026915284114751620) (lf 882786895388868628) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698504347) (lf 85771236081692) (lf 1080981565830070358)) (node (node (lf 30239992635415) (lf 765702099828031524) (lf 30239992635415) (lf 30239992635415)) (lf 7584161893) (lf 918820090991263772) (lf 1103472078725873686))) (node (node (node (lf 112711552868493) (lf 891787497707929608) (lf 112711552868493) (lf 112711552868493)) (lf 8634058124478159274122) (lf 3227925) (lf 125351037239348)) (node (node (lf 50031738724379) (lf 666609718046916620) (lf 50031738724379) (lf 50031738724379)) (lf 1531272257522516036) (lf 3318163) (lf 117654187327560)) (node (node (lf 7046750245) (lf 7674584207470803320854) (lf 7046750245) (lf 7046750245)) (lf 1585320401054597152) (lf 9060679752) (lf 1053967664244621408)) (node (node (lf 15235342531) (lf 7231889380094826070054) (lf 15235342531) (lf 15235342531)) (lf 15772434634) (lf 954848890963263516) (lf 134701314867238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1103500667370799146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 46734143692867) (lf 972868784883105830) (lf 46734143692867) (lf 46734143692867)) (lf 13503521126143666798638) (lf 1026906483659112476)) (node (node (lf 7526974222789667537028) (lf 74774172925960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1495239061920104516) (lf 3293463) (lf 125352379449396)) (node (node (lf 981870491076804746) (lf 6272586616372495335436) (lf 981870491076804746) (lf 981870491076804746)) (lf 121510330785989) (lf 3424613) (lf 119854821228616)) (node (node (lf 7046832165) (lf 882787994900496406) (lf 7046832165) (lf 7046832165)) (lf 15504023779) (lf 112159514951756) (lf 126451891093600))) (node (node (node (lf 7158066364012550996100) (lf 1103500669920936016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026937276964839556) (lf 936857579513495600) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2007251) (lf 94566053494828)) (node (node (lf 3288473609) (lf 8560036922513145774088) (lf 3288473609) (lf 3288473609)) (lf 990906280989720716) (lf 3424565) (lf 1035944469373550646)) (node (node (lf 2214846487) (lf 7453232280287582666764) (lf 2214846487) (lf 2214846487)) (lf 14564384979) (lf 3391859) (lf 981896877006602316)) (node (node (lf 1351106279510458404) (lf 891797393312710682) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 125909316706469) (lf 128652189450336) (lf 1103472077786349576))) (node (node (node (lf 1105927) (lf 5682263782215928414216) (lf 1105927) (lf 1105927)) (node (lf 44535120453641) (lf 8560226109981379395658) (lf 44535120453641) (lf 44535120453641)) (lf 1999068) (lf 1053936877919010860)) (node (node (lf 12013723795) (lf 8560172030501967134728) (lf 12013723795) (lf 12013723795)) (lf 62127843418185) (lf 3227975) (lf 116553870278714)) (node (node (lf 15235113123) (lf 738671705165398036) (lf 15235113123) (lf 15235113123)) (lf 66526963769417) (lf 119855827861515) (lf 1053958868151566420)) (node (node (lf 11216124826914795126800) (lf 127550328537120) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1044962122311188646) (lf 774704901304713244) (lf 134699570036748))) (node (node (node (lf 1269899) (lf 7453160220494521352200) (lf 1269899) (lf 1269899)) (lf 1663051) (lf 3195149) (lf 126450682888244)) (node (node (lf 10256777031044682629126) (lf 666609712812425228) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6107619411) (lf 3424597) (lf 128650914381882)) (node (node (lf 3691372583) (lf 7674737328758622568468) (lf 3691372583) (lf 3691372583)) (lf 14832804045) (lf 8053489675) (lf 1080981566367072342)) (node (node (lf 172627285393434) (lf 909817289648767012) (lf 172627285393434) (lf 172627285393434)) (lf 8121098345) (lf 85769960505372) (lf 134701180551200)))) (node (node (node (node (lf 1335429) (lf 134704670638128) (lf 1335429) (lf 1335429)) (node (lf 55531042086981) (lf 7969876236634862157862) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 85769960816668)) (node (node (lf 647185) (lf 7305649318299359805448) (lf 647185) (lf 647185)) (lf 114912724082885) (lf 3178785) (lf 112155286782006)) (node (node (lf 18143888236557) (lf 738667307118886924) (lf 18143888236557) (lf 18143888236557)) (lf 121510330671253) (lf 3359079) (lf 131948912312392)) (node (node (lf 1333122666856742920) (lf 7674728322658879438870) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 15772475619) (lf 116557293224020) (lf 8855473108646722584676))) (node (node (node (lf 4630618117) (lf 5534653800828964536328) (lf 4630618117) (lf 4630618117)) (node (lf 98530627489893313900199942) (lf 1044953867785797680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 94564443029548)) (node (node (lf 9731940489) (lf 7305676339897124077576) (lf 9731940489) (lf 9731940489)) (lf 5302214727) (lf 3359031) (lf 117655797940278)) (node (node (lf 10625756950164884652048) (lf 882782497342357516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14430036119) (lf 3375481) (lf 1080976068271931468)) (node (node (lf 95119165653132) (lf 7674755346455666966554) (lf 95119165653132) (lf 95119165653132)) (lf 1099004218327990436) (lf 9060679776) (lf 1103490769484300296))) (node (node (node (lf 581639) (lf 7231790284410349322248) (lf 581639) (lf 581639)) (lf 48933703852101) (lf 3162371) (lf 1035922480349102124)) (node (node (lf 1220629) (lf 7969885227341442498568) (lf 1220629) (lf 1220629)) (lf 101553310987325458780586000) (lf 3490121) (lf 116554675683386)) (node (node (lf 6778363941) (lf 891794094777696276) (lf 6778363941) (lf 6778363941)) (lf 190221619183690) (lf 9060679691) (lf 1035944470581657684)) (node (node (lf 3557187619) (lf 1044949469739221024) (lf 3557187619) (lf 3557187619)) (lf 66527500755045) (lf 8412490002516081475612) (lf 1103472078591655956))) (node (node (node (lf 42334217805837) (lf 7305604282303086018568) (lf 42334217805837) (lf 42334217805837)) (lf 129206509478091) (lf 3211535) (lf 963886874261880884)) (node (node (lf 1237129) (lf 666609713886167052) (lf 1237129) (lf 1237129)) (lf 14295916739) (lf 3424599) (lf 112158239719496)) (node (node (lf 56628540137507) (lf 8560226080294565445652) (lf 56628540137507) (lf 56628540137507)) (lf 1794263) (lf 9328918586) (lf 1080983764853325914)) (node (node (lf 5033746499) (lf 7969876235535350530084) (lf 5033746499) (lf 5033746499)) (lf 131957033582820) (lf 85769960620060) (lf 134705744511008)))) (node (node (node (node (lf 1335431) (lf 1103492972534120516) (lf 1335431) (lf 1335431)) (node (lf 117111747289221) (lf 8560181054193896308774) (lf 117111747289221) (lf 117111747289221)) (lf 974947) (lf 1080949680529866780)) (node (node (lf 1187975) (lf 738665113061720072) (lf 1187975) (lf 1187975)) (lf 112713566560397) (lf 3408169) (lf 116553870278710)) (node (node (lf 1279039888305586188) (lf 891789696731185164) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 9003002017000365523092) (lf 3441003) (lf 125352379449416)) (node (node (lf 94569476931722) (lf 747682203089240090) (lf 94569476931722) (lf 94569476931722)) (lf 15772442787) (lf 117656804851798) (lf 1053968764695822438))) (node (node (node (lf 11074084997) (lf 630578717843881992) (lf 11074084997) (lf 11074084997)) (node (lf 1035941177349128326) (lf 7674755369545411149892) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 954857685445673004)) (node (node (lf 1204243) (lf 909801896485978120) (lf 1204243) (lf 1204243)) (lf 14027448519) (lf 3391803) (lf 126450683084854)) (node (node (lf 11208532131) (lf 7969876222341210996748) (lf 11208532131) (lf 11208532131)) (lf 48934106603593) (lf 3506553) (lf 1080976068808933452)) (node (node (lf 3288719403) (lf 936838887815544864) (lf 3288719403) (lf 3288719403)) (lf 61029808136231) (lf 125353654681700) (lf 1103509461182251016))) (node (node (node (lf 1630343) (lf 7969660047360073564168) (lf 1630343) (lf 1630343)) (lf 48933166948361) (lf 3318163) (lf 8053506100)) (node (node (lf 10537312403) (lf 7969903241739952013320) (lf 10537312403) (lf 10537312403)) (lf 132505178579089) (lf 3391821) (lf 119854821228602)) (node (node (lf 125905692565637) (lf 7674593213570546450452) (lf 125905692565637) (lf 125905692565637)) (lf 14832853195) (lf 1026906486007955484) (lf 1026938369496318038)) (node (node (lf 169328347856916) (lf 7453232293481722200100) (lf 169328347856916) (lf 169328347856916)) (lf 66527500755017) (lf 1026906483658752028) (lf 1103490770289606676))) (node (node (node (lf 95117487743109) (lf 747672307484590088) (lf 95117487743109) (lf 95117487743109)) (lf 8634004080183119200394) (lf 3326223) (lf 117655797940276)) (node (node (lf 1777801) (lf 7674512144379207122956) (lf 1777801) (lf 1777801)) (lf 14430134419) (lf 3440987) (lf 1053958868151468104)) (node (node (lf 126455045701766) (lf 7674539171474529533974) (lf 126455045701766) (lf 126455045701766)) (lf 53332287299617) (lf 112155286896647) (lf 1053962167626055770)) (node (node (lf 15235326147) (lf 8560226089090658467876) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 954848889352650780) (lf 1103496268921569316)))) (node (node (node (node (lf 1597579) (lf 134703328641092) (lf 1597579) (lf 1597579)) (node (lf 954875284410613892) (lf 7969885246033140170794) (lf 954875284410613892) (lf 954875284410613892)) (lf 811059) (lf 94566053478444)) (node (node (lf 113259362467974) (lf 7305658325498614562824) (lf 113259362467974) (lf 113259362467974)) (lf 121509793800333) (lf 3522861) (lf 112156629106742)) (node (node (lf 120956816408724) (lf 7674584201973245181964) (lf 120956816408724) (lf 120956816408724)) (lf 48934106488855) (lf 3309935) (lf 954875277631717452)) (node (node (lf 1417261) (lf 972862187813208090) (lf 1417261) (lf 1417261)) (lf 1603336999258325028) (lf 119856096542810) (lf 1103463281693196296))) (node (node (node (lf 13221601413) (lf 7674476113383164837896) (lf 13221601413) (lf 13221601413)) (node (lf 57729259987013) (lf 972885279034245188) (lf 57729259987013) (lf 57729259987013)) (lf 7986798647) (lf 981879283209945132)) (node (node (lf 10403094675) (lf 7305793433487435923464) (lf 10403094675) (lf 10403094675)) (lf 1695943) (lf 3522875) (lf 125352379449398)) (node (node (lf 11476983971) (lf 6125012668180596998164) (lf 11476983971) (lf 11476983971)) (lf 66526426882121) (lf 3416479) (lf 963886876543598676)) (node (node (lf 7449468967) (lf 936839987327189024) (lf 7449468967) (lf 7449468967)) (lf 128108608643271) (lf 128652189565034) (lf 1103466580496564236))) (node (node (node (lf 221195) (lf 675614713043927048) (lf 221195) (lf 221195)) (lf 57729796874249) (lf 3547567) (lf 116553870278708)) (node (node (lf 14295408773) (lf 8560262102494514708488) (lf 14295408773) (lf 14295408773)) (lf 131955422757008) (lf 3244369) (lf 131948912312378)) (node (node (lf 125355399856260) (lf 891794094777827348) (lf 125355399856260) (lf 125355399856260)) (lf 990912328639266970) (lf 94564442800139) (lf 117655798022230)) (node (node (lf 1396180759362289702) (lf 7453250307880231714852) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 66527500738633) (lf 954848888547098652) (lf 1103489670912180246))) (node (node (node (lf 95118293049477) (lf 909801896485847048) (lf 95118293049477) (lf 95118293049477)) (lf 1679437) (lf 3162391) (lf 126450683084852)) (node (node (lf 85231410240267290920763402) (lf 7231799293808627335180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1531272257522515988) (lf 3490145) (lf 1035945568885194824)) (node (node (lf 3288653833) (lf 7231871356900223533078) (lf 3288653833) (lf 3288653833)) (lf 1859683) (lf 9329115208) (lf 1080989262411497568)) (node (node (lf 14161633475) (lf 7969759143044550311974) (lf 14161633475) (lf 14161633475)) (lf 15772434602) (lf 963856088607408156) (lf 1103489671985922086))))))
set_option maxRecDepth 524288 in
private def p17745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e05180a910652c5609c819696270f5c5258a1d076e2912588c383073d256e0dc81bb12b52c3e034809e8197032c586c36f0211024e025809280b7026402d8172961703140754b09857e08e2583c36b0106048a582c38107392c0e171833505fd2c06282839c95470e04551422785da0c4210ec21d0022089a57fc0b101112bf625681d495f70d84176831295f31394282839b083a0bf257bc2ed062d2bd610a831695e70bac18a41f588560eb41d5804503ea087a578c2eb06252bbe10a83ae95db0e241fe4aeb871a0e2c013411581a20452574c38907592b9e0e681e895cb018c02e8ae495c7018c0308ae295cb0b241444ae387060fea570c2e506a92b7e0e98add801a056256dc36b14ea027c032812095b30d8c1af449183e208d2038c12d092201c256bc03f010d2b56020815e95a7044c0384ad18866057a567c38f07f92b365128a2904ae2882512c24104962892565c035010d2b161cb8ac4958f0da422341fb83fa07ec2184abb856e08da1a7c2e5069d2a861c483aa88070e3c2014a6b825e01cc248c4670921150656380708a470e24201446388fa11a2024c46308fa120c29180488a7f07340f2453d856e0b6a29dc2bf14b914ce1b384468a5b1164251452b8752088a278c4f10845125614e844688d704942358495025914a61d4852583e2088a291c0d5066e039a0fbc1f703ea10c2290c4af0945147e172820905f901d602e80748a3b028455043bf80ae0efa283c3cd14d5039609380e484db049c55d405980820562024c04900b1040602f810080e30174038422f80c609b2027c04f045d08c6027823081cf012c073426b80c609aa039c05d00e51406299852889df14cc27744d78a66141a268c53f09ad114e296845288fb14b423e446d8a7611b2227c53b089d130e29d84d0897f130c25f44ad898612b224fc4c3093d13fe28084fe89f3140427c44f18a0213c2275c50109d5136e28084da899f1404267448d8a02123228cc5230a311446291851089b3148c26c45098a46142222cc54108b1144e2a085128a1f150428744c189821482270c4c109c113f627e851e892b147424a44518a7a1142211c52b084511662928422800f1164003445388a6001a228c451000d113e2278006951b0da454640ff824a03fa13ac06b04e90236032808c8113019404443ad88660eb213bc06b04ed09ee035827a82e701540b9417580aa05d20cec0690339065e034819694ab01a452a419b80d2066a189c435062508de02b823681d7014c075408780ca021a042c0650109022e032808a875710cc1d543b188660ec21d7c433075d0c6621a8318862b10d418a4311886a0c4218bc435062d040e0338102820f019c083423980ae08e211ac05704690aee0fc82ba959302cc250417780aa05da563c19f02b103fe02f80bb021a03fa562c395004d2b0e0d48ac189521276291849c953f00d40578a6289ab130426a448b8a76122a072c0b901c9016e00b800f00b5134e15c809e80eb2a7c03a44738a7a134a13cc06b04f1024e049847301cd09f6035827c957f0b5c04f4abd816206d223bc47701252aee02480e688db11b404945278a7e149c2114a99800e024c54c8450953701a454d4ab982be2ade09c81b0899713042654a9395262aaa54fca9f01252ad601e81ab156704e40ac446f88de024a252c53f094912de29f84b688b7116c2704ab189521266291849888bb11742754aa5839a053455244f58a7e13d223ac4750125139629f84e4955f07340eb4aad839a079a555c1cd03a92a760578a9c955303f4553c1cd1549118e2968462954b075454481e6896b150425a44a5894a0752233c53d08cd2a8e1ce8a65884629942814aa1824a043c0498073153f11b429d8464953b019401a808488b7024c22d847688e311c404944c78a5a131a250c03714c5121602580e488ab115404944838a5a120a239c4830a5a11c222ac45508e5115e22b84a088ff14ec23f417180aa05c222ac455090a039254dc13903392a6629e846e820b019c082447b8a7a11ea532c5410a49066603481988a2b01ac53241638a7e14520adc15b001e058a54bc055026e05c254ac011004a0562259c03914b50426033810888bf117c2594a89951212d20a0c141028610c253ac36b14e9117622e8536952714c4548c53f09492a3e21e822d0649057601e815c895f15042574a8d81ba047a545c43505d60d241b480dd06252a262a084a2950f0b9417f4a8586c6111a541c1cb02d2077a294c529084513ce16b841489cf14cc273446188c213cc1a74a8186a2079c53fc4f90a0212f253ec54109e529ee1a88a79884613dc2998528894f14cc2534a7785ce0d4253ac07b024129ce2128a5685bf0d9c10a82a085b30b6404c82de94e30cdc537c2e305f929b60068023043d29860fc8a6094d729ac46c8245119d29ae53588db04922332535c25b04862342534c33106e9299e28e8484877f08dc1df8430827b04ec09e84308577015c15d823494cb0af413e4a6380a2016a530c06b057609d252cc06b03e6296252fc2b714bb015c0f8823694b70144059805a94b30a3c15a827494af0dac2234a55827e065a282c53f0a09294e529874906721d72529c33d06861cf2528c2ef05e2009a0bbc13f02ed293e173834e8d33293c34c83470d55293e19e833f0d35293616382cb0e61) (ReplayFast.packedGroup 6 0xb2c02b805512aa060c4b4452b951e2d32165c52b059517061b38af08a5705bc120824b09fa13044b2896d0a56152e18484468a8f01540bd89568a57090427e84c112ca01544ab83c702f6254227ec019001210d421982230fa9130604e809705b60154231895302fe2572231c299088d11561a383410676163c59b8596878f0064004852a8597015402b81dd92aa05fc4af402980ba00a4039846908ca120c236816709090726089846282df05bc16581c9078e07741a58435013a2d2a204c409133a044448b44098226043448541dd84a6097c12e809d00ae015400c8009148a28cc50a837515f6077411143c782de09740e4805701ea0dec4e642cb82de094c0e4805700aa006400482cb08aa0f1c111840888ab027402b805306920bac57d8a68878f0f1c129805700aa1026505817f14410f1e12f805700aa0f1c50b817f14550f1e1d483c713a9101e1b183b8878f0ea402b817b02fe2792174c2eb06ce2bd2166c3ed078d09c613883fc859705bc129825f04ba072402b8019001203d45228a3305962cdc11142cb80ae015450a81dd875205ec4f9416f8392015c028816f06ee21f20b7c2cb058a0724028805709fa015444f805310ca0b0c166809d008e006446780f510a221f405c81270a960c6c1a58375069a0bb41b083170a8e1154238846f08ee077423984c111a6101c20483f7070a05bc27882e908a609ac01688cb10760a5c13b454780aa015c0288547113d152e028805700a6219409380b900aa227c0498547837e234a27ec05100ae018c02f88cb10de0d741dc41c9859607242e0441185da0dd20e4c1c9058210420e4c23b048e090c16182cb013a01440e488c509fa151c1a483748a8f0bb41b080f5062d13f6028823b00a6091c4318243118a0d2c07a831b10f6213c09380b901ce121c27e805100aa227446481bf076b0edc2044327825202f20e4cb47169e0d2c16682c3048e0c6c00c800904460fb41d18433064e0dbc21881c907720dec02a805300a221dc42f886d076a04a405e8545837e221a1dcc015021103fe17282fd09c629f425a835103ca03fa1dac06300be152c2a2854715c20ed41dc82e514f12d3e00c8009168e088c1f682470486014402a88a511c22d3622585b8917705e445d4b47813a10d45a38b3716970dd45a4c361088d2d1e1848b45886a111a423ca03109220b408788469407280c419811110d9280e089810d10611566225855892c7054c1d045c188961702231c07308c6035242cc05700a221641228850910b015c0288885048a21f2427c057109e091c1298962909f015c02888510476213a4eac05700aa014444f89d5030a280a5a1c05700aa0144121825d113d14b629681d4968305e40bd88ba967f169c58248e180ae014447083b7119d2cee0e5815107022c1421f8a64966f015c02982eb06612cc60bc88bc96570d942234b27965a2aba547c05700aa0f221e3c05700aa0e1c1e344f1887a13c45474b25813a0064148835904e92c861c783c2963f07cc13a4afd828205c256dc20108612a9621d86bb8896112435d4a7b83a203f453d49fb85d610c24eec3830735106620c841b16610f461e883810736252e143894189b6142a489c083036123b601f808c880701ac03484029133052c1ce45b387060e742d3cafd0a19166e0a783a080b3108c27582fc80270164009856b164915be1ce85658a1212a22a8c1cb03ad004e02c80130add11d6158840909fa11d204ac947021e23a2009c0590026169c00e819f001605642a8801d02e20254005806913a216cc4ee4551803a05c4034814d0aa2159444c818513f51596034859a8aa303cc2b285508b6705fc531888a8b4f01640c98b29164d166e0bd81791155161e21984468b07053c2c0c3830739159603489410aca043c088894a8acb2504032806911da04344894013833e026c0098065001600740338159023a048456d80cf01ba0d942b28aaf095613ac2cd85870b022a1c2c1459b80d601a4225859b1652053459d85a68b3301ac03382f386c22caa02cc5750ada2a9402c855d01fa167c17983610b66164c2b481d101a2075c25584eb16060dbc2cc42f38aea2a9402c855d01fa167c2b681d100d6019c179835f0b320bb42c9856901a2075c25584eb160616ca02ccb21163e019400e8067033e016408e4b218ada019403385610ac62c841b4836b06ca164c2c5859f166e2cfc067811c967f0b9403580690602083c2db85230ad216fc59ec14d1677064c59cc26913bd2cde0e884e3096a2ca42df8b3583260792599c26907f52cc617f8b2f83ae2cb625684ec96570bb41af4b2180ca019c0904aa5963e2a942b44b1f8ad6158a2b0c06500d206ca0d7c065003601a40758b1f164215841b785690aba167c07e8aa7029605340d785629333053c582494180ca01a403389071332044c4a0456b80ca01a40d84561963e2ca40328069036215ac07181d10876158425881e08ac312dc0f2844b0ac2064c2d34b2980d601a42004b278896169a592c44b0ac116b622584490b592c8e25b84b085e701ac03382f306bd15ae225856a8acb112c2b245878b0e0d0c2c04b2180ca019c076811c963f15d42b7c44b0add246608889188a7714ec1984b1d896a079258dc145028e10c258cc13702e501360268133089d2c5e15881ef076e08c205ec0bd0125)) (q (ReplayFast.packedGroup 6 0x99443e81270172039c2418493090207b446680ab02de04bc08581131076014402b81bd10f622ba0dec0ab00a2015c0298865024e02e407384830926015444f801500c206f404982c3025e040c086886e83db014402b887d013a025c16d885b03da00b4019883b053622fa0f6c27f08ce014402b805310ca02e402a889f008e163c41d829b117e0a4c43d88cb115e07b409a487b80aa015c028889f10f6223c0bc88b48b1f044c2c7487b812e00240d5808490b709fc233805100ae014c432887d0172015444f80cf008e005c0858b0710b220ec14d8293117e232c01981ed026a065c457413580c204d42284859805a163e05080728b1b16341a3858e8a67044c53544cf81420722132c31b00a2015c3d7809d012e215c467826505b614cc1a542cb88560c5a132c05100ae233402b805110ae233c18d8003019e02740b78375069616bc176836108720c5c1028265079a0b2a132c443099e099242bc33b067e16ba429c05700a221ec440823b10f914ae02b80510a5622fc466825111a114ae29588c70476236a428c23b1145213641f823b1071212e459823b1171153e0dc854e9093014c0288863047621a2295c2450a55153e0de88aa8a9b1534224854e908b06e428e45a180aa014445180ab10ed116e22d82d08b2f13b425681da8a8f2a94221450782fe289a27eca2f02fe287226ac98902fe2602264c24904aa22fa263c595068e165a260c4c11466098451a44c184ae09645224475848209341258a3c88232084129881487af054c0ed83b78aca0e821d9c17f13a90c36468823d118d077600c8009086a10cc11140059392091c4e54003800603d418680050b5e015c02a81dd0766093412583b7082216945478b370b2a10e423a43b383ba00142d7805107662a3c2d283d70a8e237a1d9c1dd061a00142d7805300a20f342a3886b076610442d28b370b2a0c8c2218455879a015c02a8454882308b427e43b3813a025c028890b118a0d9c11d82db11b1077618680050b5e027404b805500a216341a28411114a0774462823b047e083446c88df0b42130416e41dd800a16bc2c6834500a2104418680570032002411183b30a0e237c0ee805500a2130445243b380aa0144452809d012e0b741d984c187da23842d243b380aa014445288df151e0ecc2d24411800a16bc2c68345061a015c02a83b708222a3c58985a488230f1c02a8916876f090402a8a0f02fe2892186c0050b5e000c02b805500a20c342c6834501ea2324467430d800603d418642cd859a16a2186c05700a20c342a388ce861b0c3404e809700ae151c519825314820b6c1b38410861b00142d7800300ae014400b84d5076e0b04264830d042a131c2d083df0a8e291426088ce89930b042d7805700a2005c2c6834501ea132426343b7800a16bc00183b70b1a0d1407a85af00ae0144467884505962912422c055002e25721dbc005000616bc26a83b705322d122a3c0050a8e16ba1dbc05700aa014400b8a13119a03d41db44d58032002410f830d09aa151e19f84fd966e165226ac09d012e0b6c00c8009043e0c34263805700a2005c264c8cf076f0edc260c95502f61302263c05700aa28545a18a12898327cc12e89f0876f0edc12e825f14890ede52082611485077622485a88007000c028805710a201540ee42cb87ae2a3c2d24003800a0154001824d0596256454785a5076e25c2165c00304820b2c27e84c08597090427e824b048e25944b6854712a2152c1e3400385960c6c0288003109111de22184590a5d0b2e028884900a2014c16580f888bb117422142cb8666014c028884500aa001404e80570a9216541ba85af069608b419182ed06c2169418b82cb10aa21641228475888611562988505079608141bf83a307361682165c05300a2211409380551096027404b804705ba0b6c205828f0536216c429882d037e028423a4005813a025c02b805500a60144023816f0596234c22a885510a2211442b82db04fe2124093800506960dd41b3834d05da0c5c147829b10a620b403182af03de09ac05084d5109a256c23b40058636000e0298051108a049c02a884b00ae2144023884d10b6256c05482b3076e11c41188003000a024a238c4c9098e299c238800101cd115646982cb08aa014402b80f5119d115646984548a5708fc46144558596015402880f5114a11541e683b30a55115622a82cb00a2224c04e809702de236416e8055114a002400b88df02be23841f68b4c91770e1c1d6484f88560cc229bcb31114d115607a82cb08aa213c29b83470682163a29bc05500a222ec45244cf899e14da485c09d08230c441758410909f027404b82db0b730d9c5a2445582de014407a845511b1118e1fa83f3070e0eba165c2cb01ea112c485824b0482213c165816f013a025c02a801708c60b7450d8a3912aa05ec4fa44639216092c120884f059605bc02a801712a616e42318a3f12bb245c4aac3a915a9254e02a801707da2b5448bc91702f60614503491793b2200e0bf89e888c7092c120809d012e01541db88031436283c23182da9217115402b8055119328540bf8a28909f2a3c165884f119203d4130805700aa060c50a48c99192234e19984549193015c07a8a44909f092c16580f5049a015450e8b4d076e292a165c0550596213c1268959151e25c41db8b4c909f) (ReplayFast.packedGroup 6 0x246016834d01722204093811301aa11e4245810106ba21ca047c46908ce120c05280e7012208a4242407580520a5c019800500a201d402e8507107d01d60148297052a09fc01980050092000c0678051002a023c440887910660aac44280ad00ea04a4436835d0246041a03ac02d00a2015443b81b9008e01d40d281ed10e9023e014829704fe00cc00280030172012402a8051008e0054093808f107e20d441b80ab02de06e40b2812f0216280c1ae8106811f049c00280030172012402a8051008e00b408980a110b214cc233816f014a228c0dc88b880670a3c2354029800a135400180b90092027404b805500a2011c014812d017a08c409382db04fe0a4c019889d116620e40dc80a90226216423380a48067027404b82db052609fc09380b900a2011c0f580330456024404782b3014a119c2c788428457027404b82db05260144228879d0455114604e809705b609fc093805500a2011c08980a1090a05b444d826d837622a2118c0510f4a08ae04e809705b604d61488446817b01240028029025a000c05c805500a2011c00b80bd10fe228446088b7024e07ac01980a9037202942338451026a04cc4588891032e067c0d58ad31079024e09380a90125081e0ac83ae817b012426a8005005204b4001809d012e014405e82db054a0dac1b183b91406155205ec2af017202f404e809700a20b6c14e8231024e09b411580a90f56081a136c05500a2111c3d481b90f55099602a8051117a06e4453423180a21e94103422b813a025c16d82af01260c6c1a58435040d02f604e809700aa014416d829d088e10d43d287a90f561e8c1a58127015206e418d80bc825b04b4031805108d60a7414987b1088d04b602f806300ba01443ce8831107a2c942234029882a00a2052c481014a11ba014c049000a00a4028884b0372214c054852b024e000c05c804704562134096823b02de04c40b28061115a2ad4231412d805206e442980a910a6049c05c8047046204b42a68164846301443d98097002a0024085810d010e21cc2238363020d05b605c809308da0c6c23c816c84570124002802900a2212c0dc88530152049c00180b9008e0174016811302ca04bc0b788c303d608ac236848508f2082406a422b80a20acc46e41658926123c241846d014b08ac0734071814201c2014c05500a2214444e4005800a0124126824100aa00a44e089bb03da26cc0c289b880530014024802902fe09344e3817b03da26d2014c005009209040bf89c2800b00140248241000600ac05c809d012e011c052812702ca0b6c13f8299053a0a44132817f125e288c08982af0051059600280490482000c118817f02ca1044404844682cb05fc1208407125e05940bd89e28463001402482410006049c052802b0462101c132c09d012e0b6c13f8055008e248c02e858f1422280423282b3037611b2118c09d012e0b6c02a829b0ffe111a0b6c16d01a9001602480050482091c2ab844682cb044c02e80a50056011c004801702ca1204233854082cb049c052802b01720394136816702ca08a41158a9882db0bec1a540058092135412682470482015c02a816d000a26fc4e78309078e05ec4db416d8092093412384d5000602e40b68309076608c4132826c84630064004821f04fe00ac02a848108ce163c494893b02f60f1c48f416d8092091c1208003002a05b41b58363020e26ac086855482db13540248241048e01545068127014a000c01580b9013a011c00c855906ca0da413a834b146e0c6c03182af03de09b4049848109121144265816d046115660248241048e000c04b8009010e24d408985558ab215522abc1dd1031154e089810d1219150e00c80090a862cdc10f45438b8216341a083450b5d135600180cf00a6014407c4485805a017405c81270b1e028423484650906114c236816b090911ae04e809705b5104604e809705360b6a1d9c01900120a7c23541ed8012005c1d4815e837b096440a404980ae01244e281bd0092015402b817f137901260de805700aa014c02483b303da049c26a41ed837a015c02a8411037a000c052802b00ae0154029825304be05bc097849308fa07b42a9817f1302282c2a18a168aa7015c0298a21145626242a1c3c701720bec06a450782de15221d9c049037a0ecc02b80550823141c50943b38006042c00a81bd04a60ecc083825d0226015c20889330f9224e4223801900120d8c235c309043d104602481bd08d6025c0048087002a041c1b18057052e1044223446b812e00240438015020e0d8c150840783ba111a1d9c10d00ae01544d1817f134d0b0e0b7855480930124093805300ae04944ba805300ae1f8404e809705b6081e2038446809306f400180a50056027404b8057002a0b6c13f804905860ecc223836706d60d8c14c81070812150c2a9846b040e155c234858f02fe24c22abc02b00ae014c023817f1312120c05c80e502ca114a235c057126626a4235858e8767033c02b8053086611140ee87e1102a1f2409180b90226072410685568587027404b82db00ae0a74223817f1015012604e809705b606f402b800300aa2004024849512490126029805700aa260405c809d012e0b6c13f80a50056044c2c781c908d20bec241804904da2854132c31b069507b61d9805713aa05ec4f241bd80a2015c02988650006))) (q (q (ReplayFast.packedGroup 6 0xcf433044d5857a09e2267c4490d05132e04c8374854f0a9c15244c786d2161a262c43908761aaa261c0dd024513060a681d4892704f40ac4325864a13bc27b448f8836169a245c33d068e1c02244c36901ba0c5a242c25b04aa0924518447f867e1d5a23ec38707da0eaa0edc56f03b511e616e827888eb072c296447385c61d52237c171079511ae1728341041a0bf2234c0450445119e1078af888cb054c22dc3cf03962cfa22acb2f0605114e0a6840688a3072c21f8458889f0d141a185ea882300f40464407839607521f4c1ff15b50f4619c83430ead080601280110401081e0e581d8840308040f982068793087c1d743c7807a021a1dcc1df0a4215421dac6730767112c338432385ba09da17dc38707da0eb216ec2b5082904ce068813285a3083c53742cd867217fa163c3390eb50b0e04c827c854f09f415a82a6855f0d1c19f875a852f000c2be426d94fe07a2135c23104cb1134224874a84631d242258752845f00440af422b80420422114c2f5004d08661c383ca83df2a2429f41ed86860d1438641dd86860d1438740c5818a041a0ebc531152213940eb842105fd073e19e83470de106de17b843082df01040da416d95ce05ae5448aaa82cb140428b83fa826712b42a841318432055c1d7412f8c2e03443a9412d808a06d2080c34b14c603e207fc341068617ba072c34106861c5a069c34106861c6a05ec597060502ee09f819c815b0d041a183350e0502961a083430cd1028e10583d0813b11d42604097886a27ea048c05f00c22b9a047c08f112205fc4f3408f82f205ec45b4075889616aa02bc153035101561e98998809b063c58280498a0a125a023c0b1011500ce2a98919133d00ae33286f501a217b2014c3e907ce1c5a00cc74f041e1cd200bc0af159500261c98026800f031458680ea800b00142e381510b9d00160a6814f0bad000e02a80530006012400280070012092c4c2817f131500260298051019e21ac11e88630a86215c263400780a601440028049000e217c04e8097003200241208033002e0b6c014854b043d005e120824700ae014c4bd8053053225e2003c0050092000c00b802b0482091c1268033009a01d4223827f00a6015402383630772001c14c829112fe23fc4b9898d00ba0abc4228986800f0d9c13f805500a600a44c18993120225dc14a83c700ba163c05d8991000e25f203ac04d00ae0ecc14e802880af09040198446809b09341238053013a025c02a801900120b6c0148983132608841d4804c802f00140248003019e027404b805300a200640048057105e044c00b82db005221a410f82c30612048a00bc003000a014c0288057105e044c016805d00aa218402480cf008e005c13f858f08ca130c03982c310d201d414c83630522218c1dc886703d62174157822f0a3a0fdc0ce854e80eb014402987a1088d01ce1b5812280af014400280530f42012402b80290766111a02bc05100a61e8404e8097092a0b6a026c17b12f900ce02981dd0fbd00a602988490482091c4c7401585ca0bf2003c46503de0132002c04900061354002802900660054160805500a2001c2d088a102de018c44d805100aa21dc13681270172011c0b28130800f012400184d5000a00a40198015055602e400c800900ae0c6c1a4821f04fe001c09380ab02de039c2d7848909c21124168400781720144023887f110a018c0f783c710ea00c40998007099601ca02bc0490006135400280290066005402b816f09aa00a40028003009200cc00a8885048a0ccc2ca85af045a0c8c22184550b49015e001804909aa00140148033002a0064004816f0b2a08b419185a500ae09fc16382cd0441015e024800309aa00140148033002a0914199816f0b5e16942a4804700ae16bc221845504c9015e05581270556112422d401580a200640048057044608841a4827f002a023c04888d5110201d405488b880eb02e402888b9024e07bc1578063013a011c03a409180ae0064004822306920054047822104fe02e404e8051008e104441e883300c60abc0f78127106e02a403ac1b900ea0292047c05500a2228c2088834802b002400c822104fe088c17d80b900aa01440168015099e21da00ac02d00da002400c822104fe027404b8051008e023c440887f05ba0abc205854510f2028c048812910da005428d83b5110d015e05c805500a2011c00c800900ae017401680ad11aa228c44082af03de049c08980a1011e09fc10f82fb01aa05b423c847f089e05ac07240ad80ae0814235827f042a00b402e8333017201540288047015a21dc44d88a1024e044c050858f055e07bc0e4846908ca11f4229848b098611b406981cf04d606dc07f40ad805a01b40288047011e21e443f80a303720244094886d06960c6c00a84c500e72c5c4434015802a119c039810b02050246023802d00da017405c8051002a029423380730216040c501408f805a017405c81270142023c2c740578172027402a8051008e015c208846b107a20cc41a827f00c60abc0f78127106e02a40dc8093014a0c6c03ac47304d60d341ba405780a220fc1d98406806700a400284d50006033c04e809700a20064004803300ea087c110827505f60c241a48057012220fc043835d023d015e024805702de161202bc05700aa0b1416385950b5208b42d283ed0791) (ReplayFast.packedGroup 6 0x148a0d7c38d02aa2bba0d0c433086a2024292880a8257113434240ff84de0ff206ac44b0ca900b621983f4800f19f40a7861a800b033c002802d066603e4003887480a705440a68642805b00b402940c5851a25041d040a1883e0752029c333019e001407c81af00a610d4050873f04d60dcc062809e81430ccc067800501f2112c07184350e9619c440986a5039610ec0f08051894a12c2018c4350159001600280cf088a2a7c091802d886a029406880ff0c1e0d144554005910e0ccc2198427005a00c400287ef01de0cc41f883c10fd205e43f54005805a03bc4098377110e2a7c00287cd10521f8c05080b30cc202e413f81c8806310cc21a873b02a219ba002c0cf088a2a7c091843307e20fd421a80ad02960ccc2138331078208cc01887bd022606d4002403188162a7c40983770062014405c86970902121c23d845701aa04ac08987cb0f8a02cc0dc87c7161e0682016c8b1115e03bc3ee80b90d2e120423d8a9f0f8600b408980d4915f10cc45748b188661f9c457c15b006f00dc0af8139115b2a7c0d84813886610d43a181510ce10e6e532839a837306fc0dc881291571bcc06885ea91530a6c56b48a781a217ba451c60f01a21d2a072c74d01ca1e023dfc345114503160678445086a1054058836f024603143df85fc8deb1c2407286f491470d1c3a14895886610d4292488f889a1c42443c887079a0f841f183dd08261c72443c8870866223c1a283410f01223e2198717110e0d0c2198708910f10cc21a88870e9a0fac37a4887886a0f841f186fa910b064c0f44557887e155a380cab10e010eee0e5843f02d213041dd850f0945220615d83ca90ff10d4563455982a2156243ecafd0795217e1b38215062114de15e8ace825304a429b8894825304a40bf817b13d504a64ed818514110496094812510bd022621a8b48806b00d4044446185ca118243dc38f07fd21e6149803b15fd21de1b4831690eb111408f48438226043448247e5887e05a44214239856e08e23e0c20b07351efe3e087e502261efa3e0c111021a1f02439c8730222043448a48739212044c4cd486f90de23ca0e3c1c711d521be4a7810f1289071e49f810f129106860e381a102f224821f3c3e710dd1e3e0a6814f0d0d0f9e1ec83e107ce1e3a437c86f0f2a0f543c8486f87a60f743cc486b87c61e52296c33f08720fac29648699636065a433c00d10cd079e0e881e682c30114013821302c1219e011822083ef009401181d303ed05c62f081690c1104fe09f817090cb03442a84391882e0e420b0c04502c1218e1b78861857a09d242dc38f078921660c8853e85bb0b741fe47b1808a1ec21a8ca7f06a105060a0817290af0f0452e44d38166014426948538332065c0a383fc810f02c415a8293010e004413a485187120ffa266c4e50999212e4258aae909b1544425cb2d160521260a88584908b03f453b40038896000a22cc1cd08b1210e0e881de8af3052c0c881ac8007000c2bc422786c2089a238c04b08e1072601681c88d2f049c34b432780be0c9a37bc0d1155d07b60f686f7068e1d1a03cc079036920fe1ff8a55079520f6032806b0549168604e88c50b42237a280c739066102260578088839f073c28042f185da0bc4084483b871a05541d6483986d6161a1e4c38d0791080e17a8202906f19c400a8678834f064c0d34835895a14e4221483384260bbc18b4831923a279c0d189de845708ac0cb47b180d61ec2417c20104ed20061f684128fff0f6438547e18272066a2a6c42d027615323e4c19302d91d960108adc8b531d542d487648f67286446b817f14591ec60f980268f4707cc16e82748d8f1b1c36483450d9d1b1e1a186c68f3b09ec1c581f3075d0f2600780250791039e0b487448003039c000846c8d2f02e4073468b833a06b2114c68b0c3d07fe0ff82748193014c064822901d5073e0e783470d2d1ce615f823689fb13f446f45a1847e233a239c5a108e61d0234bc6970d360d0c34e4701829a0632363c3470d8d1bc60a68aaa8d17196c0c9868a8c5b18bc1a1862c8d4f18c432583410c71198615c82da8a03140435440c383a610c2060c0c1018610c232fc1cd03961a422f6c0790241175e0b4818e8b9f112452945c780f206c22d7c3b703a916ae32781530d1116a613487248b4f14c422145a5841e0834377459b841a0f8c2cd45a185ca0b9c39f415d82720572210c4210981165619e873a8b0b16140ea448f88961a2a1c8c48f073900262188391001111d621d84748b1f11343bc458d94fa1472180cb2d0601150e2a184a289d313a414645858aca2c422bec20f041a1bb2230c20f04d22774230850281030204039449f8352160424f850c8ab3101c2b285808aaf05a41dd4555804a0be22a9c269050d153e10484548a9b0eac02281588a9310f417180588a8b0bd4218454394fa0d422a0c2bd04ed14ce1048a708a5b110c2988a91098114ae17282690682082416282fd050e13a626c84e88a3b0b941a8451b801e009410f451788660e1c2184507887610dc35345018d7a0d0434e44ef839610ec0ef40a5814a19a434283410ce5029627780a5068e197a277c663068a19c20e7c6a5068a1a6a056c501015a073c27745018a2e141c28045178e721d2c19f86f28a0f0ce41a286fc8a031c4419b875e89df1cfc19d86fa89c3)) (q (ReplayFast.packedGroup 6 0x20fa1bdc003015a0dcc2bd883e805721bc1bd88a910d60efc454886b06f600ac447844b0c5e165c331466588961a6a1dfc7170c6219a442c8153077d00ae332802b0aed0dee1cd835b115221ac458857f0e2e18c4388866902a6000c1b5844702b61fe43f3834b06f60dcc04f82d70fed22c6384844b0c5e198c0a9869b087622343e6459782a603442cb8a869153226c1cd835b116221f443588a910dd22c6001856b015a0dcc41f48a9916217bc45486689163223c2258663115303442bb48a7800615ac20a82d705aa027a447c44b0bd521f63f58913027206740018a570ad6109416e883f957e105239dc38f107d0efe39d83be85770aec41f484f911e1c72038c85300e221a2252c401109e0ffa1cdc39b0dde112c376446180060e3c567887b0a6e29840388275161e0f2c41f887d0022129455e841487370d6c435886d073611bc437889b114e1c6c446846088df0e3c567853714c211bc13a439b873621ba382c44b0e090e6e1cd886c914f0f84230844b0e190e6e1cd889b8df6112c379439b841e0b9444d87190d3a0e040e8843f0e2a0e6a44dc3e105ca226c225870a9137083c1c084370736112c0e8869a88df0094237488d879a104a036c06d0239222643083fc8aab00842aa488787ea2c845308ace86b70d6c3f1871c90df1c14225870690db1c5c384c44b0e1121ae36586c988961b222d2c6fb0b4a1c5a42ec0031589216645386fa909f0e54430484984220f3a416c42f06610a5e0bc87a882cf07440b381de8007000c14b482987a62cea409c36115ed1fbe10282268fd7020c0da47e9830a22923f1c44b0e1d1d2617384868e2b1c543c883e30e311c561ed83d30e2d170622686e88a4307440e6865489030da418c441f8a42078a029c77d03261b62003c053000d025604a841f02260434481402989020f8401483eb0e291206240886b0e3912061ee8028846f1e340ee874880b7016c54b803903e2298c04c80f301ee08dc11a84810b8222ec11044819176088a1adc449111d08ee11f848083ff28f4522823b149101c61ad82bd03fd00be01780708fbb112c3bf431794a20c5a3a9c4dd0629049e529878d0ece0cd43a94125824a21b4093885c872f0e5c0cac19507fd016e02d83c1004a05ca3e6ca9308851f2e1a283430c5d1f1608e812306ca0422266c53706e9098e19b8a71099a098a3e0c1fb07951ef642f842b15dd1eee1f98ae88e731ce455646f785d60d24188451d81fa14722c6c0fd0dee1634251473b965a2a1a39ccb230fc91a5e05980a48d0320d455742a984d20aa2337c739109d0d461a881e68b5f29840ff83308a530114294440994da10222bbcb27150d07e60e681f88aaf2cb40ec451f885210bc3e34505889611243ae40c7818e03aa081c10306bd137e226873689bb036406f802682bb06ac0ae4285816222a2065c0cb050a092c121823d1185032e06584dd04ae093c46644dd9462097445f40cb819628ca247c48f0d01128618f81b4892f0d1428f44838702155a065c0cb148111c6068830288db0dc404f440f888e05f40da4393871e0e4c0ce440d818e074a1e7c36706210efe0e681d883fb07f41ff437783a2149a050c1530a0a2a44050839c85a30cd4168431f9572056a169c20f059f07342d742b5879e2cfa0fdc1fb04690ab606880bc85570ad413a41db82a20f840ed42a987be082c1c1894b0f810a8e107884885032c0424b41fd83220792024c0490b0107e60a885b281970a1412988ce81670bac42f40ab86922bc2054c4b510b1012e0588084800323bc02588eb000202a2027c41507e5012e4778001019620b2000c8fd11de1ef402788f70156239c07788e3024e012c156840f016623cc07b88f905560c7c00041eb87120eba0dfc1fd075d032e54b866e815305fc416404f8e7623bc25980b311e623c40f5823d0f7a239c05480ef11c6049c18f87c508e2013a059c0b30022296c47787bd11ce02a40fc88f500c607c4478802311ee0a8c14082a901ee23e41bb824f059e15dc26e846d024e238c19780ea81670afc4738739046a0c6c194832f11f2238c06588eb078223f447d82d3037e02cc47b41bf855a06fa169c1bb11dd02ce47d80b309421a5a0dfc127009602ac1bb840d04b6000416940cb857e08d419788e3065a0c6c3dd848311ee137c05587cb11f60efc47e81bf064e032c47244df8906137a3e5c18111dd02ae05588e68f8f2c6c0ce44df91ee0ab447e448381661284474817911dd000626f84dd0906000202dc3c100b608da3e2c2b311f91ef60dd88fc8e7703dc47c469791d2061c477466f830a23a22b8c09f05721052142c285118a091c51c42858476090446c4281850225ac14188f685030a1414088f48063001418d8030894b10cc09b815e85570aac1bb824305a5102602180e08367019422b81b282fb02c414e8660825304a40be8409094a04a40be8409111905f60948187031205f444d44a583022222243c0fd150112061288a4080d70b8c19c82fe80cf064c035806500d2019c037892d120e09a407e857088f70d9c10a883c88af002c00e815e851b01bc1464451870a0b9c2284095812a24f220fc90f132a04444a344098306062c0c489d2834f1bc456081a685970444488426f881221ba0f0c0e303c108ce012802303a507261b3821505962bba0dcc06900d6) (ReplayFast.packedGroup 6 0x1e4a150c7630e9e0cd43c340678b7e15742ba85630b16019c2cf4087882a021c1fe427384e60ff200fc00b003e088c41e427d8b3209f2025c04b05410c4e1b7807084fb217418942458e361bbc134870684870cdc2fe423d8dc6064c326423b8ea209f436940e58dea1efc07241ff83fe121411e8a3b048628d20ffc1ff047628e41228a32847b093c11e8a428bcf179c3a68209041a1cca2f3c20b041a1c82164ca4d05911686226877089931d0c10487288807082c106871e85bf064c2f3400988060022137c4f30ae1096e1d483f084ab112c34f42518896191a04ac095108d06de421825104c2095412d88c2813b168404e84c905bd00261c78008821f09bc423824110e60004429810f128500260db8009004d214e4a68241129d210e128884304ae093c46d4843918e097451d425f8046088a128c25f1086094412988de9087236412c8a4885931c7437782c90e210bce179887a838f0e341d74095812a05ec0e3483f827e2142152c367054920ce44f823d1139200e56783f284bf28f451c825f11891fa63f48b411006224a3f4ca070fd22762065c21d01951be637c88a4900f112422587888fff2b340bf86f9941e090450a447b8ca61134325430d9122225c1fc888a85bf0274186427d832618e2131c2c50e6d08de3cd844d0f1507261048262835f08241168262807b077411b86f88007072423d821506ce20cc153803d000606bc0428099016209f416f43cf88f6072457780d901be108a0d9c34905d60f3a034c06903651fde074802687a30b941e847e386de0db23f0c4af09dd1f762198b2a8f970d1c19f87588f832a7c0da47b1842a204a38ac151080d1a9e1c3809688c7118c1d8462d850a10521bbc38506ed17d6225867c8aaf0e1c2ab43e187c21c5226bc6a7059b18b43e583470c6d0af61668343067a17d213bc4d7057a09da351c1d111090b2e35182cb0d491a8e1a1833d0d451d4e2248716890f1124243406b81a201aa38bc44b0d051ab621c843b0d590b2e19c86aa838f071c42182cb132d0f46134816486230f441884709889617820b2c1d102c91c1607485568b2b16540d646ff81a211522a7c0d10a9d0fae225867e87cb0f941f5844b0ffd1bb605881b0878f02c41e3466f84d218360c9806f12590f9622483e50cde1f8a1f2c66f08960f94306421f83ee087a364c06f01a20002337c80107d600aa2a2c4230a89199610a83aa8c1b0fac3874237868e08da166c2cd0bed16561e381b08af7004c1e683b1075a086c211454d885a15341d640b3869202ca2abc38b0cdd0b5616b82d5013d0af615e84d687c30f841f586fe8a87214c200448b89161c3226bc2ed06c2040e08180bf06bd12962258006863300fc0914313886a0bb421843118b2a1d0a10bc03d023908461b3821706260c4410884c4842f0d9c177839b098a085c18c417d835a05f40d8449b88961e12243c44b0c19103e2a18aae878b052c555439f88921f7217ac2e301a2155c17f400985ea00221adc191029605ae0b5853e86030b941808aae85e704fc1e2428389e6119a0bec03d02bd00ae25286650bde05f431886cb0e2e0d6c01585b90dde19a42bd82830e360e7c34e4283839a01bc1c1819303520a0c24d81e90a2603ec07e83fb0e0e099c179439f8b721b2c044870708c2121c38c8703070210fc1738a7a85070e0c25c84bb09ae127428c839f00ae0a0c1fd417d894a1c5c1ad802b086a022443f85b90d3a1b2c38385ef03a205f438c80fd03ce12e426b840e82fb11840be440f8702104c20a83cd1132103a252c4a50056022438244a58d921c2425286ed01fa112c317866302a62a9a376c88f0ccb21fc01544a586b61b24015843510fe223c33281d1094a05f60be8446894b00ac1ad85b9069a1d4a243c43505d621a4252417d890e1054170817d0dd91bf622586fc8ea7104c389c46107e10aee1c782bb159d079659181e482cb064c0b246ff87b21c4a136c26905ce03f4136835483f70afc0fd407180e212922a1c0fd0a851bb63e381b08bdb02d404f45a78026027a2bdc57b0cd1165e385833d0dfd15fe11981fa8afb10ac21787c08af7054c318457186e6027a18bc44b0cc5000e001831689bb000c3a944c580061372004c003001111b600187b088cf000c2b8442380062baa0b0c00302c1027e001809e804f000c013439b8006294202cc3950a8900ae44d802b06de00ac1ad805907360b44435886d08461c0c38885ef0cd20344425442388961bf4386866305c610e41c181cd1156108c275806a873700ac1b7802b00b20d8c1ad844706ba21f443580ad069621b4233844b0e3619a41cd863088cf1c3431786630737064c0a988070fc21fe2168c003165213cc2364059913600ac1b7805905a208741ad802b16520dbc1cd80ad069621b423380470af6112c37785a50c6213142f7457b8dda15f42f5862f098b01bc49b4047808e1052233c36f082a104c16d80b1036a2a5c1f883bf959e0e3c44042d180560dbc015835b06ba016643580ad10da0164381871b05a21a74171838309d60744220842280b3112c2be86fd0e1a1a6c26282e30706074402c435d80060d945948447084a0dc41fe809f06ba21d42f6812110f210521cdc003013211b2168c6ef0e060b44388437b88ce169a015c89b00060e6c1ad802b015a0dcc1bd83430afe)))) (q (q (q (ReplayFast.packedGroup 6 0xb2e163855905950b3631185590c8d050e01e839e808f00f41cf803d008e112c32180070e52181c16680530685011e01e80470896190c00387290c0e01bc0a187c306260aea0a1c6b502860c5c3bd434380de2b0a19cc33905c611da18cc1ad036a04fc00b8128860f1ed440781850ff10bee0a8861c859b001c33e84070d690abe225820f000e0e820fbc56512c507ce105802a838f07dc0e3822083db100c26441e184660fa20eec0dd0901071e06d831883370abc2454119898a204a066c2eb06921372047c3690985021e54584e0807b021c263808f07921a2c047803d0866021c595879d0792066c22586550d721a7c3588623167a1a42047c087007a023c35d403d807a21fc043403d8892077401e8449010e07b421981c7059a0f9421d84430a5e12bc29884e503ba072c22382fb040a0ebc215842d036a004c08c811b03e6078406642fb889609ac00a876e859b1f7404341f3884601fc0da41ed889207740e383e510ba00f412741dd810e131c04383c903ba1a2c0f587dd03e50776219808716560bec0e383e503da07741668453094612d43638289832614fa0eec43b0886093c298844b0c6e191431f81dd0c5107b6043808f038e0f9412881ed049d07761728376838f021c26380a507ca021c2198b2b0876110c29884e50896039e338866b0cc6082441b408f83d610cc595887d0829021e04381c7107a023c0ee8342811f07740e3808705120c1c04782fb0a0e0f9407385fb0bf2174c2e58169070a12a40a684990a22063c1de824b0bd1039e04381c70512039c37583470e3d039e043808f05f6071c144830707ca135c229814d0952112c24c84d90de6039c32e818e83bb0a24047808703d607741c483fd015a0804431431782d2246a144c31705120d0e04383c90d150c5e183808f05f6021c0e3850707ca110c2988a9108a6112c31b4307810e071c1d94289811e021c0f581dd0dea21420e3c289010e071c0e74289860e021c1e4868b05110bf606881d685130a240e3808f05f60f9417e81d701a2177410485da83af10640eb8442860f0a2404381c7011e0bec1f281eb040a10240ee88ed05fa0d142ed86950d92188217ec2fd0a62110c20d84370dfe178a17eca9109ca11c417e84210b910a2606a81c7810e023c17d81c7014a0fac1f2843b088614bc25787e5089619620eec62d0369071e043808f05f60f240b981c707ca10cc0ee8447036a0db454f87e906de0d2a0eec24f0876110c2988a9110ca21aa0e3c08f05f60d141a185eb0e1621940b487e10945023e043826b0892021c1f2871703ba222a043c08f01120c1c0da8a9f05120ccc04381ad0a3e10cc223819d00420e340e389fb061e1bba043c389010d0a2604781b5153e06b409f84330fd2111c1448309038e0672183c08f0112112422584330b5a2a9423184470426086c1848307035a0c5c2ef8b1b004e03a42ab83310862220428f43178d060f942218531096e064429f86de851310cc2a581ea849f10ec41a8452811f10cc12782fb05120ccc225808f0c4618bc3198645067e05a431d82eb06e60c5c1b7882f0282191c31f826913ae28140c288a101e603bc30cc53b10e9023e12782fb0c32112c0a6808f0e16199c34d425d83960972047c619029a093c17d844b011e1a7c3958667839605a412ec05109dd023e144833f0c3205341f2824f05f6112c219825d0d321784175806f06e60c5c0a086b9105e0dbc3588269123a275c54e808e84bb053417d84530952126424e84d90cce05c42ff8317031e182c1b7825704ba154c301466785f601bc0d4865d031e05a43ac83170f06064c36d465d84ae097414646198512093c17d84330cce1974270861905d6112c32a85d506e605a40378141062e123c417836f0cf209a40238926862f07ac576836f0f450a2612782fb07ca0a24268844b0c46191418b816908861f8429744d18896186a144c24f05f60f94144814d08960c5c3e684430a622a442298690862f10dc21d86b685130c5c12782fb07ca112c32a85d50cd619fc21d806f02d2110c298853509a21444387848f070a0ef420a822d058219d4144836f04d219e2387c1eb082a0814430424f87ca112c2248487154a1aec387872f0d06192403784530396053425484ad0a5a127426c85390eba06a4221836f03221dbc447824f0515223e13382690a46201a30cc619068e186a445c6bb0a8e14c42438a9110ca09aa430c2c10519093e12782888cbb19ac1a3865c8ccf199c1a3867e89c321841a384e08bbf112c2248505067e1c3a0f9c5df03e62bb2430c675067e198a2efc86115d9174e2e985cb08a6177a442c449007922065308aec90fb2964576435181fa0d420a4c14908610e6e03e846683f707ec1e5414982920e6a0ffc21d07e207fc0154879878e06c243ac34915e521ce224872e90db1ccc3b982690f25216e1fa885a90d7112c2e6485d8896192242cc853159d1dfe225826b0efe0dec397485386ae111a3ccc787089a1e62423c503108712bc3f2483d88961a923dfc44b0e551ec622687948b1f163c3b845c18b821b82001c7b100050b1e1638746828705cc09f814307fd1bd658a83c9032d1bbe07580f8866b183c2fe83350c01169630b844d0c1d137e26f87308aeb1d5458187708ac71cfc3a7822d0df515762f385a4890b01bc062423d847a) (ReplayFast.packedGroup 6 0x1d3c30987870e6a01bc38c82c5068208242748302855716ec137879884a3082c38c401980320aac3c840198d8221fc12887970d12072c18385ab00321612155c87f0e9e09443cb8787060e1cd42198b2b0eea14ac38c425190fe193c34483070d821e6420983cd029a114c25484ab0a1213ac155879108660c4c12843078f3216ec14140cb819600aa17dc5e501a21aa2090c1210c3d0bd604c84f304e90bc60a882f085e70bc43c781510c3d0bc63c7864c810f021c05241ef83de2aba177c1cb02d2107c229425f83961f9402884150296097c01a42d387aa07140b4870108a50b3637e870285970714164c14d034d0b1e0ab8155004d0af615e8334827704ec20642b5856a0ebc2598414856b2b2420a42af808a00fe01f81b485572c1400c83a0836f1dd40b486b2813b06dc55d809c855315fc11a42a587a60e041de428196560f1a139c555027909c6265866084bf12540da400d801a097a11ec6110dc61dcc436823d01fa26920d7c2c5035d098e1c68155075d09563f5803c84a31c643b1874f0a661cd2127c14d05e908de1e7803c845f00a41fa89ea83fb204c3a5414f8c2a03443a8412b8e9e034430941218c7203442e8411f82561a3205ac07d016904060a782fa81af0fe44f040bf81fa2ab2050c3370a910206164878d04c61c72025c36700960a9203dc7cb0b2d01ce1f0838f05e5015e050807f10fe01fc02b807300f60dac5398083160e048405f8271021101ee4898a9b0fd501ce02b8013050601fc02b836b088e0e640ad8013023e02041b985a700f601cc06b8b0c810301fc02b80130732056c1b58447023e02042e78b0b03fa01cc03d8100823f0dac08f8a7503fa15c42e741fd81e603d4183408181b60202023c0471045015e03f887f006a052c02b87530892112c0e7826b05a61b7a0edc025045d015e03f8399006a057422b805708ce2a6c2e3415d82b600d206ac19110f501fe03f80a187be0e64015407f82ba16e403f80a10ab2028403f8709107a0e0c06881da814301fc009838302ba035421d8753089619c432c8521067209bc33a407f82ba16e403f80a102ba229c224844b03e7121c13586df05fa0344529836f0ede0b94207418f884a09c2050c07f0ea6229c0ae407f80fe063c05041dd896a07f2050c75300ff057400981dd00fe094405081f30a62110c137819a80ff01fc0ae41f382a60e420eec15d00fe123a0c7c399100e112c0ee887b027e216a0aec39907ca063c0ae81cf889621ca0aec1cf031e00d40a581f303960ad43df815d089616cc396415d90f62b3c0ad815d082a128400882ab04570dbc0ff41f3831e09520e7c18f089619aa0c7c3e5045600d40c7814b0896073c044823703e61adc237865f0b661ae211bc65f0569073e22582370d4a073c17e418f806a052c22586550ea6093c0448679031e19fc20a846f00560b04154848e831f10ec1c08b0502d20a042818509031e143c29a83bd0886092c015424f8caa10ec33880a506f508ae11583df005508ae115803502961c240e5824f0b66112c305424f806a052c115824f0e12072c15a843508961824567885308dd093e384843b089617dc227837a846f101c254850903ae0e82115c44b0ba908861a68a6083e71c54254850903e60e820ffc87b027e0efa0f6c43505d61f1a0eec4490d761924232878483af0e640f941c787a6120a0a1c807046d04a61ca827281bb0bbc424408f870e1c1203fcb290505014e22581ec808f090440d4035807a0f9402380350286014c04780dd151a01fc08482f10046088443b405380a600f41f28047006a15ac03c809f06e6071a01ac053007a0f94023803510fe0f943a981d7073d00d601e83e5008e014c0a181dd06ea0ae415f888707de05d4094803501ee023c0ff41dd807a0f94023805302860dcc44383ef02ea04a401a80ef01e603dc08e85af045610020a1c03d07ca011c029836f0286071e2248aa514a61dfa0a1c365038d014e1f2804700a615ac03c846680a700f41f280470286014c163815103ae112c32f82cd0b661ae436e824f059e0ccc10281dc83af0544225865f059a13042d984a90e5a1d1c28482ae80a7050c01e81d70332135422580070c861ca43b4877d00a62ce20ebc03d07ca011c0a1836506de075c16582c6838f10d417681c709110b2e0a8844b0cbe0b342d986b90dba093c16783330fde0b2a163c48f09a2112c2c186590a061484107c1931639075e35685f5041e03ec08f8a8d019e0c440eb86810da1083e2258007154e1b620a1c03d07ca011c02bc41306ba1c4a023c0470286015c0a8844908961aec38a85590dbe197c3c484a3056a12d43c2838f03f9015e023875280ab0d1417e4047808e0c6401e81ad027e06d420a80b10a7a0fc41c983ca808f011c02a875302a2112422584870d761cbc36f8649049e0b3c5538333040a083c07e826b044e1dba02ac04700aa0544225865f0b660ad40ea84a9094612b4284849d096a14e41ce83a106fe105c20e820508860ccc1a18057062e0dbc11382bb058d0c5e230876d0dba1ae41a8860a80af0c5c395860907fe01bc0c880568687197c31481fd0599015602384d1029e112c32c866b0baa195403780550cfe0d0c1b782bb091e064c24f43438baa19642308679020a123c0cc80fd0326268202ac84700a90c5e35c845b0f05)) (q (ReplayFast.packedGroup 6 0x2442b9401980be01742d885670ae6024425e848d0032156c08a80890b2100662b38573012212ec28c84d906ca1f742da8ae30b7a00641ae858915ca170a006c1e9010d002e0328397001615c4006807701b1003621a806500b2019400585b901120e5c04d8275004e2bb4006400b80160072032ca8b00c90366008812d019900361a48023001a0332032c2eb086a1f1c0d885b9002e01941a482eb086a16540d68077027a05f411180e901b203e2111c435004e074c2a24211956e06d20afc057073d007600e81b902be15820eac1d5010d080e555805083fb0e2c101403f807e088a026c3d30099077e1d48045063d066e1758618801b003443340df8df220cc12b824b1415037643889af048e26b203dc0ad00ae07f40cd807a80970d9c06e8003042a037c113804a8337084419e80bf0bbd01ee108833d067e18bc108833d0d320ccc0ef814b010e10e40cd85df100201ec1c28475063a0bba108c05706660f9422586ab010e1d5c3ad81df0296101c28284a9017e2004263849909b218ec166807b0bfe0e1423a82e110be1c8c32e85d683fb00ac1a3847f005507a655780508037189402b8626801b008400d82110019026e04c809b0ae107960e583b882b30074005815883bf1ef401e41cf965209ba0e2c1cf09bd05c63a9868c82c701941cd40bf810e02fc20983ed0d7a005421f81cb02d2077c25884b702c60ea40d681910a7e1b820b1c41307da02fc35e801502d210fc04381cb03be12c40b18a9102e20714307807903fa01420e2c56b08cd05c62a88865080e0714095814b0ee216e40d683af03d61cc40c8837f16661e2a05fc801082608cc05f84370866021c0f2814b02e207a434d825f00a105c62f0817104b9079611980bf035a09540c881e50bc108ce043810b08260f3420a8237046600d42ca82db02aa0e9416e819c846f021c16b80b1006a06c40a58191046e101c25184b5058714fc02842378d360154044823700a21ac40a58aa8846715ac2dc812b05fa15c405640bf88261adc21d870b017e18240f4c3cd010e161c1b482550256052c1a280e78f9a014205fc70b079a021c35b81cb00aa02243b582370296075425184b5017e014202ac0550255021e34282330d06021c02b81e8810f0b0c342867f07b210dc02b867d05921a142c383690fba021c22e80e685931a1401a822f0cfe08cc34182c903620f1c20a42c98caa06440f2c0510a4207943f242c38b720294342867f086e0f6432a84430a5e12bc3f28050854f2c640bb81ac84671124342422f80fe1a120f4c8010cf901fe117807f03d21d4c4288233162a00f2119c43315da04d420a41e9854e0f94247822f0baa08cc33f84370c3607a4298844306661a5c27041e982c612dc1c2843700a214840c981e90a4e0fec07d80fd05c2099c56c8678854f186c119867f045e17541f2866b007a123c2248683082201bc32a8b19152a05a4191892b124e0ea41348663124619e41048089025508be153822f10a22c5441c803c846708cc153c0570cf908be30d805100ae19f432a848f045e19fc119c801099d08be219843b070a20e42638b2b0cd604ac1e8867880ff01fc33e41fd878a1a120e2c0cf01a207f206ac47b089a1af408f82d301aa1e6202cc23300b103560e2844d0d8a11ec08f8453094612d42e081cd166a14fc06a879a838b11ec2e0811f0f1a07140a682c9028602140ad822e80a31b8415380510892200436f40518db6014432c42a7854e1b82155c20b07c605441db8714854f015c36c40518dc20f6434881690876197c02b86d909de117c02885390296110c01e83330f7a1b1a0c7c18f0bdd0a863db882504822072146c3f3075509fe577803c84a304fc54b81ac849f185430282690be506fe0df8a951575083e11687ff119d0776100851483930bec32b41bf9576297c0df418f8bfa18042f9818f039106a62f786cb0cd22aa43834085886606a2025c2a7010a0b0c02541a990a21cec29b8a5510d20cb42be418f8c0208b42f7412b8e961a94338812b0c6e015c3a184330d9e09ac400825f0e8904ae09586cf0d4a07440c783890ce21bc40ee84a2831f1d0c02b874a82571d1c338814d0d9e07345558117841e128a086c3f50f6e1fec0c28810818b129417940a98fb6111a00cc18f088d005637280150032031430984330d8216ec34480a90e9e02243ba80fd155a12e425e84a709f215445558845019e052c3b18875035a0bac1a4821b042614ec58d87f681530054344861301a202a43ba878710960dbc3b140a9802a184c3608865094629f428e40158d12031443f874f0f0e1f743ba88390e6a1c64104852b06821e5c00a88510152138a062c79907e2104a045c4a70e29006609580190b721cd200cc6890c9e1b0422980190c26193c3c3806f0e32094409584a9094612ac26c8a7d091a13fc1468205022e043406288750115031632780190c26094425484d9051a081424e806f018a1e4409585bb01be036421183af029606a45598851049d022e327861300de09fc00088130996022a086c0cf021a204c43a877514ee1d8a08bc117019e21d43b1833b06f909463c382c50e3103163cc80c505821052127c79703261b92062c5ab04a2193c00c861300de1e6444680c482571a243a780190c26193c36081cb02561d8c150824e82570aac32780190256) (ReplayFast.packedGroup 6 0xd40aa856b0b0e01a40ce81b10066027c03e836d00160dd2019c003006a05540ce8027003a02642ca85b906e60f940354027806a000c0ab815504a215ac2c3801d086601a401983e5033a06c42e3811b013e0afc10c804b01e2032409d83f30862009c047807b09f9012e07c837307ca0ccc03a8546806700d40018839029615ac03483890082027c2e381910065010609488888067112c10140038006013c009826f006a013c41c800301660f940634003806a013c41c805500060f3c1f2807b00fd000e02a8035009e20e4219803300060104182804a8067052c02a83e5006a10cc0348033017e0e942094055806a015404281450f75015601a80550272214202ac04f006a0514042838900aa0fcc3324055806a0e242198069017e00d41c48055010a0ff40a282f708da0a3202ac035071210cc56f8430809f00d4027806900ca112c1f2803d0296021c028812b00ee12ac27580c300aa180c24b85f08187021c437858d0bd5019601a803d162a21440a58433001e01943b28159066601ec175813d0082058418a40bf8eca030a027c035007a1d940348109009e036c10b404f80d200d401e8765021221fc219849303ea02fc08e8aff006a00f40a5804f1002221403240cd8172006205fc035007a2c54428887f019e00f40a580cd08960f94043805102560d1405f40cd807a052c22580510e1a18bc0c98202818709cc11680c280eb14bc22584490ea6050c35d80750a0a11443b740578ae203fc1ba403f88d200fa01ac057006a104c1cf403587e20fd4066801300d200d4237815d153610543768466819b0fd404ac013050501a6044809500d200d40a583e506de015c35683110896039c0434069819a02541b882d100d20f941b7807b00ae1ab4221853108962a44003406980d203ae279809e800f0144290800703a903360af809586de03ac0668433165601ec1e680950206007403fc44b00fe04ac028852105fa17342f5852d0bfd040e04a83cd00d701ec2a3853100d6121a019c07b006503ae06f80cd107e0efc1f940df803a0512035c4e50a0a09ac0358752819b0f942198b2b012a104c063c44b089207cc3a9406587ca2a9403240bf88321f3204ac3610b0d022e2038aab0d1d00ce08a8546804f0e2c41d82c7004e0abc1d8402f82d2195a011c34706821d0200ec01d06de00ca00ec56b086600740058571004620e42e380c715da016417a40238ad600742b8800b0866111c279836c803b025420a8801004610cc223887f002a041415385b9017e033411c802f02962a6c1e38aed10fa2b2413381a901d6043c045830b003a06dc06f40eb8c0a0074300402f836a0a140994023805e0254011402f8866111c2b5828306d9008e20a856b100208e441c810b033e0a9c08180c707122bb4233834b10fa0ad417a80b1015a008c08480eb0f8a033c01787ff0e0e1bec36585770cd100be4628841024a00bc441410390020a9c11c81ad0826214456483a908f202b41a580150f66091410785a8806715ac40080bf0866111c04487dd150a105416080cd018e104c576846706960f341ac80b1015a040c019844b031e0052081c56b08662a1420a80890fba0334063838908ce02c40da84131002077c15a834b032208e415380bf012a005408186570cd205a406f410383de1a4c36a884d0da5033643c81ac818f067454d83c8812b112c05f408d8a622a441134067810e1e2c32581a700a1017e2e6844b0ba1003e209800f042a086c43f814508660fb41d1825b04fe017c21782ed0332019c0ba814880bf033400783a307da096c13f821510fe086c0468213028a10cc06381ed06de04141a485410282017c0cd80ef012a1744127814d1061031e066800f074610cc21882b5088e0c2406380f8819b003c219830f088d003e43f81450866003c2cc836105da204c081820104ee046409e83ce80830104249400f832e003c009847d028a10cc17581dd082a06fc0fe8493075e0e34066400f8026003c00880cd032f004c265846680cb01943e68222828b0e24428823704662bb4428821b042a065c010814504fa1e8a119c851071208cc11bcb15075d08ce5768851082a0a3c28d8196845b2a543b282f8844f2aac111413182ae04c401e422388960142051c19f0b2609ac111836f05061054390831308c21bec2a182c10866005413380a30e99088e33987510da6088c25c84a708a61aa2111c2890ce5024e2148447159e07fc42c8373052a2c7a00cc0190125080e043816b00a107a6028844b0b81022e04586d483cb05a40f2408b83d2022c3aa41e98cee07342198089150a1cfc16680ad0a9e1c92045c34d01fa022c3b0880103d20052045c677155a12e404586ae83d31d5433b86af0daa03f439c416d829a1f22099c26303d60672096c67b002a18143aa86d70e8211cc21e80d108b2138c2ba4115889614c4548807681d3078413a40d9891e05443c9409b8bca17441698616812303444258b030d2604cc27640778406021a03ac44909350196225822e80c70dc404f40618cda1764037861e80bf123c33685d90cf6196c337861e8033017c00c806300e9017e032801900be018422580bf045e157c0a6816d00a1019600c80570032112c2d140638892006202ec14d1585007652782e7087a08b419d8324803300642ce805f00c60d4c2b384fb097e))) (q (q (ReplayFast.packedGroup 6 0xb7c0a740178f021ec402386bf002e193434380550ec200e61b781cf007101560e584c1094612bc18d844103fe2a0c00a4047802e193434387930dc60734021c1170981005e00b8413114e0fc41158460802f1e4c34386e3039a01ac3b083f70056005c0d680bb033a00ec28f814705c2010c3c0801506760e1427840178b6e2a6c0d8804100e20dc402a8089008e01141a58017019501c62db8a9b008218440d8802b0dc6001408280fd08ce058c04c80b1015e21b423c804501b901ae1fb836f000a1e0422687950dc601ac00c86110d0e07342db80eb0e920dcc3b0406b8dc61e041a687930e661354035802b0a561d34005819900e101ae34381cd0ec21d24035861080e301ac082823c80d71e043c9873310fe00d43a680050a5600aa034c36f000901964f6824b13dd00061578001043d016600081e080ab0004542405380020162023c0010501011600082a8808700040fd403b80021f1a01cc00100e100d60008b2a80630004060402d800204f2011c001088d007e1b180048033000452b4009879a01ca002c003000a00243b981510cf5001633d80050e4e00243b9886f041616843bc86d7111a0b3a004c0090b4200743bc40098b1e002440080148013190436b80df0cf61acc3bb843f032600d400440058002295c00285a10892001600c8005003e000c30286b30ee61d040e5877110de008c10686fe803f000c00c80050d661dcc2dc886f05561c9a00cc00500061de400e800f0032167c06f88010eee00541c2826f025900663b886b30396181439380190e8221bc10480230dfd006600e800e800b000c33d4001803200143e08000800b22bc00c400180322a7c00c80f301de03dc0158003088a10d4091801f000201a43f387c30ff2044c121800480031f3c3e981a50001007e0158019086610d4213864d0c72048410687d90faa0cdc01c8525066218f200cc02d082a007c1998435015a109c01580450496014c198803108660394052826104ae006410e853d0faa02c41eb84d70076011a00cc01f005601141308333086a02b4213824b00a60cc402182b90062095c00c87d50fa614a442b807500fd006600f802b008a0984125805304ae0ccc21a80ad084e0cc418d80310866039405283d709ae00ec0d088950fbe207c0dd80470fda0a4c0418019102d014e0188435015a0cbc07687d6808b007c02287a1006203b43cf4045803e00ac07180450f5a10cc21a80e5041a1e941bc812a8033038415880b70031011e21984a0807700ec0b74045803e0ccc2198435084e02b4018833100aa1e7a00fc01f0f6a10d402387af06960cac3d087b905661eac0dd831b01ea1e94066879e803f10cc21a8045057e007c023880f103607c403b8a5c803f0114032802d086a10cc222801f057e03aa023c43506520d2a022c02b086610d40228053005610cc21a821d008e202440a87ed0696207c18d832b03760acc3ef8019017201f2022c02b088a10cc21a801f008a01ac120802d04a60b54410406b805610d42198445003e00b416a807a808b0234035880b030a01143fa408d80d600b416b84350866111400f802b048e02342b8834a811b209c16a802c808f011c12b824b102901de234807680ff1fe401887ce80ef062c0c2807707821fea029c0530bcd01f607a87d480f7205440c82470f5901ae20a802d805a10cc035807b0866062c0bf807c80d710cc01687fd00d60fd4408407b8f5201ac03d407d87ea201203bc07700fa1e9c0bf87f080fb061414b40778f561fcc0bd87fc80d310cc062402d886600b41f783e702ee01a43fd81ad018901a6219813700d100b603e802d00ee0f043db8185152e1fea03ec433084a0fd41e1402d80ee20441e087ab005a20344058247005501de219807700fa1eac0c487f280fb062c21981870f4e01de09b815b027e05f2016c077005a10cc086407b87ea1eda03ac1790fa1010e15b8445005601d424888950636010c00280a8805b0114016406b830606043d5406982fa056a016c02b005a01a4016802b08660adc03b87b700ea01ac0ed8329046901de2198028808b0114219843502b6076c56882250536084203ac26104ae2072035c81b04b220aa034c2a100d206f43d74069847e09343d64065886610d402bc0030ab90126024818c80ab010c292402b8006213c01580550c6100ae33486cb033e015c383869d0056200406f800f002a1c6c37d8385087e163417281650bde20e412240578cd200ac3ee85ef00561c4402a800f0df60dbc04882cc80ab0074015404f809e0e64015820d00061e2c30a80d3091e0364156404f80061d42025c2c3010d01062e38466807b0d3c527873c806b12bc25a853f15061a4a019c413079a06bc3344027880a0c9a004c4a30de1000e01380030012052c3e0400980660f940048035000600740468546806700d4001801d0ea5002601a8003003a177c0198009029600d40dc80270006002c2b880af03620644052816b0d8d00260018035071204c400e843300d21eec0f58195099a024c0044033804e000c3e08027006a000c0aa819d1159009e01a80030b0e009c01e81ad036a0a7c0994027800600d42b58587003a10cc034802700660e24020836d00ae02d414c813510062a82020c03500660e24001856b003a10cc03485b9008203a429181ab05b217b2019c0270006) (ReplayFast.packedGroup 6 0x4c00b8a8b0016011401f8003038a075c07281c502a61212009c02d05d2000c16c808100620d2405588750022086c109801315d20eb401b80410036023c523842304d20342009c00b005e00ac016887501560044545803105d2000c04082d905d623b449d87650a9a018428b80150026026c08889b0805f002c0188033002a1534353402b805a21d41a4803105d2000c04082d912de00bc4b6802b12ce016c4ab818112c100de1a48031075a023c2bd402f90aa25b4017896e806300b4055802d00620ea443a4031806200b41748003038900c601b8031005a000c174804902e201340058090809b020416c806f029a247a024c00b001d00de1b48044806300b443a802d06d20ba400588ec805b002c01680310dee0e9c1d4854d012d00c600183cf01da0d242ab809701da0d2441682eb005a1bdc10985011516002c03488ed010a0884020851f006e039c134803f0c1a07a2016c0ed06160c3c2ab83af0756000c1f982eb0d4e00c401681d2808f005c01f80e502a6011c0ec844d0cbd011e00b810102e2081c03840458006039a01fc00301b1002600480770122021400a86f1094612bc3f28070807b20e405a80410192161c43f85c7000a08c41348571007a031c09384f709ce01545374039869e099c5764037817202d405b82cb00f90026040800907ea0b64062815b13ed00d622680c68053000c014402b849200aa019c3db005500be130802a804f0d3417c401d869a09e200dc34d04f5004e1a68106800b0d94002401186c20012007c40b01a9001e07280038022000c0a280128007000c00380cd0505001e003801500820e1400d800f07c2005c070856f0065006e001801b00f6023403980190126038c02f884d0b1a01a4035401b8006006c06582828037001c00a843f08a6128c2578a828007001c00a8003016e01f405d80110172114c42184a28007001c0ba801b0026037c00e84130056003c0cc8007002a00d41048003005e03744fe83a913a1000e00980df003a104c0158007001e00d4104801b079a00540208385000601fc028865f011a019c21f80a1077605b40e181c1004e0bba001c0070026037c00e800f006a00ac020852b0006001201ac0150126026405181691612036c1a580ad1429000e01583410026037c00e802b0412006c01a80030179006e00980df003a00ac00780410036053403d808d09ae024c0e682090a56115400280350005006e00380150026037c00e800f02960f240b9802b03320104043802f01ba02941da89ff0a5601a41a54013802600440624013802e001c00a8013095214241f08b048027005c00380150702004c020801b005e027404f83d3087e07441ce8aa30a06004401c84af0a1e03040f183210549006e00b87150035004e003801500260f4c019c55900372aac03a4013800e00541c0802f013a027c1e9843f03a201341ce80491546029c2818011095e12d4287805902ce078c0e382a50d460c840134007812a20040158011002e056c0628413079a001c01c836f009e001426a83830b02140c285850d0a26136c2568033041609a459989e7051603740d182ab0035001e00382b9008a004a003c413079a004440080c5002e0aec02785810a1a12b428584db0332056c04a802b000e00cc10582c5050e035c4fc4033811602da009c01105760664400804f018a056c009809509a609c4011802b06c20d5c10e80570696019418640118826004400c8415058200cc00e8057006a00140158017079a0fc401b8461008100de4ee850b09b613ac2a980bf08d602ca008c41508260044019801d00460db42b583f100c60dc41b78251016201141e583930361004601b801d0022022420a803f036a076c011829101d62b3c1f8804681d7105401f81b10422067201fc29d00450046019801d007e004431684a0806f007401b87c081131054019834b0ad60b5c2b84033882a022400585b904e1000e001803281d3000c45140178006005a017c003005d019e00180668147000c05140e780061692030c00300c1026e001809a81ab000c06a40e58006047a071c0030241038600182f0802b000c00a40dd800608a206dc0030ac50366001847a81a7000c097408180060202068c0030b15033600185688197000c2b640c980061712063c0030ecd030e001875e8183000c33b40bf80061c8205dc0030d4102e60018634816f000c33640b580061cda059c0030e6102be001860e8153000c30b409f8006196a04ec0030cad026600186a88127000c31c40918006194a046c0030c95020e001878c80ff000c35e407d80061b3203dc0030c5501de00186e880eb000c34940738006189a038c0030d8901ae001863c80b3000c30f40418286000c361804f091e010400e8801001e00540a7843f03c9013e00180d9002e123c02086150b7e013c0a186e71556128c25a86c303ce03ec07e800506c20bb41b8835f01d601642a04041800601ac2df814308ce010454d807880d7050c001887f0d861d4432886e7091e1bc425484a30a1212bc3f280151002005c2cd802a808f0274015403386e20dbc0358033008e08ba019c00f1002005403580470cda19cc0198676808f003c0238199100203440228563069602b450f406b801e200400a81c90bfa18542f985d90c020af41c281cb0a920156104802a808f048411d822901a2)) (q (ReplayFast.packedGroup 4 0x5c2c3803d000a067401d8021004a009a007c0150002002c00d800302e208c4004884b019e00440208091032605b400780fb00d900560048003001608c400d8171002a0002008c0090006002c118800102e2006c008801581a6212a008c0090006002c11882e302e2006c038831b004600140ff80151052005c3f284b109ea00e2004c01b0006002400880c902e2031c2b8801d00f20d6c2e3401d80060044063802300161f8a008c44d00010026001800901c9003e02e86f08013006c0e68001089a00fc004804300810026001800880170004001800b006a21fc003800f003607343a48044801f004401140018006020c059801f0052161c00d8087039a003c0208001001621fc00880c3015e09a417380fd04da0d540c884f7035a129c1e24001803e02cc095801d00060b640408055069602b40008a38803b007c00d80870052161c059812b001e0104001837305b2020402a802b01d20014134801d000228da015c30100d100a600d8087001e010400b83dd03f1007e00780410036021c165808c801f003c56781ff00a6218a007c00f00360054043807f0fca12c454884b7155615e4025401b800607a2009c01f0045002e00980290036000c00580808037006c005c3670156033c00981b3040a000c0058017008e03940fb80d88037) (ReplayFast.packedGroup 2 0x42dc80070006102c0f4800b00120014001840b01ce03a4006858d095613ac03480c305c602b417f400b84ca000a004c44d0007000c00280a900ee000411881710b1a004a002c0190003000422680090636002c00d8003016a05c411881cd0022010400a800f0546)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17745 : (runProg 6 (evenMask 217) (s17745,get4 s17745 0) p17745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h92 h96 h100 h112 h118 h119 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u94 := (R u96 (R u95 (R u92 Z1633 92) 95) 96)
  have u88 := (R u96 (R u95 (R u92 Z1637 92) 95) 96)
  have u80 := (R u96 (R u95 (R u92 Z1638 92) 95) 96)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s17745 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z1704 65),(R Z7580 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z5027 u124 124)⟩,⟨⟨Z291,(R Z6788 u80 80),Z291,Z291⟩,Z1925,Z3424,(R (R Z5399 u90 90) u112 112)⟩,⟨⟨Z621,Z6912,Z621,Z621⟩,(R (R Z2161 u46 46) u58 58),Z3763,(R Z5676 u100 100)⟩,⟨⟨(R u20 Z977 20),Z7220,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 Z2509 57),Z4516,(R (R Z5841 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6634,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1761 u100 100),(R Z7705 u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2947 57),(R (R Z5210 u91 91) u100 100)⟩,⟨⟨(R u7 Z336 7),Z6812,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1971 u118 118),Z3550,(R (R Z5462 u91 91) u124 124)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6959,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2204,Z3825,(R Z5715 u124 124)⟩,⟨⟨Z1077,Z7308,Z1077,Z1077⟩,(R (R Z2586 u54 54) u58 58),(R Z4650 u112 112),Z5962⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6727,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1822,Z7823,Z1822,Z1822⟩,(R u57 Z3034 57),(R Z5290 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6857,(R u65 Z421 65),(R u65 Z421 65)⟩,Z2030,Z3613,(R (R Z5501 u91 91) u124 124)⟩,⟨⟨(R u65 Z851 65),Z7056,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2253,Z3881,(R Z5766 u124 124)⟩,⟨⟨(R u20 Z1183 20),(R Z7421 u80 80),(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2649,(R Z4722 u124 124),(R Z6042 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6751,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1838,Z3341,(R (R Z5354 u90 90) u100 100)⟩,⟨⟨(R Z491 u90 90),(R Z6880 u119 119),(R Z491 u90 90),(R Z491 u90 90)⟩,Z2083,Z3696,(R (R (R Z5570 u93 93) u112 112) u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z7123 u88 88),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u126 Z2380 126),(R Z4228 u112 112),(R Z5805 u124 124)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),Z7507,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u20 Z2681 20),(R (R Z4959 u91 91) u112 112),Z6206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6502 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1723,(R Z7586 u88 88),Z1723,Z1723⟩,(R Z2850 u63 63),(R Z5037 u112 112)⟩,⟨⟨Z296,Z6793,Z296,Z296⟩,(R (R Z1948 u46 46) u54 54),Z3430,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6924,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2173,Z3780,(R (R Z5687 u100 100) u112 112)⟩,⟨⟨(R u20 Z986 20),(R Z7241 u88 88),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2538 121),(R Z4547 u124 124),(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1767,(R Z7714 u88 88),Z1767,Z1767⟩,(R u121 Z2953 121),(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R u7 Z342 7),(R Z6817 u119 119),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1981 7),Z3568,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6966,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u111 Z2220 111),Z3837,(R Z5732 u112 112)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7370,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2602,(R Z4662 u112 112),Z5978⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6733 u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1826,Z7844,Z1826,Z1826⟩,(R u64 (R u62 Z3275 62) 64),(R Z5295 u112 112)⟩,⟨⟨(R u65 Z428 65),(R Z6862 u119 119),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2044,Z3647,(R (R (R Z5525 u93 93) u100 100) u112 112)⟩,⟨⟨Z859,(R Z7069 u80 80),Z859,Z859⟩,(R u76 Z2272 76),(R Z3947 u112 112),(R Z5771 u112 112)⟩,⟨⟨Z1235,(R Z7461 u80 80),Z1235,Z1235⟩,(R (R Z2664 u119 119) u123 123),(R Z4922 u91 91),Z6074⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1879,Z3375,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨(R u76 Z523 76),Z6887,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u57 Z2097 57),Z3712,(R (R Z5584 u93 93) u124 124)⟩,⟨⟨(R u20 Z926 20),Z7156,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u126 Z2393 126),(R (R Z4308 u90 90) u124 124),(R Z5817 u112 112)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z7518 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u20 Z2685 20),(R Z4992 u100 100),(R Z6298 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6526 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1743,(R Z7611 u119 119),Z1743,Z1743⟩,(R (R (R Z2925 u118 118) u119 119) u128 128),(R Z5045 u124 124)⟩,⟨⟨(R u7 Z316 7),Z6800,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1952,Z3470,(R (R (R Z5424 u91 91) u93 93) u112 112)⟩,⟨⟨Z657,(R Z6933 u80 80),Z657,Z657⟩,Z2183,Z3789,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨⟨Z1023,Z7278,Z1023,Z1023⟩,(R u121 Z2547 121),(R Z4583 u124 124),(R Z5855 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1791,Z7798,Z1791,Z1791⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u71 Z364 71),Z6823,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1993 7),Z3574,(R (R Z5481 u91 91) u112 112)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z6985 u88 88),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R Z2239 u123 123),Z3859,(R (R Z5736 u112 112) u124 124)⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z7390,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R Z2612 u118 118),(R (R Z4667 u112 112) u124 124),Z6006⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1830,Z3319,(R Z5308 u124 124)⟩,⟨⟨Z459,Z6867,Z459,Z459⟩,Z2054,Z3661,(R Z5545 u93 93)⟩,⟨⟨(R u20 Z879 20),Z7090,(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z4060 u90 90),(R Z5784 u124 124)⟩,⟨⟨(R u57 Z1248 57),Z7489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2669,(R Z4935 u124 124),Z6118⟩⟩,⟨⟨⟨Z268,Z6773,Z268,Z268⟩,Z1905,Z3385,(R (R Z5375 u90 90) u112 112)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z6893,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,(R u121 Z2119 121),Z3722,(R Z5663 u100 100)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z7172 u119 119),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,(R u127 (R u111 Z2441 111) 127),(R Z4408 u93 93),(R (R Z5821 u112 112) u124 124)⟩,⟨⟨(R u65 Z1689 65),Z7547,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z5005 u112 112),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1757,Z7619,Z1757,Z1757⟩,(R u57 Z2940 57),(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u71 Z322 71),Z6806,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1961,Z3512,(R (R Z5445 u91 91) u100 100)⟩,⟨⟨Z687,(R Z6942 u80 80),Z687,Z687⟩,Z2188,Z3806,(R (R Z5700 u100 100) u124 124)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),(R Z7295 u80 80),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,Z2560,(R Z4616 u124 124),(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6723,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1816 u100 100),Z7808,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3021 57),(R Z5275 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z6834 u88 88),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u111 (R u71 Z2012 71) 111),Z3593,(R (R Z5490 u91 91) u112 112)⟩,⟨⟨(R u65 Z843 65),Z7018,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2245,Z3864,(R Z5754 u112 112)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7412 u80 80) u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2633,(R Z4702 u124 124),(R Z6026 u119 119)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6746,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1834,Z3327,(R (R (R Z5333 u90 90) u93 93) u112 112)⟩,⟨⟨(R u76 Z470 76),Z6874,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z2077 u100 100) u112 112),Z3675,(R (R Z5566 u93 93) u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7105,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2330,(R Z4114 u124 124),(R Z5797 u112 112)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z7497,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u20 Z2675 20),(R (R Z4950 u90 90) u124 124),Z6154⟩⟩,⟨⟨⟨Z287,(R (R Z6782 u80 80) u88 88),Z287,Z287⟩,Z1921,Z3412,(R (R Z5390 u90 90) u112 112)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6897,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z2131,Z3739,(R Z5669 u100 100)⟩,⟨⟨(R u20 Z971 20),(R Z7194 u80 80),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u64 Z2473 64),(R (R Z4486 u100 100) u112 112),(R Z5835 u124 124)⟩,⟨⟨(R u65 Z1698 65),(R Z7560 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z5016,Z6386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6434,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1706,(R Z7581 u88 88),Z1706,Z1706⟩,(R (R Z2770 u118 118) u125 125),(R Z5029 u112 112)⟩,⟨⟨Z293,(R Z6789 u80 80),Z293,Z293⟩,Z1931,Z3425,(R (R Z5400 u90 90) u112 112)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6918,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R (R Z2162 u46 46) u58 58),Z3775,(R (R Z5678 u100 100) u124 124)⟩,⟨⟨(R u20 Z980 20),Z7222,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 Z2512 57),Z4524,(R Z5843 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6638,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1762 u100 100),(R Z7706 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5215 u91 91) u112 112)⟩,⟨⟨(R u7 Z337 7),Z6813,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1973 u118 118),Z3563,(R Z5464 u91 91)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6963,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z2209,Z3830,(R Z5718 u112 112)⟩,⟨⟨Z1079,Z7325,Z1079,Z1079⟩,Z2589,(R Z4651 u112 112),Z5966⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6730 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1823,Z7825,Z1823,Z1823⟩,(R (R Z3095 u28 28) u58 58),(R Z5292 u112 112)⟩,⟨⟨(R u65 Z422 65),Z6858,(R u65 Z422 65),(R u65 Z422 65)⟩,Z2035,Z3620,(R (R Z5504 u91 91) u124 124)⟩,⟨⟨(R u65 Z853 65),Z7060,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2254,Z3899,(R Z5768 u112 112)⟩,⟨⟨(R u20 Z1194 20),(R (R Z7436 u80 80) u88 88),(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R (R Z2660 u119 119) u123 123),(R Z4723 u124 124),Z6046⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1839,Z3353,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩,⟨⟨Z493,Z6884,Z493,Z493⟩,(R u57 Z2086 57),Z3707,(R (R Z5575 u93 93) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7145,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u126 Z2382 126),(R Z4248 u124 124),(R Z5809 u124 124)⟩,⟨⟨(R Z1365 u28 28),(R Z7514 u88 88),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u20 Z2682 20),(R Z4961 u91 91),Z6226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6506 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1724,Z7605,Z1724,Z1724⟩,Z2878,(R Z5038 u112 112)⟩,⟨⟨Z297,Z6794,Z297,Z297⟩,(R (R Z1949 u46 46) u54 54),Z3441,(R (R Z5413 u90 90) u124 124)⟩,⟨⟨Z652,Z6925,Z652,Z652⟩,Z2175,Z3782,(R (R Z5688 u100 100) u112 112)⟩,⟨⟨(R u20 Z989 20),(R Z7244 u88 88),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2541 121),(R Z4548 u124 124),(R (R Z5848 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1770,(R Z7716 u88 88),Z1770,Z1770⟩,(R u121 Z2961 121),(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u7 Z343 7),(R Z6818 u88 88),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1984 7),Z3569,(R (R Z5474 u91 91) u112 112)⟩,⟨⟨Z773,Z6969,Z773,Z773⟩,(R u111 Z2222 111),Z3840,(R Z5733 u112 112)⟩,⟨⟨Z1108,Z7372,Z1108,Z1108⟩,(R Z2607 u118 118),(R Z4663 u112 112),(R Z5986 u88 88)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1827,(R Z7851 u119 119),Z1827,Z1827⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5296 u112 112) u124 124)⟩,⟨⟨(R u65 Z430 65),Z6863,(R u65 Z430 65),(R u65 Z430 65)⟩,Z2047,Z3651,(R (R (R Z5530 u93 93) u100 100) u124 124)⟩,⟨⟨Z864,(R Z7070 u80 80),Z864,Z864⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3955,(R (R Z5772 u112 112) u124 124)⟩,⟨⟨(R u57 Z1239 57),(R Z7463 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2665 u119 119) u123 123),Z4927,Z6082⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1893,Z3376,(R (R Z5366 u90 90) u112 112)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6888,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u121 Z2112 121),Z3713,(R Z5653 u100 100)⟩,⟨⟨Z928,Z7158,Z928,Z928⟩,(R u126 Z2394 126),(R (R Z4344 u91 91) u112 112),(R Z5818 u112 112)⟩,⟨⟨(R u1 Z1663 1),(R Z7520 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2686 20),(R (R Z4995 u100 100) u112 112),(R (R Z6306 u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6530 u88 88) u119 119),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1746,Z7613,Z1746,Z1746⟩,(R (R (R (R Z2926 u88 88) u118 118) u119 119) u128 128),(R Z5049 u124 124)⟩,⟨⟨(R u7 Z317 7),Z6802,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1954,Z3471,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨⟨Z663,(R Z6934 u80 80),Z663,Z663⟩,Z2185,Z3801,(R Z5693 u100 100)⟩,⟨⟨Z1032,Z7285,Z1032,Z1032⟩,(R u121 Z2548 121),(R Z4584 u124 124),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6716 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1808,Z7799,Z1808,Z1808⟩,(R u126 (R u121 Z2996 121) 126),(R Z5261 u112 112)⟩,⟨⟨(R u71 Z367 71),(R Z6831 u88 88),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1996 7),Z3579,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨(R u1 Z814 1),Z7009,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2242,Z3861,(R Z5741 u124 124)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7398 u80 80),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2623,(R (R Z4668 u112 112) u124 124),Z6010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6742,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1831,Z3321,(R Z5310 u124 124)⟩,⟨⟨(R Z461 u12 12),(R Z6868 u119 119),(R Z461 u12 12),(R Z461 u12 12)⟩,Z2055,Z3663,(R (R Z5549 u93 93) u124 124)⟩,⟨⟨Z882,Z7099,Z882,Z882⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z4082,(R Z5786 u124 124)⟩,⟨⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z7490 u88 88),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,(R u20 Z2670 20),(R Z4942 u90 90),(R Z6126 u88 88)⟩⟩,⟨⟨⟨Z269,Z6774,Z269,Z269⟩,Z1909,Z3386,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z6894,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,(R u121 Z2121 121),Z3733,(R (R Z5665 u100 100) u112 112)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7180,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u127 (R u111 Z2444 111) 127),(R (R Z4415 u93 93) u124 124),(R Z5826 u124 124)⟩,⟨⟨(R u65 Z1692 65),Z7548,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z5010 u124 124),(R Z6358 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1758,Z7623,Z1758,Z1758⟩,(R u57 Z2941 57),(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u71 Z326 71),(R Z6807 u88 88),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1963,Z3527,(R (R (R Z5447 u91 91) u100 100) u112 112)⟩,⟨⟨Z696,Z6946,Z696,Z696⟩,Z2189,Z3820,(R (R Z5703 u100 100) u124 124)⟩,⟨⟨(R Z1074 u93 93),(R Z7299 u80 80),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R (R Z2581 u54 54) u58 58),(R Z4624 u112 112),(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1819,Z7810,Z1819,Z1819⟩,(R u57 Z3022 57),(R Z5278 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z6835 u88 88),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z2016 71),Z3594,(R (R Z5491 u91 91) u112 112)⟩,⟨⟨(R u65 Z845 65),Z7029,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2247,Z3866,Z5755⟩,⟨⟨(R u7 Z1139 7),(R Z7415 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2635,(R Z4704 u124 124),Z6030⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6747 u119 119),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1835,Z3328,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨⟨(R u76 Z477 76),Z6876,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z2078 u100 100) u112 112),Z3677,(R (R Z5567 u93 93) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7106 u119 119),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u111 Z2332 111),(R Z4115 u124 124),(R Z5798 u112 112)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7499,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u20 Z2676 20),(R (R Z4954 u91 91) u100 100),Z6162⟩⟩,⟨⟨⟨Z288,(R Z6785 u80 80),Z288,Z288⟩,Z1922,Z3413,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z599,Z6899,Z599,Z599⟩,Z2136,Z3741,(R (R Z5670 u100 100) u124 124)⟩,⟨⟨(R u20 Z973 20),(R Z7197 u80 80),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u64 Z2474 64),(R (R Z4488 u100 100) u112 112),(R Z5838 u112 112)⟩,⟨⟨(R u65 Z1700 65),(R Z7567 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2744 u54 54) u61 61),Z5017,Z6394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6442,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1712,(R Z7582 u88 88),Z1712,Z1712⟩,Z2837,(R Z5034 u124 124)⟩,⟨⟨Z294,(R Z6791 u80 80),Z294,Z294⟩,Z1937,Z3427,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6919,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,Z2166,Z3776,(R (R Z5680 u100 100) u112 112)⟩,⟨⟨(R u20 Z982 20),Z7223,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u57 Z2518 57),(R Z4526 u112 112),(R Z5844 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6646,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1763,(R Z7708 u88 88),Z1763,Z1763⟩,(R u121 Z2951 121),(R Z5216 u91 91)⟩,⟨⟨(R u7 Z339 7),Z6814,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1975 u118 118),Z3564,(R (R Z5466 u91 91) u112 112)⟩,⟨⟨(R u7 Z707 7),Z6964,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2210 u47 47),Z3833,(R Z5723 u124 124)⟩,⟨⟨Z1088,Z7337,Z1088,Z1088⟩,Z2590,(R Z4654 u112 112),(R Z5970 u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6731,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1824,Z7828,Z1824,Z1824⟩,(R u126 Z3205 126),(R Z5293 u112 112)⟩,⟨⟨(R u65 Z424 65),Z6859,(R u65 Z424 65),(R u65 Z424 65)⟩,Z2041,Z3644,(R (R Z5506 u91 91) u124 124)⟩,⟨⟨(R u65 Z854 65),Z7061,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2256,Z3935,(R Z5769 u112 112)⟩,⟨⟨(R u20 Z1195 20),(R (R Z7437 u80 80) u88 88),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R (R Z2661 u119 119) u123 123),(R Z4724 u124 124),Z6050⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6757,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1842,Z3372,(R (R Z5357 u90 90) u100 100)⟩,⟨⟨(R Z514 u12 12),Z6885,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u57 Z2089 57),Z3708,(R (R Z5579 u93 93) u124 124)⟩,⟨⟨(R u20 Z919 20),Z7147,(R u20 Z919 20),(R u20 Z919 20)⟩,(R u126 Z2384 126),(R (R Z4288 u90 90) u112 112),(R Z5812 u124 124)⟩,⟨⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z7515 u88 88),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2683,(R (R Z4964 u91 91) u124 124),(R Z6234 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6514 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1726,Z7607,Z1726,Z1726⟩,Z2884,(R Z5039 u112 112)⟩,⟨⟨Z298,(R Z6795 u88 88),Z298,Z298⟩,(R (R Z1950 u46 46) u54 54),Z3456,(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z653,Z6928,Z653,Z653⟩,Z2177,Z3783,(R (R Z5689 u100 100) u112 112)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7266,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u121 Z2542 121),(R Z4562 u112 112),(R (R Z5850 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1773,(R Z7719 u88 88),Z1773,Z1773⟩,(R u121 Z2962 121),(R Z5248 u100 100)⟩,⟨⟨(R u7 Z344 7),Z6821,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1987 7),Z3570,(R Z5475 u91 91)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6976,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u111 Z2226 111),Z3854,(R Z5734 u112 112)⟩,⟨⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z7377,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R Z2608 u118 118),(R Z4664 u112 112),Z5998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6737 u88 88),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1828,(R u64 (R u62 Z3278 62) 64),(R Z5301 u124 124)⟩,⟨⟨Z436,Z6864,Z436,Z436⟩,Z2048,Z3653,(R (R Z5540 u93 93) u124 124)⟩,⟨⟨(R u20 Z875 20),(R Z7074 u80 80),(R u20 Z875 20),(R u20 Z875 20)⟩,Z2295,Z3963,(R Z5777 u124 124)⟩,⟨⟨(R u57 Z1242 57),(R Z7470 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2666,(R Z4930 u112 112),Z6094⟩⟩,⟨⟨⟨Z247,(R Z6764 u80 80),Z247,Z247⟩,Z1894,Z3382,(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z6889,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,(R u121 Z2115 121),Z3715,(R (R Z5656 u100 100) u112 112)⟩,⟨⟨Z930,Z7163,Z930,Z930⟩,(R Z2396 u112 112),(R (R Z4364 u91 91) u124 124),(R Z5819 u112 112)⟩,⟨⟨(R u1 Z1666 1),Z7539,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2693,(R Z4996 u100 100),(R Z6318 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1755,Z7614,Z1755,Z1755⟩,(R (R (R (R Z2928 u88 88) u118 118) u119 119) u128 128),(R Z5052 u124 124)⟩,⟨⟨(R u71 Z318 71),Z6804,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1955,Z3472,(R (R Z5443 u91 91) u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6938 u80 80),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2186,Z3803,(R Z5695 u100 100)⟩,⟨⟨Z1056,(R Z7293 u80 80),Z1056,Z1056⟩,(R u121 Z2550 121),(R Z4594 u112 112),(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1813 u100 100),Z7801,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5266 u124 124)⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z6832 u88 88),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u71 Z2007 71),Z3589,(R (R Z5488 u91 91) u112 112)⟩,⟨⟨(R u1 Z823 1),Z7011,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2243,Z3862,(R Z5745 u124 124)⟩,⟨⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z7400 u80 80) u88 88),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2629,(R Z4687 u124 124),Z6014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6743,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1832,Z3324,(R (R (R Z5320 u90 90) u91 91) u112 112)⟩,⟨⟨(R Z462 u12 12),Z6869,(R Z462 u12 12),(R Z462 u12 12)⟩,Z2059,Z3670,(R (R Z5557 u93 93) u124 124)⟩,⟨⟨Z897,Z7100,Z897,Z897⟩,(R (R Z2320 u46 46) u61 61),(R Z4094 u112 112),(R Z5794 u124 124)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7494,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u20 Z2673 20),(R (R Z4945 u90 90) u112 112),Z6138⟩⟩,⟨⟨⟨Z270,(R Z6779 u80 80),Z270,Z270⟩,Z1919,Z3388,(R (R Z5383 u90 90) u112 112)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z6895,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,(R u121 Z2123 121),Z3735,(R Z5666 u100 100)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z7181,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R Z4416 u93 93) u124 124),(R Z5830 u124 124)⟩,⟨⟨(R u65 Z1694 65),Z7557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),Z5012,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6622,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1759 u100 100),Z7628,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2945 57),(R Z5205 u90 90)⟩,⟨⟨(R u71 Z329 71),Z6810,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1965,Z3531,(R (R (R Z5452 u91 91) u100 100) u124 124)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6953,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2193,Z3823,(R (R Z5705 u100 100) u124 124)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),(R Z7300 u80 80),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,(R (R Z2582 u54 54) u58 58),(R Z4643 u124 124),Z5954⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1820,Z7813,Z1820,Z1820⟩,(R u57 Z3032 57),(R Z5283 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z6837 u88 88),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u111 (R u71 Z2018 71) 111),Z3595,(R (R (R Z5492 u91 91) u112 112) u124 124)⟩,⟨⟨(R u65 Z847 65),Z7054,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2248,Z3868,Z5758⟩,⟨⟨(R u7 Z1141 7),(R Z7416 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2637,(R Z4715 u124 124),Z6034⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6748,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1836,Z3337,(R (R Z5352 u90 90) u100 100)⟩,⟨⟨(R u76 Z479 76),(R Z6877 u119 119),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z2081 u100 100) u112 112),Z3689,(R (R Z5568 u93 93) u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z7120 u88 88),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u111 Z2336 111),(R Z4116 u124 124),(R Z5799 u112 112)⟩,⟨⟨Z1355,(R Z7501 u88 88),Z1355,Z1355⟩,(R u20 Z2679 20),(R Z4955 u91 91),Z6178⟩⟩,⟨⟨⟨Z289,(R Z6786 u80 80),Z289,Z289⟩,Z1923,Z3415,(R (R Z5397 u90 90) u112 112)⟩,⟨⟨Z609,(R Z6900 u119 119),Z609,Z609⟩,(R (R Z2157 u46 46) u58 58),Z3756,(R (R Z5673 u100 100) u112 112)⟩,⟨⟨(R u20 Z974 20),Z7210,(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2476 u46 46) u47 47),(R (R Z4506 u100 100) u124 124),(R Z5839 u112 112)⟩,⟨⟨(R u65 Z1701 65),Z7570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z5019 u124 124),(R Z6406 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6478,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1714,(R Z7584 u88 88),Z1714,Z1714⟩,(R Z2849 u63 63),(R Z5036 u112 112)⟩,⟨⟨Z295,(R (R Z6792 u80 80) u119 119),Z295,Z295⟩,(R (R Z1945 u46 46) u54 54),Z3428,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨(R Z650 u93 93),Z6920,(R Z650 u93 93),(R Z650 u93 93)⟩,Z2167,Z3778,(R (R Z5685 u100 100) u124 124)⟩,⟨⟨(R u20 Z983 20),(R Z7240 u88 88),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 Z2535 121),(R Z4528 u112 112),(R (R Z5845 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1764 u100 100),(R Z7713 u88 88),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2952 121),(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R u7 Z340 7),Z6816,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1976 u118 118),Z3566,(R Z5468 u91 91)⟩,⟨⟨(R u7 Z710 7),Z6965,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u111 Z2216 111),Z3835,(R Z5730 u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7346 u88 88),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2596,(R Z4660 u112 112),Z5974⟩⟩,⟨⟨⟨Z88,Z6732,Z88,Z88⟩,⟨Z1825,Z7835,Z1825,Z1825⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z5294 u112 112)⟩,⟨⟨(R u65 Z427 65),Z6861,(R u65 Z427 65),(R u65 Z427 65)⟩,Z2042,Z3645,(R (R Z5522 u93 93) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z7068 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2259,Z3943,(R Z5770 u112 112)⟩,⟨⟨(R Z1206 u32 32),(R (R Z7442 u80 80) u88 88),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R Z2663 u123 123),(R Z4921 u90 90),(R Z6058 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6758,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1871,Z3373,(R (R Z5358 u90 90) u100 100)⟩,⟨⟨(R Z515 u12 12),(R Z6886 u80 80),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u57 Z2095 57),Z3710,(R (R Z5582 u93 93) u124 124)⟩,⟨⟨(R u20 Z922 20),Z7153,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u126 Z2391 126),(R (R Z4307 u90 90) u124 124),(R Z5814 u124 124)⟩,⟨⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7516 u88 88),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u20 Z2684 20),(R (R Z4977 u93 93) u124 124),(R Z6294 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6518 u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1729,Z7608,Z1729,Z1729⟩,Z2888,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u7 Z306 7),Z6799,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1951,Z3469,(R (R Z5420 u91 91) u93 93)⟩,⟨⟨Z654,(R Z6932 u80 80),Z654,Z654⟩,Z2180,Z3784,(R (R Z5690 u100 100) u112 112)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z7267,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R u121 Z2544 121),(R Z4582 u124 124),Z5854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6714,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1787,(R Z7728 u88 88),Z1787,Z1787⟩,(R u121 Z2963 121),(R (R Z5251 u100 100) u112 112)⟩,⟨⟨(R u71 Z361 71),Z6822,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1990 7),Z3572,(R (R Z5479 u91 91) u124 124)⟩,⟨⟨(R Z780 u12 12),(R Z6984 u88 88),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u111 Z2233 111),Z3858,(R Z5735 u112 112)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z7383,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R Z2611 u118 118),(R (R Z4666 u112 112) u124 124),Z6002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6740,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1829,Z3317,(R Z5305 u124 124)⟩,⟨⟨Z440,Z6865,Z440,Z440⟩,Z2052,Z3658,(R (R Z5544 u93 93) u112 112)⟩,⟨⟨(R u20 Z877 20),(R Z7075 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z3967 u124 124),(R Z5781 u124 124)⟩,⟨⟨(R u57 Z1244 57),(R Z7481 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2668,Z4931,Z6114⟩⟩,⟨⟨⟨Z267,Z6772,Z267,Z267⟩,Z1900,Z3384,(R Z5373 u90 90)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z6890 u88 88),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,(R u121 Z2117 121),Z3719,(R (R Z5661 u100 100) u124 124)⟩,⟨⟨Z932,Z7165,Z932,Z932⟩,(R u127 (R u111 Z2439 111) 127),(R (R Z4396 u93 93) u112 112),(R Z5820 u112 112)⟩,⟨⟨(R u1 Z1672 1),Z7542,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2714 u84 84) u124 124),(R (R Z5000 u100 100) u124 124),(R Z6342 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1756,Z7616,Z1756,Z1756⟩,(R u57 Z2939 57),(R Z5054 u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z6805 u119 119),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1957,Z3509,(R (R Z5444 u91 91) u100 100)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6939 u80 80),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2187,Z3805,(R (R Z5696 u100 100) u124 124)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z7294 u80 80),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u121 Z2551 121),(R Z4614 u124 124),(R Z5864 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6720 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1814 u100 100),Z7803,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3020 57),(R Z5270 u112 112)⟩,⟨⟨Z387,(R Z6833 u88 88),Z387,Z387⟩,(R u71 Z2010 71),Z3591,(R (R Z5489 u91 91) u112 112)⟩,⟨⟨(R u65 Z840 65),Z7012,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2244,Z3863,(R Z5750 u124 124)⟩,⟨⟨(R u7 Z1132 7),(R Z7406 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2632,(R Z4688 u124 124),Z6022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6744,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1833,Z3326,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨(R u76 Z467 76),Z6870,(R u76 Z467 76),(R u76 Z467 76)⟩,Z2072,Z3672,(R (R Z5564 u93 93) u124 124)⟩,⟨⟨Z909,Z7102,Z909,Z909⟩,(R u111 Z2323 111),Z4098,(R Z5796 u112 112)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7495,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2674,(R Z4946 u90 90),Z6142⟩⟩,⟨⟨⟨Z285,(R Z6780 u80 80),Z285,Z285⟩,Z1920,Z3390,(R (R Z5388 u90 90) u124 124)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6896,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,(R u121 Z2125 121),Z3737,(R Z5668 u100 100)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z7183,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,Z2472,(R Z4469 u100 100),(R Z5833 u124 124)⟩,⟨⟨(R u65 Z1695 65),Z7559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,(R Z5014 u112 112),Z6382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6626 u119 119),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1760 u100 100),Z7669,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2946 57),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z6811,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,Z1968,Z3534,(R (R Z5457 u91 91) u112 112)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6954,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2198,Z3824,(R Z5710 u112 112)⟩,⟨⟨Z1076,(R Z7303 u80 80),Z1076,Z1076⟩,(R (R Z2585 u54 54) u58 58),(R Z4644 u124 124),Z5958⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6726,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1821,(R Z7814 u119 119),Z1821,Z1821⟩,(R u57 Z3033 57),(R Z5285 u112 112)⟩,⟨⟨(R u65 Z418 65),Z6856,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u111 (R u71 Z2021 71) 111),Z3596,(R (R Z5497 u91 91) u124 124)⟩,⟨⟨(R u65 Z849 65),Z7055,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2250,Z3875,(R Z5759 u124 124)⟩,⟨⟨(R u7 Z1148 7),(R Z7418 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2642,(R Z4716 u124 124),Z6038⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6749 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1837,Z3339,(R (R Z5353 u90 90) u100 100)⟩,⟨⟨(R u76 Z481 76),Z6879,(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z2082 u100 100) u112 112),Z3691,(R (R Z5569 u93 93) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7121 u88 88),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2346 u125 125),(R Z4227 u112 112),(R (R Z5800 u112 112) u124 124)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z7506,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2680,(R Z4956 u91 91),Z6202⟩⟩,⟨⟨⟨Z290,(R Z6787 u80 80),Z290,Z290⟩,Z1924,Z3422,(R (R Z5398 u90 90) u112 112)⟩,⟨⟨Z620,Z6909,Z620,Z620⟩,(R (R Z2159 u46 46) u58 58),Z3762,(R Z5675 u100 100)⟩,⟨⟨(R u20 Z976 20),Z7219,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2507,(R (R Z4508 u100 100) u124 124),(R Z5840 u112 112)⟩,⟨⟨(R u65 Z1703 65),Z7574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z5022 u112 112),Z6418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17745 ok17745)
