import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906486276390940) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 864776898818342940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 6272640657369000624136) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507192090831) (lf 882806687403638840) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 109960357789828) (lf 900825487919087680) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 7084360466799689891884) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 7305604284502109274124) (lf 44535388921925) (lf 44535388921925)) (lf 925761)) (node (node (lf 1204243) (lf 13690830888) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1035927978309894198) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761431) (lf 738671708118220820) (lf 1761431) (lf 1761431)) (lf 3178801)) (node (node (lf 10537361549) (lf 117661166649416) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 9150639022727563657306) (lf 1532085) (lf 1532085)) (node (lf 57731273252903) (lf 108857020432416) (lf 57731273252903) (lf 57731273252903)) (lf 3228009))) (node (node (node (lf 1138823) (lf 131948911853575) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 94566456066088) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 6789194527430081380360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454063665) (lf 7453376426261984362564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 1080973871060746312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 963864886713696300) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7010501415318493364236) (lf 7449731147) (lf 7449731147)) (lf 3244301)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1116994970625966138) (lf 105015642841255) (lf 105015642841255)) (node (lf 136353804878024) (lf 6125057705276382412822) (lf 136353804878024) (lf 136353804878024)) (lf 3244351)) (node (node (lf 10625612834976808796176) (lf 126458065109076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96111964126363120197550110) (lf 1117024657439916144) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870067985174806694) (lf 7231916400593078714404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 981883684142137396) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259987013) (lf 882780299124572168) (lf 57729259987013) (lf 57729259987013)) (lf 1859795)) (node (node (lf 647215) (lf 1117019160754192486) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 9150485879449511854132) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 891789697402585100) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 12080627764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 9150639008433912496192) (lf 66524279136309) (lf 66524279136309)) (node (lf 119861130412190) (lf 1071939182069088278) (lf 119861130412190) (lf 119861130412190)) (lf 3244363)) (node (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 6789068426640514777096) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139051561) (lf 6789194543922755797030) (lf 57731139051561) (lf 57731139051561)) (lf 11543863340))) (node (node (node (lf 1105927) (lf 1053942377691824182) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 117656200593448) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979639883) (lf 7231790286609372577804) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975)) (node (node (lf 7600842271574581133446) (lf 109961632350236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 9150666023434607001652) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 7305604288900155785236) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 126456320278586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261812) (lf 1053952272424058952) (lf 136352328261812) (lf 136352328261812)) (node (lf 57731139264549) (lf 6789149501329412243482) (lf 57731139264549) (lf 57731139264549)) (lf 3490135)) (node (node (lf 1026919682631049378) (lf 774704906270769180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161600707) (lf 7305604282303086018568) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 8781559997477323096102) (lf 129207851638955) (lf 129207851638955)) (lf 15301959780)))) (node (node (node (node (lf 155659) (lf 94567328481320) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9150503880653881835548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411994831) (lf 891813888269008952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 106507) (lf 1026926277485690944) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8855256905078282829868) (lf 3154468903) (lf 3154468903)) (node (lf 1495237412451287052) (lf 747674506507845644) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3252619)) (node (node (lf 5570207763) (lf 15301640232) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930791) (lf 7379562422871689527354) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134471) (lf 792714905257377812) (lf 14430134471) (lf 14430134471)) (lf 3326257)) (node (node (lf 2214846491) (lf 128656283091016) (lf 2214846491) (lf 2214846491)) (node (lf 1581229) (lf 8855473108646722584676) (lf 1581229) (lf 1581229)) (node (lf 131407143526599) (lf 6494001601647080685604) (lf 131407143526599) (lf 131407143526599)) (lf 3539307))) (node (node (node (lf 1204363) (lf 8456044555) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 918833285130780712) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486189767) (lf 7010591485112017682440) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175186096) (lf 1071964470836527172) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552868493) (lf 1117004867103031372) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1026915281496997932) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 6789149493632830849036) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 10182981059645553156100) (lf 11543756844) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802505322663) (lf 8412616123096857378880) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 738672809240461334) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 1335331) (lf 14228111444) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 6051162634893771505672) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273498665) (lf 792723701350400036) (lf 57731273498665) (lf 57731273498665)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 1026926274868150312) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729259986953) (lf 891787499989942280) (lf 57729259986953) (lf 57729259986953)) (lf 2023543)) (node (node (lf 1302673) (lf 128652189614186) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 8412670159695316156468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 1071933684510949388) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 1116998269160849472) (lf 35737953542185) (lf 35737953542185)) (node (lf 7181492323) (lf 828746997589868570) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 1351717) (lf 16644030584) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 666607518621007880) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500509225) (lf 7231952430489609371686) (lf 66527500509225) (lf 66527500509225)) (lf 12214951990))) (node (node (node (lf 581639) (lf 918836587893719098) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1080989262411497512) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 666609717644263436) (lf 113813212455107) (lf 113813212455107)) (lf 2039929)) (node (node (lf 3288473613) (lf 125354795368476) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 747678904554356756) (lf 14295802005) (lf 14295802005)) (lf 3375401)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 954875279644983372) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134550210374361710628) (lf 828747000811290650) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490139)) (node (node (lf 1026919682631049348) (lf 810733703289798684) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 792708304429383688) (lf 1613893) (lf 1613893)) (node (lf 129207784521898) (lf 792726998274670634) (lf 129207784521898) (lf 129207784521898)) (lf 15704612970)))) (node (node (node (node (lf 548883) (lf 100064886702120) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 1080949680932519964) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 8781397851398063046664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080995317645164718) (lf 7305793463174249873470) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 1080969473014235200) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 13758972044) (lf 882782497342226444) (lf 13758972044) (lf 13758972044)) (lf 3178761)) (node (node (lf 12013707411) (lf 16643981352) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 864793391492759610) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 828743702276407316) (lf 16577650839) (lf 16577650839)) (lf 3473717)) (node (node (lf 4228112411) (lf 116561923440716) (lf 4228112411) (lf 4228112411)) (node (lf 1417373) (lf 9150666049822886068324) (lf 1417373) (lf 1417373)) (node (lf 135805726941351) (lf 747687705076613156) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 1597587) (lf 864785695783780396) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 98964502642728) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023109831) (lf 828737105206640648) (lf 127008023109831) (lf 127008023109831)) (lf 974899)) (node (node (lf 7527046280383705464964) (lf 1117012563684425818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 8412535051706494795828) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396576851988690042896) (lf 765688909446594572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293455)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 918839885556187200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 828744801788035094) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 3422871587) (lf 125358956118106) (lf 3422871587) (lf 3422871587)) (node (lf 864796144299327662) (lf 7305541231908302716936) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66527500755017) (lf 828752498369429540) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 98965375664180) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 1026930672914726952) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874249) (lf 5682263784414951669772) (lf 57729796874249) (lf 57729796874249)) (lf 8121147447)) (node (node (lf 1433739) (lf 131950724497520) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 963869284760207412) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 675621313334919188) (lf 14430134419) (lf 14430134419)) (lf 3490077)) (node (node (lf 963870386419851398) (lf 126456051843126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 8855464086054305038408) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789603) (lf 909811792090497050) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 55528894308389) (lf 900805692213231644) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 7453160220494521352200) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 828753597881057318) (lf 61030076604459) (lf 61030076604459)) (lf 12885426187))) (node (node (node (lf 1630343) (lf 1035930178205564986) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1117019159478976552) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206375243971) (lf 6272568601973985820684) (lf 129206375243971) (lf 129206375243971)) (lf 16712122552)) (node (node (lf 5435957257) (lf 136349911810076) (lf 5435957257) (lf 5435957257)) (node (lf 11363446580124630417428) (lf 9150449851752004452406) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 65426780905495) (lf 882786895388737556) (lf 65426780905495) (lf 65426780905495)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 125357211287616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550824107) (lf 1035944470984310868) (lf 12550824107) (lf 12550824107)) (node (lf 15369781444) (lf 891797395594592282) (lf 15369781444) (lf 15369781444)) (lf 3391845)) (node (node (lf 56628540203047) (lf 819740902544556060) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 6125057697579801018376) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 891806190077001770) (lf 62129856929839) (lf 62129856929839)) (lf 1032203)))) (node (node (node (node (lf 1138821) (lf 112159514787880) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 864785690750451752) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 7231889363602151653384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 891817186803892286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 105561572507659) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 864785694911365164) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 76972793528332) (lf 5436465227) (lf 5436465227)) (lf 3293449)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 954865384040333370) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711868617) (lf 81370840432660) (lf 16711868617) (lf 16711868617)) (lf 3359035)) (node (node (lf 1302683) (lf 136353133035596) (lf 1302683) (lf 1302683)) (node (lf 69823350956091) (lf 1117019159881777254) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846502) (lf 765702101975515172) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 872488965) (lf 872488965)) (node (lf 58826892337187) (lf 100064014286888) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486466157489772093574) (lf 855758701360300040) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1666396739890462770)) (node (node (lf 647185) (lf 125352782102539) (lf 647185) (lf 647185)) (node (lf 91882494649641645491159056) (lf 837768495193604148) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12396716465226405969936) (lf 7305739392490930634764) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3162391)) (node (node (lf 954862087049461892) (lf 126455917625396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794207) (lf 882787997316579350) (lf 1794207) (lf 1794207)) (lf 3293511)) (node (node (lf 12013838499) (lf 136354743648356) (lf 12013838499) (lf 12013838499)) (node (lf 860289795624386718) (lf 6051198663690790535176) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 62129454227529) (lf 891802891542118436) (lf 62129454227529) (lf 62129454227529)) (lf 10470121500))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 109959619084328) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 6272559594774731063308) (lf 13490495625) (lf 13490495625)) (lf 7986798647)) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 1026919679543509044) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 6493947549655459119124) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 50031738740763) (lf 109963645616186) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565532897460) (lf 8855473093253559795784) (lf 105565532897460) (lf 105565532897460)) (node (lf 15772442819) (lf 6789140494130157486106) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 6051225685288554807304) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 7305793449980110340134) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 14227767307))) (node (node (node (lf 79791760605864921497911300) (lf 102263037575179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686285) (lf 1117024657037197352) (lf 11879686285) (lf 11879686285)) (node (lf 8634004080183119200394) (lf 6272586616372495335436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1040497)) (node (node (lf 9731940489) (lf 12214255656) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 8043744286519220420662) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134471) (lf 6125057704176870785044) (lf 14430134471) (lf 14430134471)) (lf 3391789)) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1117009264277127252) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369535652) (lf 828753594659684384) (lf 15369535652) (lf 15369535652)) (lf 3539301)) (node (node (lf 88859811120685952352403462) (lf 837755301054070812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 7010501413119470108680) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324303) (lf 891809488611885104) (lf 69826438324303) (lf 69826438324303)) (lf 819740903416971292))))) (node (node (node (node (node (lf 155653) (lf 1035913685531148316) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8486403079600620503068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 6494001586253917896712) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507192090799) (lf 882806689014251576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 109960827576454) (lf 918839886428602432) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 3162371)) (node (node (lf 1543675923) (lf 14227767336) (lf 1543675923) (lf 1543675923)) (node (lf 12148056213) (lf 1053942376819408950) (lf 12148056213) (lf 12148056213)) (node (lf 16577650887) (lf 738671709728833556) (lf 16577650887) (lf 16577650887)) (lf 3211569)) (node (node (lf 10537312397) (lf 119860189937736) (lf 10537312397) (lf 10537312397)) (node (lf 1532077) (lf 9150666044325327929434) (lf 1532077) (lf 1532077)) (node (lf 61029808365639) (lf 108858631045152) (lf 61029808365639) (lf 61029808365639)) (lf 3309929))) (node (node (node (lf 1204359) (lf 131948911853579) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 819754091852234792) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 7010555456314998652936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974510) (lf 891820483728162884) (lf 1974510) (lf 1974510))) (node (node (lf 81000834017446539126980612) (lf 1117002668079775816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 7453223273088327909388) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 7527172407557188288576) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 6493992586751244533782) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 1297054836638056464) (lf 128657088397396) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 96114251527134608588390430) (lf 5460866824533992112136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 62129454243941) (lf 7305703376888051138596) (lf 62129454243941) (lf 62129454243941)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 1026919680415924276) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 102263037575208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 882780300735184904) (lf 40136939708425) (lf 40136939708425)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 126453166358630) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 900818889976905780) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151123) (lf 891789699013197836) (lf 5839151123) (lf 5839151123)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 102266795671606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 1053947874377547840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1859683) (lf 738675003700281370) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 12013887651) (lf 15704506474) (lf 12013887651) (lf 12013887651)) (node (lf 35737953509409) (lf 7010429355525432049672) (lf 35737953509409) (lf 35737953509409)) (node (lf 66528037642313) (lf 7305703377987562766374) (lf 66528037642313) (lf 66528037642313)) (lf 12080701492))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1117012562409111592) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781943)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1080962875072053300) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 7453178241490100633620) (lf 186922681532436) (lf 186922681532436)) (lf 3260711)) (node (node (lf 120407060603027) (lf 131953878499386) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 9150666034429723279432) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 7305658335394219212826) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 8412526031313100505116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 7453178234893030866952) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 91266445082662) (lf 130857656139978) (lf 130857656139978)) (lf 15436144742)))) (node (node (node (node (lf 286731) (lf 98965375057960) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 954848891365916700) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 7453232278088559411208) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317913796814) (lf 8781541992974418231352) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 221195) (lf 1035933476472012864) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 819749698637578284) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 765688905285763084) (lf 112713566560397) (lf 112713566560397)) (lf 3318163)) (node (node (lf 1812127763) (lf 15435874344) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 7527136375461634375738) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 7231952420594004721684) (lf 118211661586583) (lf 118211661586583)) (lf 3375413)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (node (lf 1581213) (lf 9150621013826612281444) (lf 1581213) (lf 1581213)) (node (lf 131407143526567) (lf 6789149506826970382372) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1335435) (lf 9329164328) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 963869282075574312) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 7231952413996934955016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974448) (lf 8781560015069509140550) (lf 1974448) (lf 1974448))) (node (node (lf 112711552966797) (lf 1035944471856726100) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 9150666019036560490540) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695943) (lf 6789167508031340363788) (lf 1695943) (lf 1695943)) (lf 3211535)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 8486403099391829803072) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569931) (lf 6789149499130388987926) (lf 14698569931) (lf 14698569931)) (lf 3195205)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 6272523563778688778248) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642343) (lf 7010591500505180471332) (lf 66528037642343) (lf 66528037642343)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1035933474257109032) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874309) (lf 8781541966586139164680) (lf 57729796874309) (lf 57729796874309)) (lf 8523817079)) (node (node (lf 1433745) (lf 1117024657037197323) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880016) (lf 9150539922645040398388) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 5682272796012252938260) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023605) (lf 8486466154184659615816) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504023779) (lf 855768595756744730) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 55528894275619) (lf 774704900767809564) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953526449) (lf 6124994647185017716744) (lf 12953526449) (lf 12953526449)) (node (lf 108807456308923179341512744) (lf 7305739406784581795878) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 12483354682))) (node (node (node (lf 1122439) (lf 963872584167505978) (lf 1122439) (lf 1122439)) (node (lf 11879686315) (lf 1117018059967332392) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 8781316788803793485836) (lf 120410416455883) (lf 120410416455883)) (lf 8121032761)) (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 837769594705231926) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 765693303332274196) (lf 117112082825364) (lf 117112082825364)) (lf 3522857)) (node (node (lf 6862900449933387776138) (lf 116561118134336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 1080976069211586636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 7305793443383040573466) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 891787497707929608) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 792726999885283370) (lf 1957999) (lf 1957999)) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 102263909990440) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 1116978477951549468) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 6494019600652427411464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1076488969238724782) (lf 882809985938522174) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269899) (lf 1116998269764829248) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 112713499443340) (lf 891789696731185164) (lf 112713499443340) (lf 112713499443340)) (lf 3211529)) (node (node (lf 14161191059) (lf 1032232) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 900822188511789114) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761493) (lf 891794095449096212) (lf 1761493) (lf 1761493)) (lf 3506485)) (node (node (lf 4228112407) (lf 117661435084876) (lf 4228112407) (lf 4228112407)) (node (lf 864793395117523100) (lf 1080989263351119972) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 131407143297191) (lf 6494019616045590200356) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 1597603) (lf 1026915282369413164) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 837769590141796392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7896134315035445444742) (lf 7231979435594699227144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 811091)) (node (node (lf 7527046286980976582794) (lf 1035953267949748324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 819754096684089396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901283135817486237712) (lf 7010555458514021908492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 810733704834072708) (lf 116560312827956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 8855392024062220468288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 7305766419586253045782) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 6644097059) (lf 131956025983066) (lf 6644097059) (lf 6644097059)) (node (lf 864796144299327646) (lf 630578721601978376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500754985) (lf 855774096133701668) (lf 66527500754985) (lf 66527500754985)) (lf 136348770959367))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1035937872303685672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512069) (lf 666609712812425228) (lf 13490512069) (lf 13490512069)) (lf 8523800679)) (node (node (lf 1695883) (lf 136348502573176) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 9150566944242804670516) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 6051225691885624573972) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 7896026205551422750854) (lf 136351656640566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 9150611991234194735176) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772475619) (lf 84667764310042) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 55528894341157) (lf 1026906483658653724) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 675614716265152520) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 8781478932684030279718) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 13422878792))) (node (node (node (lf 1122313) (lf 1053944576715079738) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 126452293746728) (lf 11611234445) (lf 11611234445)) (node (lf 129207314784459) (lf 6789077436038792790028) (lf 129207314784459) (lf 129207314784459)) (lf 8523735103)) (node (node (lf 3288604689) (lf 10470015004) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 864791192469504054) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1540295949585891398) (lf 891794094777696276) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3260715)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (node (lf 12550758555) (lf 1053958869493825620) (lf 12550758555) (lf 12550758555)) (node (lf 15369781412) (lf 84669375315994) (lf 15369781412) (lf 15369781412)) (lf 3424613)) (node (node (lf 88858040197222780681601030) (lf 7084387479601361141788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 6272631650169745866760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574823) (lf 891806191687614506) (lf 69826572574823) (lf 69826572574823)) (lf 1138814)))) (node (node (node (node (lf 1204357) (lf 116557561364520) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 900814488306286632) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167501956) (lf 7305676339897124077576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584210993) (lf 8781541996272953114686) (lf 7584210993) (lf 7584210993))) (node (node (lf 42333143932933) (lf 105562445430848) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 900814491930394668) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 6125057699778824273932) (lf 5436465223) (lf 5436465223)) (lf 3326217)) (node (node (lf 12013756563) (lf 109962706092076) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 1071938082557460500) (lf 1745097) (lf 1745097)) (lf 3391803)) (node (node (lf 12819095703) (lf 13691240524) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 9150666053121420951658) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071983720075411622) (lf 765702103586127908) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539315))) (node (node (node (lf 1409359877) (lf 819754097288069172) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 864793387331960872) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 855758702970912776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651)) (node (node (lf 253963) (lf 125353654730852) (lf 253963) (lf 253963)) (node (lf 132503030849709) (lf 8412580087702768582708) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 828739304229896204) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 7822230220957683957892) (lf 128654940913716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 981890280339488832) (lf 1515577) (lf 1515577)) (node (lf 1761487) (lf 891795194960723990) (lf 1761487) (lf 1761487)) (lf 3342663)) (node (node (lf 15235063971) (lf 15301853284) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 6124985639985762959368) (lf 1581121) (lf 1581121)) (node (lf 62129454227497) (lf 891802893152731172) (lf 62129454227497) (lf 62129454227497)) (lf 1105960))) (node (node (node (lf 13221666949) (lf 1026920779659116598) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 112158642372648) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514207752328) (lf 6493920523659648335884) (lf 110514207752328) (lf 110514207752328)) (lf 16712130791)) (node (node (lf 1433759) (lf 100066027552796) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 9150620987438333214772) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 6789095454835348815892) (lf 46734814781461) (lf 46734814781461)) (lf 3326241)) (node (node (lf 85231410240267290920763402) (lf 116560715481146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120780468) (lf 9150620998433449492552) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15772442787) (lf 7305649328194964455450) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 125905692565637) (lf 6715389547731715719196) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 6125012661583527231496) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 7453376409769309945894) (lf 131407411962059) (lf 131407411962059)) (lf 14228217940))) (node (node (node (lf 9740205152083120300038) (lf 102263910547514) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611185293) (lf 131949851967528) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478226456714) (lf 6789095450437302304780) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1040449)) (node (node (lf 11879456909) (lf 12482723880) (lf 11879456909) (lf 11879456909)) (node (lf 12148170917) (lf 8486466144289054965814) (lf 12148170917) (lf 12148170917)) (node (lf 14430134423) (lf 6493992585651732906004) (lf 14430134423) (lf 14430134423)) (lf 3440941)) (node (node (lf 18143888187405) (lf 12885934144) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8412697199984778100822) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 91264834125856) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 100617059360931) (lf 8486367050803601473564) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907840311491) (lf 7231862342004387381256) (lf 125907840311491) (lf 125907840311491)) (node (lf 110620845065368920025317422) (lf 1071953475720249392) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 864776899690758172))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 6789149491433807593480) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058063) (lf 7453376419664914595896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 109960827576452) (lf 963875882433953856) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 810742499382820908) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 693631313797922828) (lf 42336231399437) (lf 42336231399437)) (lf 3187075)) (node (node (lf 1812111379) (lf 14362001448) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 1080963974583681078) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430036119) (lf 6789149498030877360148) (lf 14430036119) (lf 14430036119)) (lf 3244337)) (node (node (lf 86321998758028) (lf 125357748158536) (lf 86321998758028) (lf 86321998758028)) (node (lf 1532061) (lf 1080983765792981082) (lf 1532061) (lf 1532061)) (node (lf 61029808136231) (lf 6979977248) (lf 61029808136231) (lf 61029808136231)) (lf 3359083))) (node (node (node (lf 1335431) (lf 136347495235595) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 864790088797028392) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768226848774) (lf 7305703361494888349704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175186096) (lf 891820485338775620) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017453136398098442) (lf 1026932874555457612) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8855464070661142249516) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 738667311682322444) (lf 13893198023) (lf 13893198023)) (lf 3293453)) (node (node (lf 10182836931262867980292) (lf 131952938975276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (node (lf 190221619183690) (lf 6789140491931134230550) (lf 190221619183690) (lf 190221619183690)) (lf 3309887)) (node (node (lf 1297071879269629968) (lf 131955623329876) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 96114251522628260181950494) (lf 5682227753418909384712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66527500755045) (lf 7453277329477995986980) (lf 66527500755045) (lf 66527500755045)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1035926879670681652) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 900825483422728232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874311) (lf 7453376393276635529224) (lf 57729796874311) (lf 57729796874311)) (lf 1728691)) (node (node (lf 1187979) (lf 1117021358502264843) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 9150503893848021368884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 909804097522712588) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 105565330604086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023607) (lf 9150666030031676768320) (lf 66524816023607) (lf 66524816023607)) (node (lf 6913040483) (lf 747682203089240090) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 15235113123) (lf 136355548954736) (lf 15235113123) (lf 15235113123)) (node (lf 12953575609) (lf 7305577260705321746440) (lf 12953575609) (lf 12953575609)) (node (lf 66528037642281) (lf 792724800862027814) (lf 66528037642281) (lf 66528037642281)) (lf 12080734260))) (node (node (node (lf 188423) (lf 864793392365174842) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 119855223881768) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 7453151215494289850380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577650871)) (node (node (lf 1140957193) (lf 117658213859356) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1116991672091082804) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 693635711844433940) (lf 14295916741) (lf 14295916741)) (lf 3309863)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 1080973870188331080) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 7305676349792728727578) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391835)) (node (node (lf 1026919682161262724) (lf 8486313007608072929308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161633475) (lf 693629114774667272) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 7010555475006696325162) (lf 130857656139946) (lf 130857656139946)) (lf 15435874315)))) (node (node (node (node (lf 548875) (lf 100064618266664) (lf 548875) (lf 548875)) (node (lf 31338833174565) (lf 8043744272225569259548) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 747672310303211528) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080995317913796782) (lf 909828286778523704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 352267) (lf 1035933476740448320) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 7084387488397454164012) (lf 7449468971) (lf 7449468971)) (node (lf 13758972100) (lf 828739301008474124) (lf 13758972100) (lf 13758972100)) (lf 3350935)) (node (node (lf 10134659219) (lf 15704342568) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 8486367067296275890234) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 7305739396888977145876) (lf 16577650887) (lf 16577650887)) (lf 3391797)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (node (lf 1482925) (lf 1035953267077333092) (lf 1482925) (lf 1482925)) (node (lf 127008828350631) (lf 7010510435711887654948) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 1597579) (lf 819749699509993516) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 1035926877187244072) (lf 57728186064937) (lf 57728186064937)) (node (lf 127007486173379) (lf 7305739390291907379208) (lf 127007486173379) (lf 127007486173379)) (node (lf 974947) (lf 108858631127110) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1117009263874179083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1080958477025542188) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714439) (lf 7010528436916257636364) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 9150485886046581620800) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569883) (lf 7305658333195195957270) (lf 14698569883) (lf 14698569883)) (lf 3227973)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309471) (lf 6493884492663606050824) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454243913) (lf 7305739405685070168100) (lf 62129454243913) (lf 62129454243913)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1116998268757737512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 74773770665992) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495)) (node (node (lf 1695889) (lf 1117024658312331376) (lf 1695889) (lf 1695889)) (node (lf 1080969475564863632) (lf 954862085505450036) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698602707) (lf 6051207677487115059220) (lf 14698602707) (lf 14698602707)) (lf 3440925)) (node (node (lf 819742003734659206) (lf 119858981978166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279119913) (lf 981894678385999944) (lf 66524279119913) (lf 66524279119913)) (node (lf 15772459235) (lf 882790193923620890) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 29140078370853) (lf 810733698323644444) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272048) (lf 7010438362724686807048) (lf 106115624272048) (lf 106115624272048)) (node (lf 108807751488355205487591464) (lf 7453313359374526644262) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 12483387450))) (node (node (node (lf 1237127) (lf 981886982677020730) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 125352782102568) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509478091) (lf 5682272791614206427148) (lf 129206509478091) (lf 129206509478091)) (lf 1693419988264484920)) (node (node (lf 2214731785) (lf 128653330300956) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869924) (lf 7379562420672666271798) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 828743699054985236) (lf 1761367) (lf 1761367)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 117660629778496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325099) (lf 8043744303011894837332) (lf 12819325099) (lf 12819325099)) (node (lf 1603338648727093284) (lf 7453376403172240179226) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3514795)) (node (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 74772159660040) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929895) (lf 828755796904312874) (lf 62129856929895) (lf 62129856929895)) (lf 16644137080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 810742494416699432) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 6789167505832317108232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974385) (lf 882809987549134910) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 13758922892) (lf 909804095509102604) (lf 13758922892) (lf 13758922892)) (lf 3227913)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 9150503897146556252218) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761481) (lf 891794097059708948) (lf 1761481) (lf 1761481)) (lf 3522869)) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 7010528450110397169700) (lf 135805189808295) (lf 135805189808295)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 1035922481624170540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347826477860678565896) (lf 1026920777309929512) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 7305766411889671651336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811059)) (node (node (lf 7527046286980775231620) (lf 1117018059967332363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494582086001678942224) (lf 8855274923874838855732) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226540220432) (lf 792710507210866700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3195157)) (node (node (lf 954848892909928580) (lf 117659824472116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 9150539929242110165056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794263) (lf 855766399552307222) (lf 1794263) (lf 1794263)) (lf 3227975)) (node (node (lf 11208532131) (lf 14630764634) (lf 11208532131) (lf 11208532131)) (node (lf 864796144299262110) (lf 5682263782215928414216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273269289) (lf 8781505953182282924068) (lf 57731273269289) (lf 57731273269289)) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 864791193073483830) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1080973869248479272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 6051198665889813790732) (lf 110514274869385) (lf 110514274869385)) (lf 8523800663)) (node (node (lf 1302663) (lf 136348771008632) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 981883683269722164) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 6125012668180596998164) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 1269787) (lf 12214845494) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 1026930674659786824) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 6125057707475405668378) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 125905692565667) (lf 1116978477548240924) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 675614717875765256) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 7305766428382346068006) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 13422911560))) (node (node (node (lf 9740061023700435124228) (lf 1116994970222805003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686309) (lf 1080992560946429992) (lf 11879686309) (lf 11879686309)) (node (lf 129207314768067) (lf 6051225687487578062860) (lf 129207314768067) (lf 129207314768067)) (lf 1720444884563640382)) (node (node (lf 5436088337) (lf 11543085096) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112755220) (lf 900819989488533558) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1540295949585891350) (lf 909808493555613716) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3309867)) (node (node (lf 18143888236565) (lf 128655746220096) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 9150666041026793046100) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909249589412) (lf 828752495148040224) (lf 125909249589412) (lf 125909249589412)) (lf 3457381)) (node (node (lf 88859811084653856798556166) (lf 8855274910680699322396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856897071) (lf 828759095439196208) (lf 62129856897071) (lf 62129856897071)) (lf 85771235426332)))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 954857684640038952) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 104460584615998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217805837) (lf 918844284475113544) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 8412670155297269645356) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 6493992581253686394892) (lf 7449747535) (lf 7449747535)) (lf 3178765)) (node (node (lf 14161240211) (lf 116559775957036) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1026922978078392378) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040021) (lf 693636808134836246) (lf 2040021) (lf 2040021)) (lf 3473723)) (node (node (lf 1302679) (lf 119860995244116) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 1080992561886003306) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108012517094375590) (lf 6789194542823244169252) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 864790093830291508) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 954865381221548072) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 8781505937789120135176) (lf 1646665) (lf 1646665)) (lf 2023635)) (node (node (lf 385055) (lf 1053968765970890854) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 9150449850652492824628) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 7231979437793722482700) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 954862087519248516) (lf 131953475846196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 1026926276613275712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761439) (lf 891795196571336726) (lf 1761439) (lf 1761439)) (lf 3162443)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228145) (lf 6272559592575707807752) (lf 35738356228145) (lf 35738356228145)) (node (lf 66527500738633) (lf 90166933454884) (lf 66527500738633) (lf 66527500738633)) (lf 327691))) (node (node (node (lf 13221798021) (lf 1026920779927552054) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1026937269984591912) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 6789068428839538032652) (lf 1663051) (lf 1663051)) (lf 16712130775)) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 1035926878798266420) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 7010456383720266088468) (lf 186922681647172) (lf 186922681647172)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 117660227125306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136351858475188) (lf 1035937873914544200) (lf 136351858475188) (lf 136351858475188)) (node (lf 8634112179769926238370) (lf 738675006653104154) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539285)) (node (node (lf 125906229436549) (lf 8412490002516081475612) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 7010456377123196321800) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 891803991053746214) (lf 131407411962027) (lf 131407411962027)) (lf 14362402902))) (node (node (node (lf 79174032212100) (lf 900825487650652224) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 136347898544168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 7010456379322219577356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 991345)) (node (node (lf 11879456905) (lf 12885426216) (lf 11879456905) (lf 11879456905)) (node (lf 12416622757) (lf 963870384271835190) (lf 12416622757) (lf 12416622757)) (node (lf 1761479) (lf 6789140490831622602772) (lf 1761479) (lf 1761479)) (lf 3457325)) (node (node (lf 1279038238836817932) (lf 112163608428616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 8855419057754612645974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029942616135) (lf 96764002959392) (lf 61029942616135) (lf 61029942616135)) (lf 3539303)) (node (node (lf 127005875298467) (lf 8633941003393546321948) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182403) (lf 7305649318299359805448) (lf 125908377182403) (lf 125908377182403)) (node (lf 110621361578709332567638062) (lf 7305766438277950718008) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 900805696709787676))))) (node (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 900805695837372444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907571875973) (lf 7010510420318724866056) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058031) (lf 891813886658396216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1138699) (lf 981890281211904064) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 738667307118886924) (lf 44535388872717) (lf 44535388872717)) (lf 3195139)) (node (node (lf 3422724115) (lf 14630469672) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1116992771602710582) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 6789194534027151147028) (lf 16577650839) (lf 16577650839)) (lf 3309873)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (node (lf 1581237) (lf 1117012562812010586) (lf 1581237) (lf 1581237)) (node (lf 108203214782563847118798886) (lf 130849266532384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387))) (node (node (node (lf 1597575) (lf 136348770959400) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 900818886352863272) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821735768159698950) (lf 792708308187611144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175186096) (lf 107759119499332) (lf 16175186096) (lf 16175186096))) (node (node (lf 112709673787525) (lf 1117004865827602443) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 1695947) (lf 6272640659568023879692) (lf 1695947) (lf 1695947)) (lf 3326221)) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 7896107289032050409536) (lf 105015642742935) (lf 105015642742935)) (node (lf 190221619183642) (lf 7010501420816051503126) (lf 190221619183642) (lf 190221619183642)) (lf 3350935)) (node (node (lf 1297071879269613584) (lf 136353669906516) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 106115691372719) (lf 630578716770140168) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273498697) (lf 792723699739787300) (lf 57731273498697) (lf 57731273498697)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1053941278180196404) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 918839882200645672) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 891787498379329544) (lf 44535120453641) (lf 44535120453641)) (lf 135255098540210)) (node (node (lf 1187975) (lf 1117021359777448042) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880044) (lf 918833288486420532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 76972793921548) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136297) (lf 1080969472141819968) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181475939) (lf 765696601867157530) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 16107159664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575601) (lf 666607517010395144) (lf 12953575601) (lf 12953575601)) (node (lf 62129453998121) (lf 7010591501604692099110) (lf 62129453998121) (lf 62129453998121)) (lf 12214919222))) (node (node (node (lf 319495) (lf 900822189384204346) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 1035953265466703912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 666609716033650700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1117028512710705334)) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7379535399074901999670) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 738671705165398036) (lf 14295916693) (lf 14295916693)) (lf 3326247)) (node (node (lf 120409073901723) (lf 12483280954) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 1117002667207360584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 7305739400187512029210) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440987)) (node (node (lf 8412526040113556504708) (lf 9150395794262824747036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 693629116385280008) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 7231916403891613597738) (lf 130857655943338) (lf 130857655943338)) (lf 15436177510)))) (node (node (node (node (lf 286739) (lf 100059182333963) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 963856090620674076) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 747672311913824264) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317913600174) (lf 101162049732664) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 614411) (lf 1053947875249963072) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 837764097147093036) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 855760899175350284) (lf 112713499443340) (lf 112713499443340)) (lf 3547567)) (node (node (lf 10403094675) (lf 16107044904) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9150449853951027707962) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430036119) (lf 828743700665794580) (lf 14430036119) (lf 14430036119)) (lf 3424565)) (node (node (lf 2080595991) (lf 13422805064) (lf 2080595991) (lf 2080595991)) (node (lf 1482909) (lf 1053967665586847844) (lf 1482909) (lf 1482909)) (node (lf 135805726941383) (lf 7305658340891777351716) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 1335443) (lf 837764098019508268) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1116991671687872552) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023044291) (lf 828737103596027912) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 1071967769371410506) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 1117009265149542484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 7084369478396991160372) (lf 62126769446957) (lf 62126769446957)) (node (lf 1958095) (lf 7453250294686092181516) (lf 1958095) (lf 1958095)) (lf 3260687)) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 900825487046672448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698504347) (lf 747680008495218710) (lf 14698504347) (lf 14698504347)) (lf 3342661)) (node (node (lf 2886000675) (lf 14362329174) (lf 2886000675) (lf 2886000675)) (node (lf 7084410014100092207262) (lf 7010393326728413020168) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 62129454243881) (lf 828752496758816804) (lf 62129454243881) (lf 62129454243881)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 98964502642699) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 105561572507688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 5534689831825006821388) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479)) (node (node (lf 1302667) (lf 131949851967499) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 9150548929844295155764) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 7305586274501646270484) (lf 14430134467) (lf 14430134467)) (lf 3473693)) (node (node (lf 963857191810515078) (lf 125356540198966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023593) (lf 8486529204579442917448) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369789635) (lf 891797393312579610) (lf 15369789635) (lf 15369789635)) (lf 3293521)) (node (node (lf 55528357437477) (lf 819740897712603164) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 7305586267904576503816) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 828753596270444582) (lf 1925227) (lf 1925227)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 1026922978950807610) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 1080990361923141672) (lf 11611234469) (lf 11611234469)) (node (lf 120410282221763) (lf 6124994649384040972300) (lf 120410282221763) (lf 120410282221763)) (lf 16712130745)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869908) (lf 8486367065097252634678) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 47834326425623) (lf 855765297221861396) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 119859653066816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325083) (lf 1026937271729553492) (lf 12819325083) (lf 12819325083)) (node (lf 125909316706469) (lf 891797393983979546) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 56628540153895) (lf 8486322014807327686684) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042054213) (lf 74773770272776) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574827) (lf 8781505956480817807402) (lf 69826572574827) (lf 69826572574827)) (lf 1106046)))) (node (node (node (node (lf 1106053) (lf 109960491499560) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 819749693805658152) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 7010528434717234380808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856913489) (lf 891817185193279550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 105562176995392) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 76971182915596) (lf 1695823) (lf 1695823)) (lf 3260681)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8855392020763685584954) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040023) (lf 909808493958610964) (lf 2040023) (lf 2040023)) (lf 3522871)) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 9150666050922397696102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 7231889378995314442276) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424627))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1116992771199516712) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7453340364479616499720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 679987)) (node (node (lf 385041) (lf 1117018061242564708) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 9150422829054728552500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396716465226540187664) (lf 7010591487311040937996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227925)) (node (node (lf 954862087519248530) (lf 125356405981236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 954868682575216704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794255) (lf 7305793441184017317910) (lf 1794255) (lf 1794255)) (lf 3260743)) (node (node (lf 11476967587) (lf 131956697071716) (lf 11476967587) (lf 11476967587)) (node (lf 864796144030826654) (lf 666607513789169672) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66528037642341) (lf 882795693897973796) (lf 66528037642341) (lf 66528037642341)) (lf 10469212171))) (node (node (node (lf 13221601413) (lf 963870384875814966) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1117002666804314152) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 6124985642184786214924) (lf 13490512009) (lf 13490512009)) (lf 7986798679)) (node (node (lf 1433735) (lf 10469310492) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 9150611980239078457396) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 6272586620770541846548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244321)) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 8634112164368642523208) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 6493992588950267789338) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 125906229436579) (lf 85770363011100) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 693629111553441800) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 855775195645329446) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 13691347020))) (node (node (node (lf 9740205138888510980100) (lf 1116994971498381370) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 128651317035048) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 6125012663782550487052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1040505)) (node (node (lf 5436219409) (lf 12080021544) (lf 5436219409) (lf 5436219409)) (node (lf 12416622771) (lf 954863185017077814) (lf 12416622771) (lf 12416622771)) (node (lf 1761491) (lf 81369229426708) (lf 1761491) (lf 1761491)) (lf 3375405)) (node (node (lf 18143888236557) (lf 131954281152576) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1080980467258097748) (lf 105015911276699) (lf 105015911276699)) (node (lf 125909249589412) (lf 90166933094432) (lf 125909249589412) (lf 125909249589412)) (lf 3506533)) (node (node (lf 88859811120685952419553286) (lf 9150422815860589019164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907571876035) (lf 6789140484234552836104) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 8781505959779352690736) (lf 69826438324327) (lf 69826438324327)) (lf 810733704162213916)))) (node (node (node (node (lf 1597573) (lf 126453166161960) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 1116987273641295912) (lf 31339370061861) (lf 31339370061861)) (node (lf 56630687899719) (lf 765686710423339016) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584161873) (lf 1071961172301643838) (lf 7584161873) (lf 7584161873))) (node (node (lf 80999653353768227677749252) (lf 1035937874786959432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 954857687458938924) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 6789140486433576091660) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1080966173606936634) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040009) (lf 7305604289999667413014) (lf 2040009) (lf 2040009)) (lf 3506491)) (node (node (lf 1564831) (lf 125358553464916) (lf 1564831) (lf 1564831)) (node (lf 69823216705591) (lf 1117021358905032810) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720617126) (lf 7010555471708161441828) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 918833289358835764) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 1053944574500093992) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (lf 2023603)) (node (node (lf 647199) (lf 1080990363735162982) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 864790092957876276) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 882782499758440460) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1035933475868033088) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698602655) (lf 82470352060438) (lf 14698602655) (lf 14698602655)) (lf 3195211)) (node (node (lf 12013854883) (lf 15436071014) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228129) (lf 6493920521460625080328) (lf 35738356228129) (lf 35738356228129)) (node (lf 66527500738601) (lf 6789167522324991524902) (lf 66527500738601) (lf 66527500738601)) (lf 1138728))) (node (node (node (lf 7231862348606289805445) (lf 1035927979182309430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 116556688949288) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 7010429357724455305228) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743)) (node (node (lf 1695919) (lf 105563585773596) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 9150639001836842729524) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647124) (lf 7231817312605183361044) (lf 186922681647124) (lf 186922681647124)) (lf 3211559)) (node (node (lf 85232590957988797898440714) (lf 125356808634426) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136352328261814) (lf 8855491107652069310536) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 738675008263716890) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 810742502000967812) (lf 9150359765465805717532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 7231817306008113594376) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 891803992664358950) (lf 131407411765419) (lf 131407411765419)) (lf 14630871130))) (node (node (node (lf 900799099506311300) (lf 900825483422728203) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7231817308207136849932) (lf 1679437) (lf 1679437)) (lf 991297)) (node (node (lf 96766755176584) (lf 13422362664) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622741) (lf 1026920779055136822) (lf 12416622741) (lf 12416622741)) (node (lf 2023639) (lf 7231862348601457147924) (lf 2023639) (lf 2023639)) (lf 3522861)) (node (node (lf 10537361557) (lf 116561655005256) (lf 10537361557) (lf 10537361557)) (node (lf 1581243) (lf 9150612001129799385178) (lf 1581243) (lf 1581243)) (node (lf 61029942616103) (lf 101162049536032) (lf 61029942616103) (lf 61029942616103)) (lf 3178857)) (node (node (lf 127005875364007) (lf 9150449837458353291292) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 738665112659066888) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507192090855) (lf 855785091249979448) (lf 132507192090855) (lf 132507192090855)) (lf 954848892238331932))))))
set_option maxRecDepth 524288 in
private def p26305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94a21ac07108690536036814c82a301b40a8415380da054a041c06b010502be04880ae815b024405640b3812202ca0a7c06d029d01fe035807e82db024c0b6416b812605aa21bc071086d10e60388438886701c42194e5587be3952721c04f1c8538c60378e308d2b1a543ce8f538dae068a786c17703453c0e045810502ea056a77ac55900693b2e38886fd8f221bf267ac0ef1d95325664a817702ea319264acc9502f233d2776c28501e60f0415941a19dda0682746c19100ce0c3c77a443b80e210ea392c76b0e491b86147806703223c343708e8c8dcb3c0c3724f51861a3a6a7a7c28f03220d9474683a50dc31b843ce87208e871c9c3a14f4d8d3a1b0e3d486c29e970c041ac4f498206050278cc1b503c51bbe37782449c73025471c46af8542184a061c6af01853a76025806b1d3927ae0278e6080fb009400e807c8d7727ac1cd89f2810b014404246ad80c6030c03186ad0f3a1aec78c81409e8f18742594f45878206827a1c39f12b13d060468ecc9e7f1cc43484f3d89da1502752cea501853cee1448e8c8e7f1eac39f4f39812a0a54070447b812e11ea354c06301861aa43d4869100f200147884f378582038275cc0c31d72050a23ec09708f929d65378a750bee29ea79ac06f052e0382799c44d09613cae0c8808b1e553cc618788529e5f185425b4f2d861e3a6a795c10b061e3b32794c03901453c9624c806307aa3c92793c0631e4b111c2114f2381861ab476880788d671acc0614f2180c6050a78fc3bb05893c762e884669e370e5c0d04f19860e080278bced10e991a2603186889e2b1aa40614f1388a212da788ce9103e91e563d687950c711ae635c87a90da60692728c0591ca13c3e031820f007a01d2786c36507413c2e76887049e13018c01f844f00ed3af61e082b89d37018c759876b0dca07cc00780051d353ace03186990d7e3af2752ceb303ed1c8e3c587228d0f00540618ea50d0d1bd63b586f49e0f0a6c3094f0580da0674280814e8e5b1e74396473b8e4e1cea781c76b0d953c0633b8a069dff06dc0ef46ab8d56030a720c0c3096e39043544efd8536188a35ac03b00c603b40ba80770d6a049277dc0fb05893ab60da8eac9df319dc5c94ef79da21a8277ac10b028109061b282409d0301bc7404ef3832e0a641da4ef1811a090238dc7ad0e353bbe03180ed031606840a08eed9d761b5a775c7510e4e1a9a352c6f50ed61a92774c0fb04ee0b12763c09101f609dc763468b8d161d42773c39906d13b9649d88ed9346048c4764ee3852e0802740c2971d011d963d687649dc33aec37846b18d62030a3aac7ad0ea93b7e16982ee973b19f45ce4edd85a60bb276dc67f173d1ad635a87ab0d251a3607c868c9db30c040ef436985a60da2377c0c31d4a1bba376c7a90dd93b5e33f8a989dab1e743704ed38dae3b463ce86949d97019c10a8eca9d9f0eec0d24ecd80ca030c75c814686d30bb43cb83688e331ec438c4b41968219dc5a147038dde1c0c15a4ecb807601d234fc7ab0d3d3b2674482b49d2b159c31c8e950edd3b1e02a80ac9d831b7c75bc7ab0ddd3ace75b86e08dbb019c760468d8122012c056468b81861a3435946858dba1b94342868b0d221ce475947358d5a030a344c0c30d521ab434286890d221cd4759ceb300f13b163ce87349d87129c2a04ec1835e07d275fc06501de08ac06186a90d5a1a1434486910d763af603a800302811c0e3d587029d6b3ad40614ebb8f3a1aea75cc6bb1d6f1e743564eb58d5e395c0a047078d161c1a759c00708453ac63d486b89d5f019401e80ed1d0f01d40618e870d213ab6151806f062a0802364c78b0d913aae0cf83b49d2f3a5c36e4ea9831e0502753c7a90db93a7e74f86b88d8b1eac36247318f521cc2752c7ab0d5505be049816e9d4703241624ea181861aa474fc6850da6068a74ec0f900f91af635e878b0dc53a6e0a080751d331ae474bc7a90d213a563d8879283d302540f44e53812e394a749c68b0dc93a4637280c30d161ac20f4c29f04a107860f0801d03d13a3e22c80809d1b06bc0f94e8b85663a2606187011d0f1ea43544e858cee2882741c06f05463a060da8200810301ac0404e7f80de0a8c0da82029cfb007c1d9c03303bd05c6049817087630ecc06d83b08e2f03741da468f8d1e1c5a3cbc7970e3139ee0df81c10c8d39e63d0870d8f5a1c3273bc1bb00691e5e3d8870a8ed312fc26f47578f461d5a3b3c7690eda1c7a3b1c7b10ec51d7e29386390ece1e8c3cb44f389e61d4c3d8875e8e1f1e8c3874e758cee2aa2739c2c3057a0382738c1c50542093a737c29f049939b614e824e9cd710242464e6988e61232733c4bd09b9399600d8031082509be0db826f0499398e2878509023d398603580fd00f938f61ef8e3c9cbf025c25283df08f9397615a8e5b8dba1ea43804e598e6e395e3c586bc81b3034c06c8034837706e40dd86469cab01c425284329ca7129c23e4e51860204ca727c6230c56393614d8e4b895e0382724c06b00f9391e54c83831621391654b8383161d390e03580fd00fd39063d487489c7f0a6c3084e3d812e129423b4e3b83ba075c01a4e398542094271bc1bd04991dc63d687709c6b164c71847af8f621eba719c6410c7a16742cb82a50401132e26484cb006938c60de829d041108ce0f783430465) (q (ReplayFast.packedGroup 6 0x418e33f87fa9def00e403b8ef70f1532160bd81751909337666e817b18f941860ba817718bd417e14e81bd0405417674c8140a0b70a5c829505980ae02c282bc1c3038a191a82ac08d05021ac2829c1b5040541462c28424a09f03a40798ba6a09b03ec13680b0a097065c1bc816aa09312b421c5047852a09a40db824ca08b00c481084cb0269410e8218c2704323712821c22d042608ac60750418cfe2cfa5a3c67d168d40fe33e867716c940f681c903ba07619e433d8b44a0772e843408b48a07319f433b8b478cfe2d1a81bc5470ad540d6241848118c13f167e284209fab126c2238fd50849090e2e88242a06700e424180a08d4b096c352503180b204e2352c09f0d4a3bc2817c593041133d612d8cf51dee027a816c095053e0382815c5e51cbd40a61bb83b0a04f040c0858c509d73019475c502580ba00d2811c1ad04ba3bc2810c555203f198c323501d894615f4211501b81be0334101801d00fd406630e82b8a02f065408a8152a02b13f4809c4ab0871400e2529002a023065c1bc829f075d403e1bc8e6ea01b144c28a8412859b03ec05842c7859a032c163500b8a8a159a74ac5451d29402632f8670827b043c0b54137827a006c09b50078a6e11e2802c2a104dd400e1ef8434883715440ea85728823104400f841aa0030f642094fff8c7615ca7fec71505d93fee26384ea9ff319941994ff78c8215cc2b8805d07b6104a7fac2d906093fce20485769fe315342f14fef8aa200d2097c12f09d53cde2a8854f00690aee15d8f3682fb048c0be4fed8a9a15ca7f5c2d306d53fa60db824e9fcf023c04685470bb13f9603387391d8a3a4c39a800b03e93f8e04784a10e793f8600d81de9fbf0f5c22984329fbb015c0574fdb88f611f41ec84949fb30f542248fd788463f5679f80789fa3010403280e71fa21e447e9ceb10d393f460bd809e9f9f0a141e083a09f9b00fc077822f089e01e27e5c5530bc53f2614283c10d621c941d04fc7807e110c2118fc59e7e01da7e1c04b015d3f060ca811502d53efe30b857d0bf53ef618581409f77046c16d816a9f7306540a64fb783260c3c0a0424384b206b41214ea5851206bc1b2830f1d493ed61c280ac9deb156c77a45898b12163c3234fb387020d627d8c55d0c8d3ebe1f183e10c8d3eb61c781348ddf023414583650ddd3a5e74b81f49f570f742094ee19dc20912752cea504893ea614c82c49f4f06ac7878e9703e53e9622b807e9f4712ac21d4fa1805205327cfc039089a121c03b8f9d9dee02827cdc69b1f331d4425b4f978d2a3c3a7cac01b1c913e4e00c8e489f2315342b84f8f83360a641e48317075d3e361c283b49eb70a240d7808d00ce1cd43588ed50dea3d6a7c5c29b05893e2614687349f0f0d9414586c30dda3e1c00782449f0f0d940c8815a9c97067c72546118c22183c7c2c5530bd13e0e1e884209f0318040704f7f8d2a01d27bec05d08253dee0d180a10d3e1b527bcc3dd082d3dde1868f549eeb07d400984229ebf12bc7af4f73850615fc30c85fa9c970a9c7254f718a9a17a27b7c30d1eaa1af40fb4f6d895610ca7b5c48701413da606580c907693d9e1eb84129ecb00cc20a4f638376078a72ec2830afe186472e81f49ec30ee41bf83b69ebf0a9c3084f5d82ea068a7adc1f3048a0c1c1b183ae9eb313b42bd843a9e9f3b4403c4f49895a0f5c21a4f338d061c2a752cea50de13cae1e884229e530a9c381c4ad01c1090e140870304853c9e76a874c8f270a9c1db47618ec21e4a790ced100f53c761eb84169e2b0ad434082b287bb0f741ed86469e2301d476cce991ea93af60268e48866f0cdc0a74eaf809e3922752ced51e750cde3328330865f0cbc31f83368d5b01bc35647b180ce3c423d6c0671d491a1603486848f57062c75747a980ce3d3a120c08d04811e8e0788f328f3b0a1475e479b811e3c723ccc28f1e551ad608286b48f23062c7a4478f83163c823c6c49b1e4d1e2e0448f288f03016476c407980c601e203ac06300e901de031807680f7018c03d415b8116056a0f9c06703e5028e04480a284870234121415d811605720b0c08b02c1108e0348422813f022404f4465811e1192210c0690841109e0348426884b01a421241f980ce07e20fac06703e907de03381f6828f01940a3414380ca050a0a2c06502890506032814088c7023c23140a181120282052c08901490916046824488cf023c233415f8116057a3b9c7a30ee51be63d686f88edb1e743c046b78f3a1ada39ec7a91e2900563d480148e531ea439e47158e521c5237fc7290dfd1bae39486ea8ec31db43b0475b8eda1d6a3a3c76d0e8d1b463b686d08f0f1e443c3477b8f221dea3a2c7910e891dd63c887748d071ec434147858f621e12393c7270f1d1d4639387508e5f1c9c397476b8ed61e323c1c76b0f051b663c586d88e571eac39546398f3618e23c9c7990c711a0e3c98638802b1a0c00a4f5786ca064414583a09e77019c79d4f5582163aa60328ea89e0706247814ee380de3b8a738c0951ce139b604a8e6c9cdf0254737426f812a09ba23bc09708ed02d604880b4816302440584e3580de38d2100c06f040111e604b8478841301bc104420580de0812101c06f0405081e037820684ab025412a424d812a0932127c095049d094604a82509c6f025471b4253812a) (ReplayFast.packedGroup 6 0x5ec076807100de01b40308dd91a6e3884081818b090612640f54cf580de01c46ee80d7018e00941c28391071609346f88cf5058a37e267ac17b01da00ec67a50e9858a44046c750c981aa031c0118017030243240564d8fa1d201c46c7820f1b45440600b802505fa077a873c07100d606cc6168beb21ce311a87fc17b01ce0282873c0f500d601c40368bcf0316040c0378c0901ae035403090e703461b5c36a8ebb0d8a1e447db8307186a0f141d7836306de3c0c5f050e780e201ac0bd8bb101aa031c038806b0046005c0b9817521ce02b27bdc17b1ef543f62b890fb8c8213aa87cd0e1188610fc62650e1888a4382712c25f0145388e7128e228f7708743dd50f7870e0d7a87ac0d7018e0f2c13c82c4a1e711145e4468b8d1612d2867d0cf1a2543c63ae871505e943be077821505061cf475c8691000601d2876c1af0f61408e1449022a1d741e42b646dd85121b727d3c20f1f4d43a615482151b1d439e5f090c9870605aa6dcc3af1869310610590b28603062c0d241b383660c046dc8c41219210fc03590e7188543260d983011b7231040358c4c988301ac222844121ce31026dcc301036601c40358c471b72112c8738c3e9b730c04035807118910c060d990c90602324e28e90da8603110c22683e900e201bc0368023002e324c6ee8d3b027204d46c0830102e603b40c58f971b7143260d990c909d201c48748e230892389a874c071088e38962288e24a1cf13a486450e58e1a41da0d9c1b300e2344c038806b219f2f142288d14836706cc22384491a3106ce03590cf178d06c60d981b10d05438e39b8ec51cae1cd40048142a1c3110462050df8a9615ca862d0c5181d43761478f2ca1b71fac6a7c6770fdd167e38682f48b37167c31d859a9927381c2218e0083d7022401c80a10d421a747688ebb0e7a01d40f58140990332046a78179192532060bd8175190143667588140815702ac24a50d787aa118a86ac1d11db92f5e5d38bb7174605dc5da4ba7a1aa2e9c0bc8bd6a1ab05ec0ba8ba4a1a7074c2b650d180e201ac61684451861433e038806b179211145e24fd7802600147eb50cd88a2360a2b2c5450ac93f1e32f83550ce1370e1e88fc69b1f01c4037806b1812363c1108dc29e673ccc17650cb98fa402a864c023002e431e09a838f02711af60fc86bd028d43161058c26a17b42f420b50c38b022eea860c21717e91f763f187d3083e1f7285fc215041e36723e1c7c70f760cfc3e150bd80e201bc85dc54b0b3942e6724801d040142de34b8737088e10840038076a16b177c2f085969f9f06347e750b385061ec2342c68503e942c612a8383049d42be0ca90ad8a0a053a855c1ab21530a440fa50a789623d3e7a7874ca127012c8494e8f80a23a3a852c4ad0869428e06680cb0c254286245909f87b211da296c52d02e1427673d82008d4b0d9412d909d02b6000c00786a4a13b1b2c36486f50d460904002809e8d4b0a04352509b831e042c0a350998a5e38f284bc28903f142560c98146a12703e403f509182fe04f2847c4a90bb60f9c23c508d8f0a1c2a2e9c45d0ba5422e49b88e9133f048c4cf508980de080c01580e08ebf0b5c0ab875ea10f1994323456b809a0202178c3ef09c61d643ae87750e2a15ac31a82f0a0cf151c2b2462f8c5e18c483350858c66136c2b550058a9a3dc480285e2a00311cc2494ffd8a9615c27c2c5730ae201748004e9787ee101c01a4d8d839e0aac1334cd780ae02d2665c097012a3e1265ec8c10b5e209a655c5470ace31f67fe877898e3048417847f387121fca457ce9700f121b668e886c8fe71fcc3e647f9861636323f9c7f90fe60e2c3dc8cd7071614744574c6d812e025431d85e8915f00a400c81351f42034406783b919951fce1c587f90fe61f2441c880720da3e8406880cf012e024404a809311520274638823b118e3dc445788b102ae31ec636830b077231f2457c8b7115203440678091005a006468e88af08320ee446a83f1073e32f2638cfa101a2033c0488095195631c418583b91959420e0e7856ca103196c3384cd781a220b601582008ff31fcc431882d0ff2145c291885981a6033c2a047f987161fe404b80290032025404988591a3a14cc32081350bd2335a83fc6410ae51fce33b87f2a0fb1d6c26e4ced99da336c0bb8c5c9997322c66e83651995234633b88d0a0f7159c83cc7750e2141de16882ee9947027422f8ca2a0eb339c0bb8c549f2703147c95073a0e620742d2881ea0e716cc2df88b2999702440498ccb19b941c612e825919653286650825b1b3d1f263e4838706b941be83781cd03a62072837c80b039e210a836c097012212426a5c1cf19d7151c2b34cd7991608ec06880cf0772352c66e4c8b812a335c645817702f233aa645ccd70122025462c817519151f261c587c8a0d7151c11d85d48a4b117c2924d1d812e024c68e47c9a0d61f223edc7b90f8a048c3ed506b8f721f34014801906ae04cc06880cf07721fcc1cf8cdca0d3151c11d845f0bb1419e26f906585de418638a875c9a3b131c2994ccba0c20c3c6658d1d02f631b27d0c0cf1f41418604880931a8a33540bd8c769fb31dd42b24d47839e402a66bc091012a024c63c8d4702f6335a6a5c861073e2322677c49f1fb133760488093191f33748308cef02f2323a66eccdd1a95))) (q (q (ReplayFast.packedGroup 6 0x3cca8a5c1d32295447e88f8e20a35f41e481b514ba2962a128d6c65f23570d4c3385175a2ea0cf41a488f8a353151c2ea51a78dfe1de28d2c1cf11ed468e0e98caaa34307bc2c3470380e21c0a8cfc1d32289467631589eb08b5466e7d7843aa333447c2b6507d87e241f28cbc2a5213946562b8805d03bd464e2678e3a88f7129c23d5191899e191a8a7c2d1039a453a8c7ce970ae12d2e3298b4aa31b06d42ce518b894e11e28c4c4cd22d9461e2a58574a30b00740198412a03f152c80f5183846e02641324aaf955e0d144974aaf94460d3c5575181869224428bfc0170fa545f64c78677131945ee32586510c9a2c028bcc14f065d45de55f834f14610b9e17382e9006945d64a2833f11f945ce1a0834b128945c620483d908f145be0e682eca2db16742cc916b895a10ca8b4c1bb03bd31f63188c7ca2cf014c0565165a23a11e28b1d0792015458614b8624a2bf00c400f8132a2bb198c2ab8646a2b72cc404e8a98a2b3131c02e805909d5455e31f859c94bb073452e51558bd60aa4313515385c20df28a8c7751a8d41f6833907d0eed28660e981d11431453e19f82eca29b033406f82c496f33bf45bc5065a0ca138a8a5c1d1144145260e483e921e1451e2d481ef1b213fbe2bc8573081a3fba8a2c2d105d93bf677e862a9e0f3c1c315514385c245063318334a27f0d2453e513d8cd6159a89dc3e722731fbc23c5137867619c289ac055016944ce86f859b0c52363c74051318392437a1f3c033003e0f9a3f7c0df019a1fba244c09d091144be2f58622a25b19dc56c512b8cee2b32894c71505e53fae7f5824e8fdf0b1488343e787ce0f643f75127a24a442e33f910a8abb0f9c2ae5125942619ec4ff512383a2402a890c3f11ccd3b6e1709020970f0f7c252847896f312a43094b3b854e189a205c5c90b62299a095c12b006904be205812e96732cec33d867716712cee59d867f170d1d9e3b3836a96eb2de433c867716e92de65bb867d16f12cd676d867b16693b6e59b867f16f12d065a0867b1db52af655e90b78cfe42da55ecae50cf62af288fc75b0eed446e25482a1223544761f383d90ae1446e12a803308f944662008ffca22f07242bb51158f421c343aa82ef0c6e137a889c54b2223196c2cb4b598bde17dc5ac510f824623ca886c4d10c8d442e33b8a00a213048c46f51078952189a7f5c29521d11e5e7f587971db92cce8838b370cf22cca883c67b0d022dda5afc3ef1ccd2d5e5ab8b5ea20b10042bb41db83b615da881c40108b52e765ce86790cee2e6a5cecb9d173d440633b867d15c543fe57086790cfa2b9287cc341069a23e2878d0f109c52cd633b8b34a1eb19dc59e50e985421892873c1bd053a0952570cae30cee2b8209dc10f0275438633b8940a1a3192c3288ab2a16f19dc55f4f7f81da3dfa853c0f1214d1a9614286a48ddf064437749d381da274a030c0f300c133d60738cf4a0e303c485b4f5184323d42650d0711941406607b90189fab03b40d14fbf81e23f52738c4a31f7d397610b8e5c9c4b190c73840438086389285fc219217d433622490e0a0a3128c8284f6b81d63daa7cfc0eb1f3d090614582408f3b03cc3ce4f7b837e3dea4f1c49913c543260cc8cc0a17b010487f50af822a42ba827c0ef209d40be152902e8f27067c3c94fb9822a3ee23c8c0650f211e2e072878a8a5b06642964c93853e324a71bc29d1c6d42a6045808d1fd5425e25782a101c13f5e25584fd1fbd3f0e0e982648c3706d410045d7811e023430d85d69a8f16a46a34fbd852e081a738c37d070639c27bdc31304093a7e32283348d0b3f5c3424e6d835608340f94e41835e425a711c059027538861f890368b8716e42e14df98cca198c21b4df1888e07aa6eccb5716ba17b45b04b578be617bc5ab4d8f8cc6152c2cb4d6f8b862d4c2e28a508b87171c2e18a6a8a5b047429641a1821605dc07381a09adb03e47e1413d833204f26b5c64707ba359e2ab80349acb25544a083411391278e1e9848108c527760de8e6c93b30a3c18487ac93a7063c74f8f5480930124225856307e906860c583bf03423ef24e5c55908e2178a306c60d139627640e889dc939707340e789e28c1b272c4e981d31399182e30580df0c19358e14b82029ab70a1407b86211c8134de02b80ac9a3f020c04080cd0f6b007c219427b8b0a42a2030c17b04f5005e03087b50886111c22480171c4d1ed600b806100d643e2013c4bf09b9005e3da8061087a009c00b90db0cde145c28e90bd0fb933d60208f7a988306ac6204cc18a5e05b2649c36d04dd1fbe0ef85768f9f0c1c80847cb8886389a26bc4d70c8d1ed603587b521a230ba3dac0610892111c707427b84be027a0f5ce23089a113c71641b383264372030d0e700c201c46c080712199018687381b300e2031c037806d002e01843da817302ea1f2c226845103d632046b18d6b015e02b4245827304f635b46b390f51aca356c04784991a3e363c14487aa8f9701c466090c91add1ed687381b301da00ec038806d0f6a1f2c7038d3b0f9e062c7bf47cba1ce1ed41c5838508a21f2a3e7c38b0722035c06390e88f971f2c3e780d701aa01c47c687ef073238620f5c0712192330a030d0e70366048421e80d5004e008c00b809902f61ed41c2818502e214bc2488cf5089a0184649841280c3) (ReplayFast.packedGroup 6 0x54293fc0510a360202744c2871d12406293ec929013a266a690cc5f189e314462b8ea518b11ae60c586b902810ae614082b898e734941848d2098df31bc1848c729bab37546e5830f1bf93756186830b1ba949ee028845900fd1cbe39786a6a4f3013c2b881e4a4ef06f414e8200832b04540ca5275894a0f7c21d5273870e0782938c00d00261ec25ddc229177549be2398532a4db0a94103526b824641da63ec62d18f949a624c84b2a4cf07f40ef45558aaa10bc2ce5265894e11da931c5530b3149861d483cca3cf017490a4ef180e645cc8f340a587aa127c034808f031e1acc35587431d6e1a7c2318ef102ae02927a3c0f71e8d3c8e0318f2284fb0254048827d101139be0ef83811cdd497e01d810502ea03b40ae920500ed01262408048a4bb3dec21d919b00660c74102525b87be397c81585530875496624f83d50841495e082818902b94956128824d038a178a929c11521913f4e85e8fd30f2149462a685e489eb03bc03c44c38206130c27a524f8bbe11e2769ced300ed4936183835ca49743ec2bb5249880a3ff2923c19f0f260dfc1dc52458b2647b2030c04100c140661439018a237177c88d404381d2010a822c03320893ad60328eb49f9306347e44f9781da3e5a871c06521c5484e0c59212a487113401f8076a0e31b8c34b8075000a07d27e2d071088e395c3c7801100063f12920c05b1cca04d291fc04d00fd48f63b8856ca47739cc313523980b6104a783cf070c4516862f28e370b41124e0488097092548de04980970a6548d68f591f086330c6432352338c7a18fc08f523181f202c22a7c54f07fa15c2907d20f0af1488633d8894913719dc44d52198c8618ec199489b8cfe226a902c6c50d2547de2c8864692870e644a151918cc616721d9c39107652d2602d8138960f2c1c5a4513f8aa215ca89dc66523210ece1c783b2a17f23f41a3894487670e2c8c083b29ad70b648104cad871642323f7c6032442189a130c23b04c113166d88cbb04ba37b21d9c38b23ee0e1485f8cad1ffa437c1f481c90766102424887ef1fb60e3c297818502422af48788b3487670e3c85f90df03923ff402e854b070a32b41c5913b07663f840ef81b907fa009401581b5098a45b431e8d6b0a66055490c908d8cee19fc4bd4d6b8716423485f44c5898a35aa846d0df1ffa01742a586230c0a48c22eac23b23fe42342ea50bfa40a27241c59205217e19fc89f50bf871648141c78385217d48c61c785730c56077c75191f30a8142fe33f8b3f217e1934917c7150f4e19b2902c38b240947561fe84c909d544362ff85e49bcb45343144d958cc24432656c54d21be17fc7f885e51c6e4752650cca11bca32b412f8d94a42b025c90a5087a3d6421a916c0c501a20b12915c54f07f615c2914c0c701ae0b128c4c63d231147562cd91d51ca9489e2e485b114e542fe55f8a4f1532073485f5225852a0942843c4cd210d488e1f38478a4430a5414d85e4a43f08ec1b3521d80a202020cac195029d3bfe2a68573242e3bfa751c0db1d450ece02e83b308253ea67b48fa89f17428c7c54f6b808a3daa90dc1b704a5465633b92108373190c0dc9194a43325944e0893f124e08ec3cb4fe1805e3f8290bc05d0ae148561ec8034a42348444a052138206050a8fbc38b23ed48461a68912a41f104c2a78572a41b03ec283520b87ca11da904c1b5240f0cd4198819b029d464e1a791f12325481633b867b12f1471606491c4a40714d429052018546080a590c2a70c252c1e5908397160d3fc62a68ff10bd206dc8f7434f85b2421a19bc337065d0d161a783451471401e268811e82c713540b1900695e3198c8f5864695d32ba45784ae787322b9a85fcabf1dba2c425aecb5d0b662962610cc2117ee42fc6c551ff839a3b728fec33523f7046432351f994be009c5324adf956e08ec56f51f7872218ac07d8efd058947d62228451185947ce27b84ff037547c6332910ca3df17a4301824c9dff15342f48eff0ae50b7616e82df006947ae17191ee8a0f428c31344fb8a0e13ec3235181869619dc8c04c21a3d630828f7c2e5006947b61528202a1df019c8774af1961e0e7c57851eb8442082c60251e99862479e6fa82151ba145de33284d105ca191a89fca4f167e16d45974ae58c8a0cc21a5c97b069644fc572434b869645da8f2c39712cd30866e090bf1841478e3338646a30324fc8c08978a3c325e44a983431221477e1a2834f11f12ba61cd839915d1410e8218231045a086c60141138222044c32351dd85ca0cc28b9d1731b82087461046ef835e1bba8bcc36122f1476e33b8b1ea2e7085c1178c04955f45cc55751d985360b228ebd1d70d0219ec4e351d792ee19e44bd446989223f6c2348e52a3ab19842cc51d3931619e44c750eba1d60bb28e8c33f1221473e3a884b2a00f401c29951cd819603241db51cb83a6074450f468b89321a2a8e4c3d7086d471e2de85bf0b6e29525b3c3590ce128760e88a1c965b2d9c33d8b2ca34f469c13351c5819a15028e1c01710f9470631b916ea35f46bc17651bf8c423b2263ecc7d0acd46f633086471acf15546b343ff87fe12328aed15d00690fe61fc84eaa37700cc0f14d6b8cc235aa89fd13f169146e62df8a20a36f0edc15382a30b3546d61548260a367133c81051b19dd612c2799c2d10682)) (q (ReplayFast.packedGroup 6 0x22ec4378fc7076a22241cc8203180d079e3e4841901a2006401583810706079c41a8581116620cc837820317e122ce20c8581003200ac0f387c90b5203440158203101620240e98bf0906b006401583810706079c1bf80d1018a22cc422883503a6080c40f82c5114743045f8487b8f9210644298581118631b4433c67b1119214e068802b0412034c0678095012630045ed88670c2623243218f61180e31b41be836510ca214c1cd887a90cf03440158209012e302c04a8ba5182215f42f388bc90c318ec31f80d100560824067809501263d841be88671192228c43048c9812e02542f448a3917a23244398581073e301a433cfa101a200ac10480d3012a173c309886711462e942c0885f11860e7c4384ba59802174460848a3982e174461e486781a200ac1048097186e2f446058c7f061e217a3e4cba510ce025c04985330c7a19042ce87c9253a19c445b88270b82228a5d2c41901a6033c01680190a823cc42898515082e433445148678832219c612489d9d8a108a433cec11e6234744338ba5012a025c60e8091175600b400c851f082e227460c4ba59e62347404b8091005a00640498365174a2f8c28f841717be227624790cd1139219e7988d1d012e00b400c80950126147c20b85330c8a43341be88669e63034c06785170a813b0604b8c3701222ebc01680190a3e147420b90cd1866123c44ec48511392fce00c802b03ca02540498399111220f440a81d117e536e6415867b102931b61bf87f297e72f641b28bf28d4b06440bb86a4984b22dc41385c117fb4a744514be981222fa48278bac97d303a40738be890bb2eac5f9825f182520761b28c348f93034406783151ec1106640e87c91996231c04b8c45116e41b494e88a90832228c1f68c3e8f93196c338809317c202445d8801900561f247e3835303ca2ff442e8beb072205dc3fb880103a21fd242ec0911762025460d825d245a20241118c248f9315ec42e837f0f912176068802b040230240498be1012a306c0678029003221745fe81e3070605341d78bcf186a0d94798485d812a306c108885d1d821b7242ec095183606bc0498be101222ec406880cf04ba408c12083631b7120763f3929f103a16a42d3929d102d207663680d1003200ac40e8203181208440f78bfd10ba0d4c0f2529f916e16a44134419805a0064454841908be3474458529d805a0064836841508b531b633880d301a200ac636865f0c260824625cc4b0afe302294dcf71012a306c04b8c4518961744463911311794a6620084950af24a5e763862aa52b400c2485293881243ec7f95291a50614ca7b8c095012e3dc20edc40f03b54a3e2a881d51fe54a2633d89c895974a2456548db9256252409188daa51b19dc4e3528b836a4912944c3f115891df631a82ec8d1f1a3c3be52878cee263a942c93d0cf2250293fc28303e9490e0789242a4fb181c3124e8981ee3a22926c663067148d6169823b06d548c62a985e4a343091c12581e2a21b19648d050c5a4da3ef43124f659ba234c41878dfe9e2b074419f82d1195538ae27e8e549bfb0f94295847c9bc3044c01a413d827a14ca6edc01d1ec902d602980b49b8b076486f4d4da46a00d2188c1ef05ae0c426a4cd49218a2ffa6a4cd49042a083c6d44d499b2208846e244158832146c20a4cf380c601940348bce85673dfc11082b28097012c91844f39cce12f42794cf1873e0b5c1b345258982149266fc55322192a1e66f8a8702f23522674c25f01d23b543828f1499c317fc7e54cdf82f62a1a63bc17b02ea31da66acdfd0b02371a572c63d15c932461508254991b410c6104c7f98fe376c2be8de098ff16042bf8e2a98f731ec0bc8175192131ee63f817b1a992b5e56b8c6295632ac462b4b91803e01fa5c4ccdf02ee33c256bccf302ee3382558ccd502ee33a2543cc8d02ea31ea2d5c5ab172229ac53c85a314e129be5358a2f03a6287a3afc4bd0a8a1d7a533c1cd039e2b5a2d5cb8914de29a42d58a6694ff29fc55881cd150d29fe0e881cf14fd29be2d285b714dd2e262d985bf0b8a2e228b4c04f22d12e469268b910b5e2e2a926c5a90b762e5a8b7c5c1172120b641680e09eff00f49264f01845e01ea73cc03d00ed336e1038203063a39ea668c6771375136633b867d138d0f160858142825313a409443a3a0ae09320d3c4a70a5e427a094c0e707460e2c1e2804109b20eec28e851311ca069c47886d70daa1adc34f81270252027c083851b11c2235c32785c9069a19b473c916e878b49fc28983a30a3614747808cdb1fae0e2c01c8f7f0312062c9428195078a33427bfcfd71efe23c42e48f0b9a32111c68a4cdba4fe0e8c28d851d1e023f5c66d4f0187163c0450242b39e160aca926c22100e943ce1ea849f08453b4e01c807699b33b4c0d243a3a4fe146c28e84e907463362853c9c9138b19e44e24cdb978a43cc5e34cd982f63f5c0bb817301320dfc1c4898d250a06640b7852f09222664667c09d124d0f162238cce874749fc0bd84e90a3a146c7eb81770cee0dfc1c48387078a33846728bb5250a0e8c24d80391262246c1a6809d214d0f160b98099033205bc297849124f90e8e0bd817701ce026404483bb19c2339466d806909360f2c1e28cd9191e0a140c680c30e4649341d1528599c233942238bb4a50706640b55281833a) (ReplayFast.packedGroup 6 0xbac0108029003204cc1c5889a882b0bac0108091005200640498139030a16c420a88010b7e1fd23bfccdf20e510562d882eb003200a409c8091012606143ed87f3005a41b420a877f206a1e023bfc091012633dc672817718cd16c600c80210cd200b43bf843d0b9216c4290906d201a3ff440f477f80421dfc2d9857b05d602440498019005204e40c287db01a60344016802b0fea205c1018ab10b0208f428a843a8fe7025c0488093192a338a3bfc2eb0122024c00c8029027206143ed8021018a1dfc1a68e490ffe0084175801900561fcc45590df03be0e2444d47f380420d341758091003200ac04987f3100619fc4468ab10712084410e81df17711dfe2af87c90c2a00842e5877f1d4e19ac1758091012600640148139030a1f6c3ff8c8b0dba2ac440d880381a200ac3f982028fff200c3ff87f39ffa452486f47c9804219f43e444938812124a3e4c8d100411ee642485c510151e0601088a50b7e206213ec67f107908e633f867d1121079e68e80290032431a010c02101a600b43f685170a3e10ca04dc63f0c86165a043c44903d5008604d81e704fa08a411780210cbe1e0406880c50032025401580930ce20d4c0438239058a077c3e48d571b260c541b28d9e8473197c3388353072208e23d9d07519a51a1e6438d4302f2339a11cc7b9003200a40998091012608f4224851f0fa9021e04383830f99021e114822f00c6034406280970122021c00c80950056024c16281df0f92355c6d18c9d1b263694101831b062a127c1ea80e50072332c69191531b3e21cc0c7810b105e0a2c11c868684fb1e046dc40218f021ecc010827d1f66204a13ec0210f021ecc3f987f51022205406880cf06c60e5c1d7827d1e96337213ec0d10f02033c1b183af0042205440883970f66031413e82c5071a0d6213ec86f04f91fce1c783588f930344062801900560b140ef841880431e0401080970056024c79887f30f9238cc29947f39e62025c049857b0b6a16bc29980d301a2190446486130a3e188c45047b3819e034c338865d105615023c0cfc718d9106610e822f045236220f3c09b104e08c4114822f043a03440628019012a00ac04981e710ee0e041bf841922a60e0c16281df1b120c546ce44198136209c11881e710ee0e041bf80d301a2033c01080c5105a0d6c778833d87060b120f3c82703ce231c04d8231045208bc20c83891072098437d870f1dba0e1c426423fa3fe3b2c13041e7812a3dc445b85a90b76230466f88cc8137031400c8e4903ce026c11f87b3067a1e044608f71106a21dc463802b01a2080c04a87f3047620e43f3c38908311e0632f8f93235640243f38091005200640158093030a0e443c0813909d215e219ec23f00560344101809b012200a400c8093067a197c7c9851f0a3a19c41a9813910be061442e887090bf207c45f85c7113d20d606980950126454c59086248f6708fc04d80d1018a1ecc7e3865f1f2646ac16283910fcf1f9c00c8029026600ac068820310ba147c43847b3818a03443d982c5071a0d840f38f71118e209c11f87b3112a031406882c5071a21341a48835118200ac10180d3012e217c70285d10c26382a42fc0d301a215f42c086131ba521760488093174e430c11e485382f2322241ac23f118200ac0688203018a024404a80930fe63af46458185100d1ece11f88c103ce3dc4463802b01a2080c0628019012a0dfc1c48877107208ec72487f2847f079c04d854b232208fc06880c5003200ac86f87b3058a20761c381de8f67079c04d854b232208fc352c27521bd08fe7c9866301a2033c0488029012a024c7fe90df0d4a0e341c18389076a0e4420c86711ca20c4c5f4901f09ca08fa352cf710032025401581df235a0e04463882710ee20e411d8c13055608b444a8351182908fe3ed8bc3177e2e8c5de8bb70d4a2ed204dc1e70136034c06880cf0042031441690bb0cb620d204dc09b047e1eca3f9cc1b0b0230023d9c0d1018a31b4162423f847e0e0c3f9423f83ce0e347c98f7101a6034411f8b6710c2184c429929a847f0d6c1c1823e867b32f4466423f81a2033c1d7802b0412218c44a884d10ee230419e839719a908f66408ad68137026c06880cf1ec1029642e80a5175209645d640a584b609745fa409b83ce3dc404b8091010e02540498c6d1f26217c3d98863118e225445988671f4221dc40e839717ba305c5d78c3718462f3411e823b047e03a424f83d5031e042c05280c30d0e117c364809b02b9219e7b880d110f6219a459c8531181217e0f38f9318da217c45988531119217e0f38f931ee2034c06888b30c26214c312885e90a703440f38f7101a6184c015820910a6312a42fc0d101a6184c45f88c310be22f42f7839b187922ce06888b2903b02540498c1b103a2f82429c58110a522ce2a5865b0b3a21ee30d90de90e31fd440185b50ff921be04880951941106620c889490cf166c04a809306fa38948ab483591aa31b4910456398aa158c630482b812e024c31e85328f93219c46141e79f26079a20cc67b11a9079e43d87c901a2033c0f384191182230c4388fc7076a22341cc865f01a2006401591ab0406207c0f28c0704222fe220cc1e710f61f2420c8581106a16a42d38bfd01a2033c0158fc70cbe0ed48d582031056204c5f98c06906b0344067802b116e)))) (q (q (ReplayFast.packedGroup 6 0x1e066c5822918091d7e3af8d9104622fc23afc225044e303a374d04322e647a2345c943128919d68878940837306e40f04419823605aa058cd490162106445144f184060ce2277c8df082b19ec47942bb87362b9a13eca2514322922058cd49044608a41088c02804f02c44c78517004e3e4405886230bfe19ec277827d12d2147428b8fc706fe0e2c4c3897f1302260c4c2894712b21d7c470427d8a3a145c0138f910162188c2ff86010c5609f429c8e6905763f1c6368e728577220420a8b2916560aec3ac8a910eea351c52244ef8caa2d2a20acb2716462ca48908b24846b263c0d8c67b12d1009e31187c907d202c42ff85eb0a2e14743c0898712fe263c4c089830cae009c3a987af0cea19ec4b48fc706fe3d0c4a3415b867e23fa058c62b0f821a2c28e86230bfe4054058815b03621114224823503322f940cf8c391dfa18ac3e08415181a160414784ef0cde30bc10d8f6e89df188c2ff9015016213bc11a819f02b606c42248445187218ac77e87c103322f9420a8c0d0b020c3c0648bed0ce213c4580867b07962bba278c62b1dfa188c2ff84151f8e46ac19c82c505ca2d241c88bc702ea23aa11ac5171dfa188c30087c10f9209f411a415b89de188c2ff90150162056c224844517a5056e27786230bfe4054058815b088e2f52277c6230f821f243008efd04fa067428082358fb603820d8c27d0c4618ac2ff901501621f043e4815b088e2fbc0d88c3b1c960b0416180fb239a14745d983070cbe19c43ea805d00b63fb45e4841108fe3f4a0d8c6230bfe4054058815b088e1f043158efd03620c3c1858c0f0f9a30c20d8c27d0c46180431585ff202a02c43e087c902b6111c5f7818b01ea126c0d886711862197c1df823503322f9c045810b1d6a0a2c1478c1f1c62303a11ace73128906c631586230bfe4054058866f067609f43008efd0f821f240ad844717de062c07a849b00d20aa43e68c0f051e06c45f381990a3a038415d80fb17661f54044805b0e6a2f2475d879083630a3c034808b0f321cd420f84ef09e23b543d681f9035606c4374823482b709f43118efd0c5617fc3e087c9189a361407687d70fba393c7258187033a066470e8d3f1ae61f7c7aa8e570d2e056c66383cb1dd236f478787cd1bc5056e08580ed007205dc0ad809f04ae3c7c77747df860e0c3c8628de282b7042c350869d0d463aec36186d91eaa3c6c0ad47dd8c56188c2ff87d70cde3bf43e08d8501da0b0407d851d0f9a331c3ea8de30072017402d8fed1b7a3464208820f02f611fc7ce80748faf1f043e4827d0ce219743eb87db8f0247123ebc6231b0a383c0768e4f1c9606740cc8e1d1a7e35cc1df830b02161ae23e0c6230bfe405405887b9219a07ac7138443189907ae223843f188502c6058827d0c46180477e862b0f7231240f587c90bfe1f0415d8e730a3a1f5c20a8e091bbe08641ff47d78a3a1f2407080fb189219bc3e68ddf0faa01746dd820f07fd1f563ea8fed0fae104c17e81df1dfe47cc23991c48faf0f7417c8e7c8fab104420b83d909211f2600c802d1ee2147420b47c1816238b43dc8c4903d6188c2ff8efd0c5603240ce819f033234f46b887c10f9a1f246ef47cd882a139466d47c981e2061c70c8d830f923a346618ebb02ee3d4a3e4ce190b9e0f2c7748dbb1d4609b46f9820f1d491f060858d831c3219c4704865f061606841df8cc31dde251402b8173071202b23dcc1b30c5502c631581b301611a2e07e8084836703f404140b184fa188c3008efd0c5600842ff86150366311c5f5844b01ea30fc3c085170a3a47142a084151c96061c0ce8199181230d46798bcf17c20a3c187808b01622ec40d08c2d07963a8c12b8391071a3f4409b8bc4816309e485080570162311423f868a8f03188c300862b04fa147429c82bb1c9e03ec3c08473211e1dfa3c0c49108223fb480283811dfd1dfe7c284108367188c77e862b08a236040f585ff0a3a06cc6ee8415a0b63fb420a82090b6300740198416882b197c33882031ef600747bc41b38a2e1144315821d0366381c1e583ff91fa19ec48941b381da3bf4311833b0ce2197c94092471a7606cc70b427d80d601b4037807101ae145c31185ff0fa6005c19d9009248e1f743e38dd51a7a2f3c2288d3a84731944799402180420ffc13e87b904fa00841c3823884fb10541c7841507fe00841c5827c882b10541ff80210cee214220ac021082a079c33f83870ff6322c1c088650b623dc41c6888f047620c22d8c38110ca02543e687c10f92337c11d888e882b00848368781082a0e043bf867f0f9a1f241c387fb111e221c44185b110c91f360108389102a16fc44447c9804220cc2df88088b6308ec2d847c1804222242d2888c8eff008404a877e882b1e0483683ff004200a400c80950266210c20a85a519be21123c0d06d07fe00a400c8f710f0204cc20a47819ee241b41c687df0f0200841c390628f031f041c087810f9a08ec3f4478187021f5c2d8c09701220254049809d195e31e422f815710e5105642087f7107e211c22f878087ff1f241758021012e00a400c84151a3a16c40b981330f021f6c24983ff0fc216f43ea47db804202543ef87d708be1fa47b8877e8f03025c0488093192a1fcc6a8817b190516c620a80210122024c2d881850a361ff42e487f48b63) (q (ReplayFast.packedGroup 6 0xa4c1438c5918be316c0de819b032e313c6288a4918aa00f41148f1116470c1c1004a499d020eb4823483380e20084070902d05460a6462c8c5718b602340d78a4901de20cc8594b078bca37f2580ce49174500960de8c59036a31540158025160206b47254b01837a31640da8c550056009472588cd01fd2bbe256843a95d30a34635828118b606b4466489f8336054a395c315113e317203ec0fd052e080c7248663189e314c4a18c69003e00dc02780510ac6461c574831518be31846348c670896314c07a806501fa020c22b8c6309360f4403e87331d8a1cac44883f518b211fc3fe90b523152ba6028804f0ac6315462e82271211187e24d803d08a2219434d875101e2187c25b4ae789320f4c2324ad78c2e31a2548c22718d12a1e21e844f086a0f5c6304a49804216042bf8c631e5231aa0d2c29d18b2023414b8c5b00ca09fc39e86d303491c9e30c8c68834b314c1e081a481ef0a7462c808d052e316c1528c6b00ca09fc06f80db01ee127430e86b30d561c9c36285fb0ba231942a085230a5e31448138a2586ca0582409cc6b0c3a127407b857b04fe037c276842b1026313c03281930d7a315c14e858d18b241543b585fb0ba2319429a902a8d7b064c032830f0d7a1cd47668ed5001e07e235ec00900161af2409c42f1025260e63584a30942318c63292310a6a397a4a1c18b031a220e627832718bd06b6046859318c601a463480e3019a032406580c5035a2e8c4518c6718a6316c24d86210502096411188831d9106b62c98c6318d2038c01e8449045201e40d6869091b3188463341ad98ce06b424d849d18c6164c63541ad98a6319c07180c91d621cc401e857b011a06b463184471f7e1e3443284ed00221a5c36c88d9017a0a2c1468c5f18d6162c2c88943189e05041838ecf0f25250e193815311ff045c8fd48d980c61eac39e8c4f031206346288c5f064e405a0d6cc5318ce033401e808d0b2631ac634828d08a21eac4328c4f0a1e15ec0e486910d323a9c3c181ad18ae164c6358c690452114430b85cb1fbe158a0d6c1ad0512083c0fa48cd81fa2e8c6298c6701c6032c4668c5711b2234410148d981c603f45d18c6718a6233462b80cb11fe318c46c820291ff314c07e8ba3031602340318c6701c6111c73c86910d363b4439e875111220a3462f8c6b1e5e3d7a46cc0e301fa2e8c62980330316018c0668435087610f42768e790d221a5c7688eb10db222440a2830118be0c1c1dd91cc91a3126424d8c6518c6142493a48cd811a062c144820f1f4e1eac7a890dd060e127462e8c5f18d6230e1e48792829b053462748c1854600bc08d88c10c8e47c43308208918300bc151858b040510963988eb1084a0c1c1938145189d109671a8e3118c615ec21288bf889231a245ec2a9115e03fa45dcf0118d122de0cf85df116714cc2a048af81fa316c4558c69042e08b41118c5718ba3ab462a48ab98ce03f462d8c690c4218ac48748a58afe31a2451c06b01fa0382450c18d050a1cf244fc4490462108c79f807a912302341458734911f08c4634488d87ba4092444c06f1efe01d462a8037036a00fc01a83dd18c101f6211901d0af616046358c5700fa47b2443c0f7087e1d343eb862118d1220e0c3818b0312313c6288501022a053a440c32718ad21ee0ce814e908710fc6308051108521c62c08c68837f007401981c1037e115c2818433019a01fa433c07d04052196078807890c703dc31084b690bf10f4222885e90c3129c6fe485f9caa318a42ec3d507a6318c630885188aa0212424c08d21d9211e62c901118a1211610b8c68908710f40404841804231a241fc0f318a514b62968c590dba1b9c39385fb0b9e1744632883d8a5e397a296c29f06f214b4629818b189e143c7e0901706560e441d148338afe085c36e86e70e4e20f42e785d118ca20cc72f483d9ee620d624e8c6684a318642bf8217050620d4046808b001631646288e5d03ea0de414f82570dce094439385cf0bf520d614187b1188206bc62a8c9318b11f562bf88310fa920ce62981890a5e3142418c001001622ba417cf2d189d20b693b8c588edb0adc6344739a0be316215bc49b00d21114416876d203208b410b822318ba315c62a8ead18a6317c0c682b7203a00346ad42b7905a1db480c822318aa08b462e8c53042e315c7568c5f031a187407b8287056e095c24d80690e723b143b587351ce202342e789dd18b11db63b6822d042e088c62e8c5718aa3ab462983c118bd1db630e80f7088a126c3b6874d096d1db630e857d088a1db433f85cc905b111430e80f709363e64384482b833614040a8481f8936319a40dcfb91033314440bc18918a52056634821113d63152409c50f0865204630b8c66901716141e884a3084d14365438cec8a07140c27c86468a1314242868e7a90131a2c8f2897a8d171a2c4aa480395d22c1a400c37f06c119d633a89a88fff247446c812312291ff63fe8d17090a319a3fec487090231923fdc36504891fde0788f4f0fad1fd625692450b2600cc21d47f3803e10d23f4c1031d691f7e0728ef68fbb12043eb85d10fb71d2c39f84648faf120493447d58522087435447cd91ee240c09188d68f933c5c03b47c19dd612ca3d7c5ff24c51e4675c90e3002210823c0c7811b6237441078c308f031e0410e821117ed) (ReplayFast.packedGroup 6 0x9fc017845d11020b945b38c5f064e23045c3cfcb04052306018859315de1344460811e96cf0b940d686b900620a4c1458c6b18b2164c2ee8b4ba3e22bba440c6b904fe1f6e0178200835b1ae40d68c6b051a316487382930fb506b625781ac90bf0b9408a832710bd06b635c80c1016e09fc018801b004600a4017800f01c2220412a8c5905020a2c62d8c5f11462e8c101857b0b16164c0d68c6918c631547568e8118ba0c1c57883270e5608c408e8c4f000e3c446284881805209fc01186b90062006c01782e71102080c595c58b23ed220600784d509a2150242fc38313ba0df235ccc57051231641418c5b051e317c1488c6b016e09fc080802f001e217c1dc83b504aa0c1c1728c5307760f242ee91fd06561ae4627485f8512316414787db86da317a29fc00f029d0f4e24e8c650ffa14fc2e883d30fb51d26017800f029a12740cd85570af617ac01980651082220462b8297037a165484e8c5918d2023414686170d621cf43b587490bf6173c2e88c65094a40ac23c84cd08fe217c25948819082066c0d4802b001e0a44440808d011e31646328295036e129462a88a31746083c0fa8ea70d223c3a440c29100ca12740cd81a9001e1cd476a81f9061a0c3c62e8c5f053207c2420c18b18a51fd603280671102313a09fc1931da201940cd889118b21a44398813f0012004439e828f050a315c62d87f51746417c2bd85930f1a318a3fac1bd00fa49da39cc19300ca066c4338b070d223b443988eb1028a050427680090022210463587f518c6126c3c688910af61ce2583c19b1493009403b4867832601940cd8001000e000c01e814118aa1b0475d905b0e7615ec3c68c630b2631ac420c49d05261cd227ac21509e91f561128c548ddb318463183d1093601a404b843d0336003c25386ed18d6314c22d806b01fa228c79a8f390532315c62c8c5f0b0a063444e88908ddb129c007829b1146116a2b1c86318d114fe0cd8c650ffa119624c84b0884312b4007829b1082228a165c00f03e30f241db41c1a1c61082024c00f04fe0a1c4518c5a801f07045d1800f087a219a012c45118d1003e0128c5718ce003c0cf8c5f033a313c1878c530332409c3768c63093231941ef849d18d6066c7db86b90d820b2c3a88615097211fc5c38e3d0bfe14fc577400f83e2319c0cd8049001e2922165c0c901b60eec1e082cb18b5003e0128c5700ce319c0cd8465030e0a3c39a8ed5061e07e40078eb488cb022c58341c198ce066c0128c5718d208740e041ed8ea212c20cdc0f518a501262bd86ed18c6009462b80dd01b6066c5d181ed08aa31a4630857f18d62cac3768c6318ce009462b8067030e012493a84650e7a1d24258847f0a7e38f2232c02518ae0a3c0f8c19f18bd0126633802518ae019c0c380db18ca1ff41e984b10e9a1d2c3a4872d0e7e1cf4024846505120a0c62a85cf18b2316c0db8269049d07b63768c6301ba03245c88434833715ec3768c63004a315c0c380dd0336158c21a900307ae3194630808f007e2c94791419b804a315c14781f103da317c3ea819a8ac715ec3768c63004a315c0c380dd01b6114c6348c61043a158c01f8c6b1e462cae046808f18b231942ef8612964b08746344a91887e3e0a376c6ed1493067462746ed98ce126c0128c57030e314c07a819f0332317c6289027051e0c3c37648678192020a3fdc0ed18a51f5674c807a8ac7087414887d48567415c12a41c1804a315c0c3819d033e313c86e8c5e8337066c0cb8b25189d00960ce81c10ac6032400e8e4918a6313c0e087fb18d6158c01282b28ff72e8c0768187106a1fec4338001000600f475a8c55050e0a341598c5b14923162433c1c10ff603b40c3886700ea002482e486780c607040c380ed0ff63c447438c510526065c62f47b588ae1ed403f41c18192036c0e090b90382219c62780c906363174724804f15223152433cb2b10ce0702595c0c901b6080400e81b51c922ca45d1486790ce03240fe813f18d201f462d82231d5e3152433c0c901b6219a0e0cc691746036c114823118aa317430d831b062a07022b1c0db040631a40648563033a067c0e0cc4f0382314a2b1cc691c923a3c02791870ac62422594cc55045231a23fdc19f060e036c100801d0192392415946ed81163ad2159cc6903832e8c07680db038231ac15986ed0452315430d905b25160c1c2bd8c63089206646288f550d82395c39d869700ee001c3c68c668ddb0acc0e08c6b174603b462f80dd01b62ca41838e8118aa00f4936820124ee01d42bd85910b2606a462c86911cf6318c14586ed19de31946fe81990b9e1fec6284b29974603b45948c55007a3c445834b29838231ac5d180ed2516318c224807b0d220664593ceb1164b3d5462842b3838231ac5d180ed18be061c06d8c5b045e0acc1838eb30e4a1c1c7e78eed06c6095c71b8c5906ca2c1a159cba3045e317c1e0828501da186c62a803d0566095c12c8c59037a38d4718824f18c615ec2ef8cef18c907065d180ed03822c1e0cc8c508f571eac284d277011a31620e0cb25030e2e8c04581c118c615f425184490d122c9c11481b518a907060458b2501ba17ac5d18b29006607040da81bd0a12315421d82290b2a1eac73d84a1160e3192594cb25174620d4593c10b0116061c06d86ac964b036c5d180b7051a))) (q (q (ReplayFast.packedGroup 6 0x318a0acc159035a31ac1528c57063e0a8462c81af016e006c065829b18b60cf443881f4867b0854580431f82b206b463582a518ae019c08a8c51054e317c1508c5906ca06bc14d8c5b107e0c7c06f808b016e040401886df1daa3adc3628735048a058424f85cf067917760ac81ad18d60a9462b82a118b206bc14d8c5b107e0a9c62f80df022a314408c8117016e15ec2c48c6318d2085c3a186e503e906b60ac81ad18b60a5414b8c5918ae177436f860f0af61b7440a8b251745183e0ac81ad18b60a5c62b811518a20a6462f829518b20d9408b837d0c1e318c2c289608c1f056408a811701be00c4731843a8bbb04546288159035a316c14c8c5f052a31641b2829718ae06bc18f80df016e04040188eb70d8a09140b085cf0ba20cf6291847d18c906b60ac80df0232045c018802f067a315c0d68c630b2a10ec0a48204835b04546288159067a315c1518c5f053a31641b2883f0bba2e8c08b860f06fa0aa40d68c5d077a0f3451d41ad822a314408b8119016e00bc18d81ad0409183e1178c688bbb05640658f94867b211419e45db8eda319a19ec83500ce20fc18f811518a2022c05b86b10e0e0cf462f8c530e4e1e7219ec83f065b0944634431f822a206213dc83318d10566629815918d620d408a8c5103120cb462b815918d622941968c5700ce0454628808b016e00a4011800f04f6038407186b10ed6030c364833d18ca056463586e7063e317c08080310f5a0c1c1dc836302c2148c23e85cf0bf62044634433d822a045c19e8c631cc61174007827b022a0464459433d82b231ac1968c570b0a202a0acc6e70052008c007827b01c2038c18f8c5f065a315c033811518a2022c08c8117016e00c430785cf0bb6319440b833d0de6191c2ee8f6118b20c1c0a481af1e761b7c76a8eb70e7e1cd412281590fb50cf6007831f067a317a40bc00f022e046418f8c5f0c1e176c632857b0b12202c63145db8bb60cf4323460f8dce00a4011800f04f60384071831f18be0cb462b8119022e02dc0188b210c1e15ec2c4861518c631a44058c6508f211fc9238c67060e126c22284b31e4e07da405c6e70052008c007827b01c2038c18f8c5f065a315c08a8c51016e127c40b808b0f5a0c1c41547db8b9e154c2338aef07aa318a373c02904f60cb4359cc570a231bbc634433d86563d8213dc31f18be0cb462b80cd04f6211462d88151746086462e8f8f07920cf213dc27b06db12ac631427b98ce0cb462b868906da316413d83bf895e31aa13dc1af003609ec2c286e70e760efc1ea84a718c90db608a8c51102e125c18f8c5f065a315c033811518a2022c05b86b10ed612bc6358511094a318c633836d0b9e39c4634436d805e0db412a43bf892e0334211878d077d144608a8c51011602dc24b832d18ae019c2578c6b0e6a3b14066801b18ca12ac6318c670b0a0f547928423077f2e8c21e807e863f0c7c25783bf0d920c7c344811518a20cb462b8119022e00a4017800f0d6615ec2c48c6318d21bbc3a1851118b11d0e0c880b7020200c40d7836510921b740b0849f0dbe148c6328eb708fa173c12246ef801e085c10e8c5b11462e8a288d0b10bba177c32385330a211ace1df86c9063e1a2408a8c5103220cb462b8101006200bc37986b318ca1f6c8588e5318b2148c51246b380620c7c3048c630d120454628808b016e06441968c5700ce045c08c86f30d661d0c1ea861300ce003c2e784670a46144432385dd0ddd144628885408fb7019c2e785df0ddf1bbc62c46f38c121ae640f8c628c13143c57743bf863e1a2408a8c5103220cb462b80670116046408b80b70186319c24d849918c63194287858924e90c7e3448c6b022a31440c8832d18ae019c04580b7077e182439a8ec5063e13b42878c6310164144630843d243a22fc5d1431f865a315c033811518a2022c05b81910c121cd476286b11d2600c47d18c630b0a0c7c62e830913b207e473688450432004c62a8c5b1746108c21e8e42863f4a041968c570b0a019c08a8c51011602dc0c886b11d26046408b801b005e0c1c18f8e4103f21eb43238c59035621148588c5518b615348d090468c13045c08a84a30942318c6328e6324e90efe00783bf0cc2198c0a843bf98d604546288191065a315c033808b0232045c05b8101006200bc3238553216231640d78365077e09142e88c65106a030c36481610a46394a1dfc08b016e04043798eb70d921aac0b084a30942148c6318e5f18c90cb608a8c510116046408b80b70fb60c1c19683270636191c62f8c5d0322182463180690bc22cac2a98c6b10be439c2518c590d121ac43928f57077e314a344c19b18cd18263ed811702320cb4323802f0b1a080a2cac58d0b2a191a0d6cb2b18d6128c2bd808b18d2112440d8688816f09fc01786b9040202dc63581ad0d72003c17288810b16182459591f109aa1502440c6b904fe17860178202816f06b435c827f005e17ac5c386b904fe00bc10081ad051a31642f0829318be17ac05b86b904fe00bc1948597040502de0d686b9110231943608c6b052602dc62f46c1806200bc81785930bb60b945a540b784fe1ae4017820118ce220463284a5035a0a3462c85e10d72030405e80b7020200c418382e5064e0ca48f88647189e10cc26a8141087a38f43608ad708fe473a440c1ad0d72) (ReplayFast.packedGroup 6 0x11f20a1cfe524e2109a061c0b918c6207c0a18c5f005206b462d829d0046003c41f832d01c20564627818f0116055403280b7020200c400d86ab0d8a030c18383b906c60b9c0b0811f0a460c7a061c08b0186315c0ac8c4f031e06b462d883f028e15ec05b88450f59050e0d68c5b0186315c0ac8c4f061e050a0d6c1ad18d6030c62b8159189e063c04580b918c602dc0808029001e0a6c344832d11462e8c6338f510936317475a8307061e230c62f432d835a0efa0a3c159189e030c62b8147061e317c1838c5b053a003c7b0414798b6050c62f81ad18d618ac7af4143853a20fc0d68c6b0186315c0ac8c4f031e022c05c8c6300ca02dc0118029005e003c19686ab0f32051c0a1873f09da31641b184af04aa03842e785df18ca0f5423384618a464712196c0b90d710a7641f81ad18d6030c62b8159189e02e463182a70542317c62c830f103e051a0d6c0b918c60b2c14e80c318ae0564627829918be0c3c34481ac853b1a2405c8c63053a0b2e2ed8c5a853b056462780c318ae06b41868c5d061e317c14e82ca835b02e463184a303590a7605c8c6309460564627818f011602dc08083070d123ad2061c02f01860a7441f8d6318b50a760aa80c3065a00bc230829d05460a5c62c8c5f18b61b1c0a3446181861782196c0b918c605640118029005e003c24b84a318d60a9410480e105ca047c26a831f89a2471215cd1c501c106b60ac8c4f031e022c05b81011d69050e0ac8c4f011601940a1414782b2313c045806506ca050e7e48c52818702e4631881f02b202e40aa8143054a1a242c58c4f031e022c03280b70062006c0118029005e003c0618e5708c2426c27684af0a8213545788200828748cc04d85970c82047a05cc159189e21040a38c5702b2313c0d6830f18be02dc2fd857b01720c7c5d182b9060e003c1868c5d028607c60f88c5a82870564627831f174602e42fd857b016e0404018883f042a0cb425690711cae050c2768433087a20c4354432d907e02e40ac8c4f035a0c3c62f832d18d50ae614c829f18b6316441f82151091051e18f8ba3017217ec0d6830702b2313c032802f0b263b8c93b820118d631a462d8c590546186441f822f18be064c0a39055072e1c1c15c431f8bf615ec0d6830702b2313c0178c530316183c62f830f18ae1774100842b063d183e2ee8159189e314c0c580b90bf6008c014800f085222bc6338c6901c2066c1538299054631ac62d825118ad177600d80808173177405c8c5e8bbb02fc2fd857b035a0c1c0ac8c4f005e0c3c62b859324ee08044c1831f81ee319a05cc0b91746125c0118029001e22bc07082a7063d02e605c8497035a0c1c014802f001e17740658c69045e087462d8f3518ad177610086be8173183c05c80bf092e17ec2bd8159189e02dc080803100f610f421984ed0286395c83885dd18ad183e0398497035a0c1c0ac8c4f0d223a9c6338499093a3194635860f18ae31a4187830d043a1b0462f8c5d118603fa360c5fb0af606b40ac8c4f0046003c18786dd18be40b462c46bf964a315a2fdc031095613f421d41ad895600c40d684f589fa10ca0d6c43d0bf6395c34b8457174613d462b81ad0d7e316a358c6b118c11afe41f88ba8c1f0564017849d18d640bc36082e5107a37f408f41ad805e06b414b860e89eb115c5d185fb1cae1a5c35f8e93087a02dc27a86cb18b602e40d646cb887a02dc59286cb00f113d610a84f50d9700140f945fb82b2313c42085fa84f709ec63545fb82b2313c0808140835b05646278101035a0a6c14b8299052a31ac62b8c5f18b231a42bf8e411d261afc7db41ad82b2313c05b8101004600a400780e11146038c6338ba318a6062c0a08eb51cae000434b8a48828f02340ac8c4f016e04040178193035a316c0a38c57052e17ec75a860f906a31ac2c982028bf70a5c230c02f1645051e2558159189e0c3c0d781ad18b6064c0468065016e04040188029028e1bc43908735048a0e942fc8c6b053610845d1824198d21bbc74d41ad82b2313c0c98101006206b462b830f0956051c39085fa835b12ac0d68c51023604742ca824118ca0234018802f08761b2c27684a108c231ac183902e848306b4628811d023600c401784a50482315c2ca843b09da1b1c230c159189e040484a86bf0e4a17ea120c4a5035a31440ac8c4f032602dc0808031035e0c3c0a386f1048a173c41e41479d763b540a38f591c8106b60ac8c4f03260e5411b810102aa06b40b085230956090462b846118ca397c2e788451a4111860808159189e064c0d68161016e023429184ab0482315c18781af0062183c21d84ed1d9a426c2308ee08c1f15ec72086e30e4617ee7e78c528483023405b8159189e064c032823702aa183c0618e5720aa1dac018802f048231ac365857b0b1a40ac6348c650c3217442fd46cb82b2313c0c980b7020200c4017843b09da3b34363c3070409090615285930481183e0ac8031005e125c307902f0b260b94803843a8c1f125c63584a118ca496c81586431cc506b60ac8c4f0326023403280b70d8e1b2475d80c3035a315c30782a5063d1ac67e68c688c1f125c0ac8c4f006200bc12085dd8b260c7e41a8c6a8483082421d830709da426a0d6c6cb0e4a1bd43638ed5035e0c3c12081f305563d5a0acc031035a31ac2ee81590c12)) (q (ReplayFast.packedGroup 6 0x19c631804918d631a4010800f053a319c632819b093611141ea84231d8a1d34258927b206901fe0248c6b18a60a94936905f23da414c4a18c59003a3154724808d00ce318c0348c6901c603f462d8c6705020964111849b237d019e634804918d6108462d806718aa088c128406780fe31a40248c6b0842316c03380cb20a6315c10b82519156019a0dfc50f189d01fe634804918d6108462d8c670c4220fc010806b002615ec2c98c570506085c03f87050e123b543a881f5035206ac62a804f006a0f5c1ef8c6118ca112c3eb407f809231ac2108c5b18d2164c62b821700ce319c3108c530f3a22f462f4067809231ac2108c5b095a31a40108c5300d6003c070827f054a0a841538c5718b2317c10b81af00ce15ec0fa8ed50e0a23643ce406798a6012463582a718be06341508c59011a108462d8c69054a315c10b806704fe20fc63386210f3a1c143808ed50e7a3cec24c830f18ca313c1ef8608809331a4010806b002601242bd857f0afa315c631905f18b2319c0cd849d0c2e06fc62a804f036a414c01a80cb079e0f5c1ef807f18c2319421e87dc837f31a4024857d18c615fc62b857b04a2032c0df820284a331a4024857b0afa318c6338617093a066c2bf8c5720be31641468021001e01fc21e845518c212dc1e9874f094a1c1c79a8c5b0446096415a407f80fe406c3f940498092319a0b8c2870e6901260248c6318d20adc62d81b30092318c63482b718b6111430b819b08b231841048ec50e9a1bb43eb8c64809312ac634802100d6004c024817118b6085c111822d18ae315462e804f036a00d41eb83e107c649e417c85950c8e0814332925c82e301246348021001e03f479a881518ad01266348021001e012462b817118b603f479a41718092315c0df8c5302e2317c0c683c118ce12746348619055217ac633862910462084744417198d2186415485eb18a60a8c1008c670c52250c18a87f5093a317441183c31d11012663480210092314c0b880bf031a062462f8c51102214b20b8cc6900420124629817118b620fc30c82cb0f3a317c41a82508597019c634802100d6004c38287011daa3f8c0fa90ab18ca06a462a83df009e00d20b8cc6900420124035800f01fa3ce44518c590532317c0b8830f00fa313a0b8c6dd0dc61c8c36f873f01fa004c00782cb06361ea40b883a486371b7436f8eb7035e0e6412285f90d122122165c013001e1b841d0817198a20d8c0b885230a5e3194250885d0f350ae6141849b088a1604431874d1d8a3b547ba429d89520a6c4514295802614fa121c04f0101082624d843f1e5507e624d88430ac507de631876d077d07c662d8621107e12b42528c6b18ca080c0da81bd18aa3164111824280f33e6c03c41a589563f5c01284fd18c210ec93a803f005a319463481a518b608bc31087f6834b003c0ac8f3482c320d46358c67093612646318c650b2613f493a41599f7a416c62a803d18a6319c03180e30196250c0a38c5d044a01d4768820320be234462c8891119a220a0a3c30706360c54627873918bd050e10a883f1e41030e6278193105d02e62a68576816f1fec5d1407d8026003c8564023852e08040118c6304060f442bd8c6918ce066c24d872a80470a5c1008327189e0c5462e83210406198c183857b00de004c9228faf0b2a31ac634807d106a00844088ba3006a08c46338037033611445838f110d321a6c62887830ea2172c259855f08fe008c63087fd094a14c423b402388a6139420840138172318c40f8c530046030c63581470d12004c0ac8c4f016e04040c58eb881871a2400980b918c60564627801b0186316c6338c531f8a39845d140c38172318c0b08c570b0a1a240098159189e02dc42288410285008e009816118ae02e46318159189e02dc344802318d6161435e8c5f05320b2a011c01302c2315c0ac8c4f016e040415382a118be31640c9830f1e81004e3448159189e21040b08c570172318c0d28c5f00260a6414f82a718b63164635808d035e161442290b2802713b40118159189e058462b8013061a317418381a518be02e4631800f10e2030c42281f08187058462b80c318a205646278065016e00bc42487b118b206ac1bc900f20223154823825707763a2c62d40138172318c27681610026315a0d2c0b918c6056462784ed02c2315c1878013834a004c6358147095e21c405b816118ae00a428887ac802706940b08c570172318c0ac8c4f00ca02dc2c280230e6a1eb47628ed5108a07e462d80130356108c62a8c67088e27ac5d14023818631440118029001e023c63284a70a5e0ae20d2c0c318a2003c06f81a5011e31940d6c52f0a8106960d28c5b0196058462b8159189e019405b801b0e6a3b540d68c6b0542316419e8f3a835b02e463180b70b0a21140fb41a582c2315c05c8c6302b2313c03280b705360a546358c590b0a02347488e4082c3058414b8c5b107e056462782a318be064c0d2416198ce1a240618c51023a046c0ac8c4f016e040401781611746314c0c581ad18d62cac0a38209060e3ad20d6c0b918c60564017820118d201f415b8c5a82c305646278c670d1202dc080802f02c2210435641618172318c22380c318a200c4047800118ca01dc253852f08ee1a6c23f81ec828f030c6288031005e02340478c5918ca12a42ef825502d2) (ReplayFast.packedGroup 6 0x403a000c0b7189e019c07180bb0776000434b86d90602314a000c00b00ce038c0248ba300ea030c00080048177002c00480b7189e02ec4208004818702dc061400581b2316c00580b7189e019c07180cd00922e8c031873d0e6a3a1c87786911daa0014276807b03ea10f420f857b0872318a05dc0b7189e019c07180491746023404580bb18b231443e78e9a81b3002c00480b7189e019c07180491746314c0c58f511d36317418383c901b20234045884681b302dc627806718a6062c63380e3019a01245d180630e7a3a1c3488003007e01ec75c8c61088e13b47ef8c628017019c06680cb018a1442004c0b7189e019c07180491746317c0c9800901b2315a004c0b7189e01245d1800b18b6314c0048e8118aa1eac0a1c04917463a04594400b801201245d1800b044208540cd8c55036a315a005c06701c601245d180b7189e317c0c9800b21ba315a005c00900922e8c005803d18aa03de0da806701960802005c0b7189e317c0c980491746018c03380e31d0e002462f80b7189e019c065808d0002002c62c80f718aa06dc0cd81430d223a9c0d7861b18ad06be18781f28337019c0658049174608541008c568287019c071804900ea2e8a07bc009016e313c62f80491746088407b8c57061e203a07bc5090013317c07b8c57028600246308c670026023462c81bd011e319403380c723ce315402480ff00922e8c0a38c5d044a1ef2004c1430012000418380b7189e064c03380e300922e8c633844d20ba01da0a1c0b7189e064c03380e300922e8c031873d0d22319c0a1819b0d62316a0cdc0b7189e064c0248ba300ce038c18380c7018a004c0a18c5b1d7e3174189831d029a315401e8221004a3c8a0a6c1b51119050e0248ba3016e313c183873881ef02dc6278c5f0326019c07180491746036659290dc816f004c782406781ee318c25580b700ce030e4208c4e80cf019c14a407d87ae10ca033c0c318be02dc03e80f718c601c40248ba300ce036462b8215001e050c627818f18a2024c725827a828703dc2828c62818702dc07b8c63032606fa05bcc6700fa03dc631807100ce036462b828300922e8c10a883f0026003c0a68c590286318401f844d01863c8c348808f00163a9c63281f3094a0c1c81680b68287053462c809518ce01f407b8c6300e2019c06c8c57050601245d18215107e018c00783d702861cd40478c65094a40b40708c5f054231ac0cd857b102620c421e8e548337036462b88a50fc9050e0a68c59012a319c07b8c6300e2019c0078143033610d481680e10866317c1508812833703dc1b6414d98ce01f407b8c6300ce036462b828300922e8c10a883f00c6003c04681af1092415439a857b0dea1dac76880c318c20f5c0a19003214a10d46328c6b01be174430e8e89048a17f41dd83991eb6317a0a1c0491746019c06c8c57087a050a061c03f089a219203ecc6700ce036462b8283107e01245d1821500fa030c62f80f718c601c424e849918d6319404b8e4a80fb03dc03e8c6281ef319c03380d918ae0a0c0248ba3042a20fc223849b10e21a1206cc0f701b20a94635806718ce18741548049174631a4314822f08a2295207bc0d9054a31ac0338c670546317c0248ba30026003c3b68c63034a15ec21581ff02a6313c0c980f681b3319c03780670552003c634802101c203640f88c63056e0efa06cc049174631a422880670c4208bc15480d918c6164c214862914a903662bd849700922e8c2288067056e31ac2548c651e4a3b143a6886280cf316c0338c68816f317c187814c80f300fc22687f680cf01245d180790af6019c12880790042003c2bf858118d6318c03fc29b0e0501e60248ba300f201bc3dd8c5680f300840248ba30026003c03c821d045208c462b8c5518ba3cd474081b5063a125c18987fb111a31842558dc318c501e603f8c6b00922e8c00781f700f2315c2cd81f91e72316405b86dd1d4e1a4403d80491746113c7eb8c6080f307dc03f8c6b0042003c79a807918c6026c6338049174611240108013042e315474081b50cc622346308209007e1cec34d886480f3125c009842d18ce01e401b80d903fa1d2203cc0491746319c2288617033601e20fbc049174607dc128cc5720b6315410b8c63034a319a111ce7b0405085e0248ba30c3e319a0fbc07f18d601245d1800f052207e479c8c59016e1b747538691042e318c25181f6842f01245d18a87009201ec5d141f9852201245d184970d120db40fbc4490d0901fe010800f1c99019e0248ba3043a08a462b905b18a9012603f857b042e01241288c5a8093319c10b807f0af6019c631804918d631a4010806b001e126c222862103ee0a9407084a903f231943a683d51139085e03f857b00ce318c0248c6b18d200840358013019603f462d8c670936111410b8c570b2222ac111822d18aa3174027861b036a0c4c01a8b2b111a0f3c1f28c61084631947628886842f019c6318c6918ce03f462d80cd0196008437782b880ff019c6318c69004201fc62b82170196033407e86ef18b60ae4633421798d201fc0248c6b004201ac00782b503ee393462d41f798ae019c634802100d6003c10b80e103ee319a10bcc69042e019c6318581009231ac62982a1054e316462f86dd1cb61e7215ac06718c631a403f8c570b02094446c8c5a84a3))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e1a5867b0696145c33f89c88697144c28b853507220e341c183890a4e237c28b8abd0a26145c59a85171672048c28b87690eba1c54588834b1dbd149e1c8838d0712095c8938b35157a2ce433b8123097e39143b481570ea61d8c293460f934e23c4091893e8c13047c6b3460387320e5c4f8436d8c860db20a1c2d3028517f6849921d092917e62fc8970851f2c5c4fa812315690a2e147828b1b7d17ee83082f28bf324241a48936856718fc32282b28bdf045c44f45ed8c8618fc322905721ce32442cc45e18ca2192c57e43c583120f121dcc653077117760c4925e828b062c0a241eb888a07aa077c0ef1e01176e24e8f468ad319042b445d1893e435a2d7c48115cd04be1e3812e8b27126c548429d812e0a722c5c0e51da5155633085548b0f05d492b4585805a41122b4c4d32311158e175914a8ab70d048e8440b8b7a102a2a4ce55092114fe02c8e76878b039c786418f831e0f12298c52f1ca514b615085df1fd1144631e8e9e8853181421491328a1318ec32181f886df1004246412f86de3bca095c4090a9e15c4320855109d604bc09544a38406416c89f44a1858618aa233c65b222642ec86f82a50c35115637e8266838f07f40e34427884e2d7a21dce55091910b62a58ff288570fc489084279fb21d62212c4c722b23d8a210c12309c50fce4e885af14050f960138f0687a7159c83c8378879f0f3c5cb85f717350f3e2f785f317290f0e5cc8ba10bda2e7a1dfc20b19d10ee62a485f70b0d0e9659b8123140109562a9855704a90e86200857087373f84711413980b613a4732813886f30b4c179436d86660cd4151822286cb0b648c9433d85ae1e52196c49b09650c9e02283f30e5e028218fc1d30ee21c343be8566863b02ec320926e8637019c2cc41f39dea17a20f8c1f303e10c466c58dab061e3492180c343125d0be633b8a7a859719e453e42b5854e067c15a42b989363f1215bc18b03450ad61c58f8c852b190c17282e3231d0a462a286570c7109c616990ea827b131c239813d09d502de2a680bb017240040db805504e202da146c4010af10a262d290ca84f7251c1a1896884bf3ebc219425d803a00bc09a4251805e00cc8c28fef082d091e47589a1024624e2122c12321e109061cb839f165d08a6188868f2219085e16c8d6b22b90856087816c841b014c05741f99f5e10da0fbca590b7e2d520fac2dd0c8d07ce3c0821b0ebd07c63c0875f043208345ff41dd8066093412982a1139505660e8815905e906fe2ad80ba837b00bc00d81e2835f469c2b341a59fda01747c8419b857e18aa0b8c6031f01058632081dd081e15da0acd0790ad1053618981fd23e222320a3cdff1bda0d946b4414383a232aa09fc42b217503de1c383811ed1036606c825b04ba36842438da681b3036412f8de7090e37a206ccd97090e3662007c00f196a329412c8cb0818f18f432283328187036c10140c180de053205fc2d303a648d411d8fc302f20bca05ec2470bd102ee23985e8816f02b40658e69049d019e321863b066101261c582c4807b3b1c1c58ee8804b03cc0b840238d1620241cd839f12ad004e0268fa4801f003c6f5825d1b51003e12f825b1b35002e14b81b520b60b149398ffd00ba2072004c057242900060048307001e315c05b8c4f0002019c0058e8118aa2ba4416400b8092002a004c00f18ae002405b8c4f00922e8c000806701c6004c0128c5b05020a140118c5918be318c63481bd08923c040028b270d2100960078c57000202dc6278067018e03140248ba3002605640128c5f007a3164574828d18aa31ac74081b50b220c84061403d804a317c0078c57001202dc62780491746019c0718013037a00146288f11006e00f462a82691cdd00960338c67001e315c00480b7189e01245d18001018202f4071829310ce31ac03a8691027e4362007c0491746314c00080bd00260a0c147828918b6317c62c800f18a20de4825904702e63e5c62a400f816e313c0078c5d00ce319c00480491746038c7bb8e570d2e009403d400f801e00041478c5f0506316c1e4828918b209ac163400f80922e8c03380e3001e3154787869b0ea2000463380c10c2a3c4c634400f80020a3c62f828318b60f241448c5900ce319c00480b7189e01245d180e30196003c823837918a231a41db8451060e3b6403d400980ce033406580c50d6600040248ba30012317c1428c5b18ce050c0a3888f18b900260248ba301760c5400487d518b9008e000828518be0a0462c828718d60a0c62b80c1017a019c07180cd018a01245d180130b2638d41908329233613b444484250d2100060248001001703fc03340018046000405f80b7189e019c07180cd019603140248ba3106a319c635800b18ae3d4462e88c318be144486e4023800202fc05b8c4f00ce038c06680cb018a01245d1830702c2090462b400b903e318c0248ba3093a31ac2c981a48013019c06581b50406198c06380c500922e8c009831506423174446822b18c2008c62d400180ce031c06280491746004c004800118ae002c05d831506420ca462e822b044a316c62a81b5018705340118c60817701245d18e831651002e05b8c4f108200240008c57001602dc627806701c601245d180631d0e000c01e8eb518aa0c1c07b400b802602340458c5918a206f4002d04b0722) (q (ReplayFast.packedGroup 6 0x39f2267cffd21be01742a58663004245b43de86b903fa188c31586a909a617fc3028ec71fb505363b18669076605343d486650a961c042aa84cf064a191a0a6c6690ec60ecc3d4866500423ff486f854b0b2e166431587010aaa133c76d8e7d029a14f416c8ff90b863aaa380d0df0c563b1c3b38ffd00ba19942a5859700421ef43808fdb0d511eee82f91ed0bc91bc638285708c03180484f4607840647b48b045998cc6181c0ff859882570084378812b0f751f1e1d0863b0c8210047c8828d2232066c3118f0722d212b488147c395de188a247d275091d1ef62b88f7d0ae51eee086813300b21ece01085790ae6103c38247b1848648742bc47ad866a0ccc3d5c6ef24011ea633b879da44e2d723cdc14f0665174e31185d30d511e6633f90f48f2b188c5bc86a88ba717ac2e947918066007c0f14781879618aa16dc2db0f01102e20586770f0329b42d98b8c881719dc16dc5a50b7e29ca125c40b05b6102c125477da4aa179a3b6c0210c4618ac30285c28b2f181421885968ed700842e1927d01c11d8e33b876283ef19dc0fb47678bfe188a3b1c9130b7e26ea3afc4270e0d0eb61d583ad01c11d3e8dc8aa88b0b007c2c247498cee1d0e33f8a4e8e7719dc33f8a4f0b7e2cf22b4c1310ad107de0fb85c90b7a29b229fc53f09d515a60968034863715a494842998cc60a6414d831a8e7319f477c473583fa4642390c10d066917ee25e81230bf6137a30fc4cf0e410e5e9438b2c857719dc57a424185762bb415d824116110aee30f839705762bd2294c23b0a511cbe82b82528e570b0c313428985a20a22125c24b169d14a622f84c102ae1d9c29447278cfe25a2392c76f0f0a46a2375c2d323450dce1b988e08d9703ec05941af813a06ba119c1cf1a8e0aac3bc86eb0465005e00b86ca86ef005c1bb44d3802e134a304c0170c111b1e00b86c68a7f005c29f4319802e0c62095c017025507ce00b81f2852b005c14a4251802e09420a6c01702991c8e00b8d668e43005c8de41f5802e07d210bc017042d05c600b81708013005c0044709802e2232383c01715e11c1600b8f368e07005c91d4701802e421a1b2c01706c90b7600b82dc8d73005c8f542e7802e0b9a31ac0171d2d161600b85848c33005c72545c3802e39ca2d0c0171c9d132e00b8e3a81c3005c0704035802e00d2213c01709950e8e00b8e3286e7048c498437187e225f2188c0b301f6189a179c1d302461da43ac875d0eea1c5417982f50c6a44f2186c5530b410c2667585c30ef10b6e2df85a514a5092e2d98a508177092c31e80ba849711cc2a685e906e649ba05dc017070a3dc42a680b701761034125837109a5099e17482db0265057600b8ef4821704340a740d791fe053a037c3110d7231cc69340179a9e01bc00b80d7070e1f0a06bc0171f8e1faa06ac3ef0a8a109a038c2a9013a099a037d0db0a3e45fa036c51f06c1005e00b833b22fe0e8c28f861880d7042c291815c802f005c30c83a2802f402428f80d701aa0edc038806f00da1f4c00b870506121c0403584491baa34ca035c06f00da01ac603830d17990c2600b807100de01b4035870306160c245e584491a591c161d180d701aa0edc3e980170e0a01bc035885b101a0d240f886e91076076491447058fa619c432d865d0fc6169c38287030f8d1c1603887011c32107c42b421384262fd2381c39500de01b47b286f586160c2469743a38dea0e8a380c06f00da3d94359c6b31bad1bd633b889687470e8c06b80d500e201bc03688930dea470c43e8517110a1c0432d865f076e222c42a841f1baa34cc1848d2c8e030e8c33888928deb147c44943a3912e0cec1d1851f23850e8e33b8892817f1dbc3bc87190dfe1c5405f437b8c8e0dec1d146f38de61bd45c585c116b51bd62da85a916a51bce52b8a6b0b4e29c20f5c1eb189a1f2c716409b8c8618fc322859d232e026a159c5e30bd20a841d1429f853e0aca0f5cdf103d63122378c40921f908ce2d482328ddf15440da85728ddb120c3c546878d0e1eca0bcc6ed02f205dc67b46ed800205d464b46e7891a35b2343c68702f605d463a46e5997605ec6bf45c38dfe09822ddc5bb238e35bc5a885c914d116ee2dd8b6322de29e22ddc5c31ade16ec52b46e38cee2782370c09d0001070686f8416809f013c121400d8f2200340e0452b8a56129c90546df819e0e041da46dd85560ac455545e18c9e1782051c499090612c477580a28d97132c27546c7a2763532360c2a504011afe33b867d16d5134e32384d509a600d2304c6410c11013e0278e490196414c22c8ffd03c90abe53c8a1f055e293235ec4af0a81079678c81b5071a0792148d12905211aee274813680eb161c902807483d338dc0f483308c0712a49274377812a425a0cbc19706ee1062293c6030a4e27e235cc30d0ff11ace1868d348d6301ac0268de08d5b158c51886ab839e074454243cf91de048c49e4319a3d60c6203ac03b01da01d2140c08d05021cd21e1c3cf07851aa6315849101f61a2a0d7c2ab039e06ba347c63f0c861662345c4911a6e1232325c1d10c9616a48b14689a1be1a1613a862a8ca712a484f464b8692435231cd22f1dbd187e15d8b128c3b12a423b46198cf619fc4694149876a0a6459d411f8292047a151c0c705461442301c6bb0a4f180c500839f13d9) (ReplayFast.packedGroup 6 0x1f8e3848304881f103c61984491c21103e227844118690dc64bf837113090ff620783fc8fbb113c2288e128bc7387c70d8449187911c623887dd1c22112c70b44719c321f8c70e41dd83ba11c22acc5590bc51f9661d8e1d088e38623f1c43f1c291f7622284411c251f6e340867b16c91f5694489788efb10d4852900301be1df22f1d1ef0bc511c623885e88f7b332c3de442f885e026a27fc4ff0c8d1f4e2749240852f0a5c84e420f841e2f5a2c0c58117a91ef62a9861e8de71864313461f9b2a187c01a45518062105a186c5ff061911562a88576841f1a1c10784548b0334fc2268d388aff1ef460241eb83d61bca2bec57d0afe1604705457d9b9615f46e942cb859629e23decdcb088e373a3d9c05b02251ea629f89108f3b105c1c691ba826b00c400f81348e7719f433b8aac843308ac11282191b1107ae6ec873a810f021c0f542398c8218f411c4129997604a46bf47018e021e74228844b18551e76618844d1c051db63e58c311c1e111c704476b8cf226ba3a4c67913511cee5ac8b648e4f0fbc8cc8b5e8e471f2c2e447019c1e30bc2278e008de72d5c5b0435786ae420200bd293092610248ea849500aa005c94780ad019a11f473546e3a0421c8c38345438a86445a36fc1c904c90ef61de82608c6718cc270465988be12222f7c4091ff50bb617686310cd90ff61fe82dc899344244b543f9943209f40e78a80879f0f3c4d243758cee2cc214cc2970531092e12586f284a300ac12842b981da0ae20b1c03102c50a7e1ba829e86470c8c2f743bf89920fe2141c283077d08a632c82288cd712bc45b44a3852e128a128c01d04a1181607988a0879319dc1e445c99c06382421f8e0e8887386461d84431c290e8e1f783ed13210b3606886de84ef09dc16641f78cd2066e1c5903c829b00cc1f083a280e319f494680710a3607da09fc4050af101c6038839100e204fc2e4819b029917263028622827f01c42e4812b07120e347838ffd21be0fa40e48aaf0cd204fa2e4c73b033601c222acab118ee214c6a2431b8c9a0c6a038c0710c4612bc7834429a1f223da038ccad00e20e040fb85c92232008433b812b00e2115486f81d71ffa335c214921b0c561e7477e8ea3114619a433f874916820f245888a9904762eac10e8ca6868b0d14527834715e519861a389548b931cec22ac38700e108e68c683a2827f1ecc59a407183ee08e492491191ffa437c1f484070392077c0da813f025601c47428455068e172433b8a848b93172433b8a9e8b931b8c294c2d10575115633b8a8a80e314a42e483470cee01c44f48ac7159a2b44315809d1cce0aa422a875880e3453c38887130dfa1d6c0388a0b1cce283a038c24516d201c431545c9825619dc3358af713e20914559413f8cc204fa294c6770cd6275c518824514bd08e611c86770e9d08e60f081f7025619a429486770cd608e42df8ad9039a0d7428d908b026e33f211cc1e103ee28c4536919f03a61c443ba851b025619a41ae8a31026e33f447685470472421452f4529825619dc51c85bf15fd0c6e327865115f50aee091906483ef1ea40fb85c90e4d07de1c485c9207e172439383870b921c9c09585c903ee1db43808ffd21be072415d866907660dfc31186052446103c294834703be3f840da831b0cee2c4c5038a9b16c22b0c5a6823b02ae1e5a2e4c5c90f791c062a587008b9317243b583890e911f3e1c48798810f021c8668c3f0896311a3e5d1f5185e1124703476b8ed617243a4476b83ee17241c38529a1be1db41bf8ffd0cd20ecc2a587010a26188c30291710f9604ac3b586771462275c5218a7714b62994510852914c11f2e1bf84c71fc24a423e3c05b02691db63b6903f0eda1ef62e482f88edb1db43a485c90e4d1ece55e8245224d1db61c4876c8a530b4429447ad85a217ea3b6c3870ed91e76740927d04011db60fb866907663ff486f854b1cfa1ef435486230eda122c30285391fb51dae33b8a388227044c09a476382320cca3a1c54b21760f5c8b6441b87fa106a380c4090ae11a963348b748b3319a4267c387207904ae09584cf0b8a4a322cbc9130aab19e4487453f8cee244a267c12b05f319f417c44a181b60324164448f891e116a20dc54b081e1d7a095c12b033642321d4c669230104ae09583a9029b19dc3a185b3208104ae3b1812b0c563bf41d482c5029a008414a8ffd0cc6437c2a5840703ae134c28a91c4879319fc8ad910a87530e1c0a6d08d0ec604ac3e38623094205342578efd004203847838fed1dfe39f429f414d894218ac01082950cc6437c214876b0752002c1e5833082571d8c0a6812b0f52133c010841b084e153c35c901e82571d8c77e862b004205342a784cf0d7204ac1c383c882571d8c77e862b004205342a784cf0d7204ac1e4c2c50a2647142638677203e1e72095c62302560f24257862b05863bf42a780211e0e038477f853f8a7211da267c01b081e133c3d943c98a9e198c7fe90df0a96017428981df0dde45b2095c409025615c47fe83c8899f153c01085710c8218ec29f43db889211145e3414d829a1ea431586a50ec5085e311862b0d12085c2548f0704ea3fb210bc2790921053633487630766053410b87a887931544303854d0c76190c3d683390c560f248a68f06842f00847fe90df00ba133c01883db042e))) (q (q (ReplayFast.packedGroup 6 0x46921e4d141021a481a1b5cec30d150d1e20f8dba861b338472a830c868b157c1fc433d8cea19e41e7411f89a2047a184c2d90052033c166879a85e747b482d862685b7036c06e8612818f0ed406342d7872204f2144c26b211909ce0b8862284d70e2c09e423783c20d1a09ec6770cc204f20f9cb3f149e351c54c41658bfe337c1358626815341b42398e690922015c054827904e6189c18e81f302ca05c209ed08d070e0e2409e85bd046e146c9434237827a16fc2db855f0cee275c11b828915c62ab45c282f316ed0a2616d8070846f01c42db834507924a3209ec38707120a2409e867706fe08dc54586eb15d50a2609e86770cd22a1487f837f157208ec51886ab06124554392423785a23c548d18a20827b0e2409e82890e760c7c16b82368513440409ec289027a19dc28985e10cda1e8418f892885af074c63e413d851224ec1a2867721a22acc09e82378f4219b209ec37f15720b5c4f487710e3604f456a81570a260dac56882370982337c19e854515b904f61bf8609027a17fc1f4856515b90a2626c8677051224ec4768b030ca248bc83b42898cee25043b389bf05122552304c53920da1cac313868b08d6170a1e4c4730d510d162af8609071a18bc3048509226a19dc1e4834507020bf41d88023196d18be1c38608817f02fc6754609a11a14241c481e08c0348b443745c586960e4a270c3f109c116e60e782648ac702746c645098a12423216dc76705b5117e04e845f198914261a384dd870e46521b8c3a306e1071e2ab81c6881716e406a43a98cee19d21a3c38908160e1c26e86770752158c0958929063e1e8428487790e2a0d1a2b3c37f163d0d1e1bf83468a1304ac2b3862d0cd90ea61c5813f08160e1c26e86770a1204ac51886ab150a02d41d48ca48a13266c4a08563025624a418f87a10a121de438a82ec8a1315b428483f114bd14268418d4b07e22dcc30487670d49137609f8cd0816b335c05a80b31ff60ee2210cce106fe0c342898e548817102c210813f070e01c433b84dd0b6e16fc3b38a7a89bb1d3c0388ad914da2bfc0e685c5229e2e4c38885ff19be1bf411b91b50c4910861c38421027e19a41ae867714da28c42b18db0898b41e4869442987e215b2205c13f081604fc33b842114da29cc51c8289070e28c2144c563051110861c3813f0cee19a41ae89bb0d5636c21d4c9e9013a2b1a1d2c6cb0c550db633e83ce814703ac05142f990320ea215fc54d0bd2180492842478cee3b5a09fc13f2119083e1d28abe8407037c38b413f871604fa0f7c64106d904fe094813f03de206417c82bf040507be17c83c7048e04a428a82f90d9607bc86f85730af2188c89f907f0c8618ec84783e908b2181c19c8331032a0cec299820e85f318ac123c8190407207410141298716437c0944203a32a0d02094c389048e080c1e588190d96207433b92110251019e2b984a300cd080e1c482030af1083e40c8137041d080e21082031fda091c1bf922510321b2c40e866921fe1cec17c834d0989080e2109185048e07bc15e8203078e019c2b944218796091a107c6771032207410743b98a2647120e3c2e3038d091e1c583891fda20741bf85790ae6335c320863b0e5e003c33b8928841f091c326866d0f421d541074247848e2dc426e8adc841f47e410788f2868f244c4a091ff12cd0d06334867d21fe2dd41e784dc86230e2484641ef995a07bc40c8429062207bc40c85088637206c132431183de0d0440c834711ed07be18d81ef062219dc57b4311a11a0e2418d84d921be44fc10281ef07723fb433b831114be2da45058a9f10462dc21dcc819063644ac0f7d08d07120ee40f790df103a10841f4857889bb18bc88a866c884310843d0866d0c62193415d89ee88431c343aa842109ba273c8e089da877307bc40c8677156507be415882d1fda20644e690df13ca07bc328881d127619b43d2877b077227a2416cfed103220ac47b8819211a1364415913f21be08141c48669062219dc5638a8515ba02740f7835d195120ae40e86770ca219b43d0870d24d623ca411c1ef039a027464d431b827e42341c4831b0c7320642bac429068e14261a6892a86370c6c365908d10322074334835d025304a42bc431ba1be0c6a22ac1cd19450c6e8468819103a19a41ae831b19ae04a218dd08d103219a41ae882306fe207422a8513249615d4102831b024202d42848c21105619b431c87a121ca28ca415ca27142a28b44e68a2b1452027420f8cb8904748742b5924a904319a46b2481f8a1a449a272c4e50a26478a188c0b321460c4240ecfed00e1206e10f82628cc31984489460996e22dbc3048a5e90330e1c84648178cf629f2304cd47153d0abe30482ae902b29143408a5490233a3c40848138a3615aa408ce9d09291b768ef90be8c131b745a286dd0c111c963928cea901f06ec7d8427780aa09da304c2ad152d17be3218608802f17bc00b480d861227da0d7c547039e0aac18481af1629202e314903c9013190c16e840d0aed1ff600e80ac854f0a9c755455d8aba191a3fdcc7b1712000226bc3dd09ad1fe690680ac8fef3aac43d92188feb025c062868a83bb05740ee80348fe71fcc4644475806a11d40f947f38c8248da3f5c23706391df67858bc8888730ec70a844d1c39103e20784428ab3400c3be80330ab1) (ReplayFast.packedGroup 6 0x499205ac37f0cca145427b85350a7a14ec280816f0b861c0c0f780b50bfa0f3432386f316420b8c07f80a703b902de7e390a6816b0b9408f40679f8e04b403390a7016a18ac1618112816b036c2904067825a0cec09880b5078e04b4033833b033a128c1974067825a0cec03340b58a360f3405b80b50de603fc1dc856b1d1e3fea05bc3cd074e498420484dd06d602dc28341319f8e0cec09681310a360f1c3d882cb0f56410a098c3cd0942019e1e6806709463f840dc8336825b04b400785f8825b003c7e389b88227249c4cc81370c1e02cc37088f081b74464200828d074218ac77e86410c7600f48b4848e8187198c7fe90df0e86017493340bf843e16f2052c3fb081a1ae2007c0bf0abe003c0158019098216fc05287e703c502961c0887711aa0e1c44a82cd071a0e643008838801f02fc1c780bf071a036c06180bf0b7e13042af833b0a260e1c493800f03920294089805500ba14d44d389c1092a26641f88e210eee449c59c87470cb1044e33182d903ca3d8c09a9140814b02fc19d84c10b7e0e1c1c08553069e04d42888e3719be40ea007c4c10b7e02fc19d80db0a260e1c4938ff50242044c007805300b614d41e184951382073c4d380a5097e2ce2007c33b0186198c05f82d901b6144c1c0811303d20e1c0074113867602fc06180db0a263fd412e84c10b7e0b641c3892723660e0433185530f7a0d3c35887b300a60f0c09a81cf134e3fe424a8fa913320fc411240db817e0e3c06d40a5814a269a06dc0bf071a0de42df84c1017e036c061866305b2157c19d8927025a0f0c4e081cf134e044c0de920701823c6402a8495133238843bc91270dfe158c4bc4113898216fc05f83c3134e249c0e789c10676198c16c838103d23fd4090831b03fe003c00d805300b61fdc32384bb092a02962708998801f02fc19d8ff5070213042df89270cc61344089810d243203dc7d48e4922ce0f0c0528231001d04b62df83790982249c06d80c30cc602fc16c855f06760e040f4812d039206f4212920701823c6428d8055092a0f0c4e08999026217044c6413199d6449c59c876f035e1e148348b0e825b0b647fa81c70b0a15a206dc5bf017e030c1c387672079030e05f838f067602fc06183870cca0b642af80db02620e340968791101e04d42888e7f1ff104d632082d909f504b62af84c10b7e02fc09683810cca05241e1412d8b5604b2098c5130185036e05f82d901861994289833b0abe0e3409a838102620e1c0a481bd01b6007430383350662052c7b48fa902e2189206dc1e501b5052626085bf124e073c05f82d906763fd412e860702ba0cc40268fa9042504d62df84cf017d04c605f83870b7e13041e140c3817e0e3c1bc85bf098205240618227017e0e342af84c10b7e02fc096833b07020c0c1e181310c1204d412e863d0c0e057400d805b00a612541164131924e0e041e189c1039e0c0c096813110261fe43ca8bff194a2664115809d101904b615782c704c1030e1bc85bf0982089c05f838d098216fc1bc8149017e157c19d838106060f0c09680c304ba18ec3dd815d009a07c20aec4c10b7e249c0e780bf06761344086832f1ed23ea47248212825b13042df80bf06f2052418183c30676204c09681f1098216fc05f83810606204c49383c3039e07ec5ff822b1b523a8c7d48efb2122042c6bb8db3194a357c0d08d28825b04b4098815d0f7607c20a4c379017e0b642df855f06760e04182838d037a40f406d81b505e5036e1e483d301b60522116c9271382352c3bb8747133244e49488b351672449c1f88658844f089c1a3822c87a73aac1e4c337033a0cba1e1c81714990de61c380be868f16a44de42618c16098218dc663079109861e18dfa845b19ec526422794fa16a45cc40bf8b7e13048c08631017e28bc18d83890b521704113822d15062b6c560876706fe24ec56f8ab70a8e098437d86f70ee61e1481b85d907d2117428d848d15950c6e2df9181071202fc18d85bf23020e2c2df84c1145e2a0c0e7855f03c2193218dc5bf23020dfc1c585bf098202fc4f38a83145e0d1c49d8adf0a8e352c3b787790f0a1bfc2ec831b08ba026404e849115890d1e05f86310b7e460428d83470cc610821a3c4c10b7e28bc54181cf0abe2b6c2898acf03c20d1c4c640bf8c6216fc8c084c1017e0e2448881d10b5217041168927137a26343b3837f1382259413086fb0e1e0de428d838b0c1d0c363318cdf1c6e1eba05fc5bf23020e242df91810c62130432881d1017e0c341c5860f07a502fe1c580be861b18c432881d10b7e46041bf85130a3613042df89ad0abe07844c685590cc60c322acc9bd068f15641a340bf924e0dfc05f43d386fe25941e985450ece26f2328c5bf0982244205fc0bf12c9193609b860f1a0518c626085bf214d18be33d892e8c130e3406145e18cf21a0452740c385b20e3c0618305037a481c73f90530666036c0a745bf8cbe44da061c25d01864804390920681870ccc19880c3021516f667d822b177108966d0822b17f5087e10f8225177d086648083f11205084e10c821317e10fe61fc88f503a2245205fc9c1017e23c21dfd15f077d16de066846d0d150dae93083b906d515968a19141065e0a9c34744e1a23e138205fc1d3017d137607091070d1513467d68ff48983137417c43f983a6)) (q (ReplayFast.packedGroup 6 0xe6bc818b09da01e414180e3028a1e3c0c783070006358481483bb19b104b627e82a51b95043e0878d0481df03e46548d79217a341407180c901420a8c0b981770a4608546b040799b9e038c03c8dcb01de32a415480fd1b8235e41578dc9090e01146e88621025a1d343a58ec50e7e1a7c2c982a309da1182157ce8f05510ab62768592855301e46e580ef1af2097e6548c051b9e126c14180e3055a1b5c3a6825f1b9212c41e2847f0906069e6b081a71b990a8e07180c9217a02842e882a284bf126c24384b081df0a0c07c80fb180a37040778dcf00f2372c24d828301c61a6c3a8825f096d0a962768501057234aa12fc0fb1b820a946e740ff872a0f0430283cd10fd026607c8c051b9603ec6e08dcf09360a0c6e88fcd0d361d4443140798506373c7eb84fd1b92374404c8ca901f203ec60286e91b823f34310869900f21e0c6e692750af6172c2e6812b051102660668dd11fae372427e82831b9e038c24380ff1b8203f460282af0456374c04c92751b9a1f5c30a8e3e8457127411540999b92373c24380990506038c2c4825f08ca373212fc4950a5503fe6e78099019a374427e82830552188412f845701fd097e809825f1316163c31442af8e9a0ab61418ed10b150a963108dd081df03bc6e842a39a0a043c6e642839b9e0a0c6e8844b1fae3722141c43d1b9e15fc6e5843f243a3722087c17302ee35840878cc084fb1bbc3604261a2320eca12ec46d092105a60b4847484b31d6c3194241801e252c482824106860e1c4b6425581da3a82129d11922c909461b9897e8483241419f8934847f13a45a4423d8cf224f2118c08d1f1108b67b286f50d6508ae30b84b2844f29bc1138a6723962a0a113ca6b14ce2a9a112c02d085e187a10fc21f070e24c40adc15b001e251a10fc7db001e09ec522421b8a96196c8b6861b01be0a94219911284270d4c04d420585560812105c55319c239548884205839a08fa0ffc92b03f70c0447b41f982ae3b9a0fac1ef0d66086c1188c0683df30a46e3821d1bfd07ae637830b061e32a20ebc2e706f906ee04b862b0c463bf4254908f0ae215cc84f83d900ba09dc23c860304ea1d9c2978535037649d429585391146170c0eb8fe103d20614274903083af1d9c17581f506060bf40eb800f0cce147c01341d79a2235a43b68d7f0d6a30c20ddc623211e12a42b8909f0c5615cc13b83d90c0611e43b381eb1f0a145404b851f20b609d402e852b0a72170c0ed81bb03be0e3c0fa830305fa199c286812b224906ee01781bb03ae45e433341eb8c5615cc04b851b1c8615c43118f4904ea12a429c852f07ca13a42e183b303b607a41fe82fd09ca14343e5812b140907a61c981b906f907965178a7d149a3b9c52041e381da01ea0eed0f706b9076e00786dd23c106ae0d58283041649fa067c34504fa2aec0e68a92814b033c05241c7953a297456441bd836e0e04126904721d106863e1845a82df10041d9415d9caa4724246414d83a60b4c11d9037235e1dbc3bc87190dfe0ef41b3414b893212043d1412d887e0cb201fc03f00ee490c0768d7a819f033c48c82b105562492067c2ad055625da04dc38f0135031e22187dd1872112c619409b85fa05741c0838706be033c32d80c70106347c04081b30196033404d801d0402052c2cd88110c5609548478610818f0bdc1c3835f019e0bfc0a6816f0702196c0968411035e3de402b85492506031c277412d870e0d7c067816f0cb60e1c0d0838102590686255825e829b196c2bc874304a2080415280df1fbe444a0a5c647029a45b2067c2fd019d04d622884451869033e0ae838f026a1ee41c6816f070e0d7c09a80cf0cde0bdc0a581a10d52021c128802710c215720d0c4112026021a0bcc0270f2905be1c38234826b0e3c17e80cf02f204d490e838702ba0944102816f034106be00d85508343240c482890b1212102c4874179826a033c1c3881502ba05e402e879c82f348741c38251040a05be058838d058d05761c3851d06bd04d61c382ff070204d474e80831a3e020406580c900360ebc0b5815d08e204c4293415d8482323c4704135a3a60e1c1c0835f0cde0bdc0fc812d8762008c20740cf819e0bf41c683871fda0342067c38d019e0bf47f640cf819e0e1c1af851d05fa0e1c163860b239248741c082510762094c10280b1026a04b401185e2826b0ec4163860b03d6090450d8db51bde09646fb412d8bc229d2068c6231f1618aa067c2fd0af1031e5eb812d088e08f2052c8fd0d02243a033c13f081215e2007c067019e003c0ae80a501a20b6419d86630612407c1c08135018d034616c806701a6034406780c500520cec84482cd066d0296052815d870e019c7e387bf0fda0d343e2400f80ce003c3f0414b887241246f240678b7e019c1c382f900ce05261c387d480cf019c19d900907124602098c7fb047a10fc096c1791aa605e46428ce4823f0ea430740db8c82076c21340c78546031a05bc7630c8d019e8ca8067014902d6751914d0a81029619d90092301019e1c580b50a2a02d4033812d0676144c05b90df1ffa39f402e84130c56152c20683fb014a1c1c36383c703fa2b9205ac0670cc604b419d90df01863ff47f08295241218d2033c33b025a019c2898137016e02d41bf86651f8e14d408982c30a0e13dc2a682b307ce) (ReplayFast.packedGroup 6 0x5d47818f8706c6373c6df911b096212746e940119b9e004c682804100a63a3c6e78dc9002210fc03d40119b9e37247b586a10d6e3b140098d050082004426d803f024a011403dcdcb001313f400440459ed61a843968ec50d3a121c0448069008a0f442c9820907ea005432b81cb0b460b5474a403f8026341408181051a5635848578195055a372a008cf6b0d421adc0758041007e004409340458936121c21f804480a730147cf8dc900a603bc241807b1b99014e6e78053180901ee042843d08b2301403d8dce810b38ac6e7808500fe3012042c06b00f735e40098d0502f601ea03fc003010901ae747857e8013000c004885100120f5c6e780131a0a301401d80f108a610cc06e84971ba211443e48021000612dc43186171b8201fc6e94065802634140ce81991a5635e46b08175056d00266e780131a0a3724004818700ca301492180f10d2e1b640cc8d791eba3582032c0dd00061ed2004cdc91b9e004c68280031af203d40048c052486010c34b8dcd0db2025c2528e5524ea038428f8dd100ca054469582b702ea00e46b04065853204ac035400988ae395403280091a5501966e48dcf1b9a120424c808f01ea004c682800300ca062c67a8ca901221b9c0b982b71d421b5436d827f0e7e1d4407085af096a12b42f88dd28087490c78b814a807312ac0d64013802603e407f80390086372402d84e907ae1f1c78e92390222152494a854b1b29010e6e7803901f2000c75e8c05013212647158dcc8073028c00180131d7a301407f8ca90072039407c843d08a601dc6e78dd11b921a6c768809f0ea2010c11584b91b82374c30a91d8814703fc65480f900063af460282571b9e028c21e84530fbe121c6e440a38146373407c834b1ca9028e6e7825700063af460280ff195200e402980a281ff000c009820d01f203fc28d851309d210ea07fc0030026459c1c6813681f3000c75e8c051b9603e46e7857f093603c404c8dc909d203fc23f84b1000e1d3207fc0991b9203c400980031fba48e465483d90b16373434d848303d903e66e58dcf0a36004c09b843d00063af4602849b01e23744003874d096e218c30a86171b82374c14d838d05910266009809f24863c5c3d140138026060c6544013802605fc6b040139af20264602803901ca004c6e48173078a1b5c36a838f1da21a7c2c580a1087a11fc09c40998026045c6e440138026039c6bc401382e6000c07c8d2b0132004c91f8dcf1b9610f424d8004813305cc6028d7901320ada07cc10d1e09026604c86d681df162c0728f9c80f703d401c858b0d261a5c34f86d9014240cc1e2847f034d00960018025050a374c30c8dc6800f374420e8c051d8a3b442c5807700f632a400386e903e21e342be829b0079027e001847f090e083465440999da23c246e840798c46009c25790811e0d01ce4ca89990b4a265a035c6e91221014e2288dd0809b043411f404581d61f040504043890e1a843a0874d0f16010c2ed825704b6362c6e98dbf036e14b4150824f1b9a173c573403f890e0c9a004c0031f2a3c12002c48723623daa001c0790506038c0018d7900c600146e48045180a00fc34b86d90346000c8e28009195235e40268d6102ea34140298079022200146e4804501320a0c602803f0d221ca40398dcf018a148c4f18dcd07be0b74099404d800a37241418045180a00fc348872900e601e46e780c9023605b486480ee801300146e48283008a301401f86910e5201cc6bc80791b9e03240bb80091ac2373408d816d0a46278a022c0731af201e406480f9195201140bb817b1ac2341420c804d04cd01160028dc91b9e03e4654807300f2000c6bc80631ed61a7436180450646065c8e28d2b00d63582022cdcf01f232a40028dc91ed61a8c36c80fd1b8201e40018d7900c6038c0224073800a372403c80031af2018c1418dcf01c605cc0398173000a372403c80031af2018c14180e3180a1a5401f407381fa03e46e08ca9090e3dac35186a70db21d442ed8dd3056a01167a28dc6800b01e40018d7900c60a0c6e780e3000a301407e80f900a2370465480891fae11646e58069093601cc08781171a0a06140208045013e1a7407f873d1b8e0a1c15a8dd2822f11642b5410f9af20014602805101f232a403984591fae01e4321863f050637442ce89d107e6280c2d9898b0afa281401390a280e701e4064817302ee05ec6b08d051f7613a409d4063831a062c6e383231a5500260bd810e800b35e408b8d2b031601cc03180791b9e038c7eb8dcb0936097c07d8dc1028a3b441408dbf03860014047808b1b9a358408d8008800b01e40398d791fae372c12f80fb1b82018c08b8d2b0316373c24d80e3028a3b441408dbf0386000c322812d1b8e00946e9829f0cd6046c002414580e60512096c0731af23f5c6e5825f01f637046e7849b00c618143488144822f000c03c811710f503be2918214808b01e4321863f0c8a032c12b825b03c5000e03c8dcf09da04b46e48045180a490c34886970d361cc475886d90ea2164c6e5850f1a56000c0c78dc71ac2064c08d80ef1af108564f18dcc81df3f540a5817321923732022c04509fa372a022c12d1b9203e465480451b9e121c27685930e661cfc34f80ee83c70dec6df4145980a0a0c2c581e3195203ec374412d9b9e3a3c602812d1af1)))) (q (q (ReplayFast.packedGroup 6 0x54a023c05300ae01ac237853108d60e0c1c287f522a6011c1d6406f87060e1429c87f500de03ec2d0406f87060e14346838106fe189c3c9835900de323447c401187f20042035c4730fe60c740df85e702d2059c0b880a709210196248920d0d15018e33d89ba80af0e0c02984731fd609240e2802f13ba11ac04a83810c4614d429c862b0d5e0ddc14e85c301f612547ef859d2322196c1db8153211a0d6c11381f100de28da029c49107060e14345804781f618aa01cc3290445009e16f84cb10110006007833b098200044a985170a3e1474338865b1296251c4a4863b0c92254420f84f307d20fbc2b8894e80031304029833b000223c428b851f0a3a19c432d88e511c2238c32488eb083e009c47483ef09e5009e02984c1000223c419d86710c7615c41f4851f11c2196c475851711ca107c324851d09e6238a000c33b0002018c28b851f0a3a19c432d863b0c92009c4be89971326264401c804707d215c2023c97d083e13cc4c84039932a169c06a402780ae018c19d86710c76196c28e851f0a2e014c013803905a2011c0bc8925134a26ac2fd81c903a615cc4db404780c6009c02980390676147409b86710cb6147c28b876b008e19e44df40478e92185410f841f0b5a0b44091840b0bf634540e491c90cf215e44dd4039928200e411e402780c60cec338865b00a60e1c013879523ad009e19d851f070e19c432d851700a6003c2db8381102210e41d88023004e011c10f406383b60e1c02540018002015e1c6802587120092000c4c10676000449385170a3e1474338865b123e246c48e86491246107c1f584f28003027423f84c100ae19e433d800100c6244447e85170a3a24141c389030f5a23da031c0570cf619e4260833f00c611fc029800f0676145c28f851d0ce2196c120806b070e25cc13d896b00ca475a035c47f127224cc498893d00cb107c1f585b5074a330c8e48cbe80031304029833b0392000419f81cf00ca19c431d806b0ae624da000c1c91222243c47e851d0ce20e941c3863b11ee04dc1fc8573133e0002035c3871ffe25c2032c4c100c7076c1c3893e80af244c1a1833f12820e1c4bd4025801e0092029c38b001e0e3c012404b801e15d449f855b12a5011e3f281351c2e112461c404581ce03a46be40439282145c183862b0cf624bc1bf83c705860f2c49692810a3e020c84088f71f7a0e7c0fa4039801e24ac0fd800f007215d449f4039801e0cec84085170712010c49b803900f1010e49589390abe18ac15e820711ee0fe40f09146807f152c2b88fdf08cd00ee31589eb0ae246741f181a080730dbc200828d1ffa49d48ce4025a2ea07fa00acffd21be119c02e8f6680273f1c32d854b21be004c2338e7d0372140c10d4013a1be3ff42a5840708a6167423386ef235a077a008c921126e0734484400d83222242004c0bf19fa341c1108bc0800f38a466484851c5d000e6bc80030012372c00380531b91001e001800900d5000e0098d050086301401d80ed00ee1a6c3a886910d863ac4768803f001a37340048dcb093e01a40478dcf002232a402b80031a56040c0c581410e7a00940cc819f1ac2371c1ce8f02800700fc0088ca900ae02446e78007007226040048dcb001a373424f83d5002634140218c05007603b403b86910e62108c32b869b0ea23b44034808f00060674012818900c606346b08dc7022a405c30c832b1ba60f742c180350352005408381090ec2130a012c091001a373424f83d50e62108c034808f00061cf413f802501c237042578dd3046217d46df807b0965010e01f800700fd004600980111a0900fe6e48007001a37340048dcb093e004c6828dcf01ea120402184b1180a1d2c34f90bd212632a201cc0091b9600346e680131a0a13b42809259010a34aa003c0131a0a001c6e48047087a00346e680091b960f5424f851f1b9e03d424084b10e9a3b143968dd104120fd42bd855f091a01ca003c43d001a37340048dcb07aa127c03480131a0a000c22c8dcf180a374407a803b00ee008400386910dae1cc4211857d0c32371c0c688911b7e01941bb400d802634146bc800d195200460bd8010801b00346e58d791b9e03d40098d051c5613f401c843d08ae358460285dd0a4600fa01cc4fd033200e2006cd791b9e004c682800d1ac2022c0c48175013201142538097000609fc070819f1b8e0a4c14582851ba637042ef826d0ffa093a022c0131a0a35e40068d6102ea062404584a70096373c0228097000602ac1c2809904fe03840cf8dc705260a2c6e985df1c71026624d806901ea3a82006c181094e000c04b819901c209fc2978dcf008a372421f849b1af203d49298d2b03163cf4006404b894e373c6bc80451b92004c682804b09da13f42808dcb1a56126c21f8f83010b3964909404b9b9e35e40098d05010a012c6e58e3d1caa426429184571ac21774602404b813230146b68391009502666e780451b92490c34b86d9093601a46bc80f5012e004c682800300ca038413f8099035a358204cc08b031205d412a4085808a372421e843f1caa372a03dc47f2099014e2208dd0808b004c6828045195200440bd8d78808b015c001848b015e0e4482c404183a6287201fc4ab07be11f42e78e3d08fe004c6828e55087a15040328199033e1b5436986db1ac235e46e386c50ea2) (q (ReplayFast.packedGroup 6 0x1ce3d4800100da0194484806f0432240c271875d0e2a01ac01b907711f23f1c1ff406f8a3a1ea2036c3ff122614fc488838911ea01b47e388f880db0dfc47d839f0716235c035803700ca24240e98001228a00f41b4870b121a05540ab8719120e1fac678404380864202035c38707fd019648980130aa9017628b890480af000401e405386920812028c0eb206501262ab873480870d4c28f85170135005610d922b0a9e005201fc3f71ff900f616981d31dba1c4438587870e3241ac339921e800f346c6648d871a82001c7e9400581d6001201dcff3027d00de942894121c224fc021892b1f8e18ba013c5ff0415004e00980270c56012486f854b1ffa1a2422980370c7a191426a859d018203140054037807e00dc00980270a3e01243448ffd07ee019486f862b13d6017489a854b0a6e000429c8051246e14cc38385c31f7204bc74083c306be07bc4a9805303d5009e009803700ae014403280270062007c2a79291241e0e041c18e7c804f004c01b80570a6e14d4219806b0a7248dc01f80271dfa18ac78385c31146437c7fe805d007600040ee803c80a34474028406b80d61a24024406b806e004c02b804921be407c17d81b88093004c013804880cb009c1c8838b071e019403583b30a2e030c068406b80da01ac032802707160e44311862b052a407c7c5406d80d60194009838f004e00dc0b1838b07220e1431e86410c8a133402b851f0ae615c431580c11f523a8c8bc406b8026024c04881e70309019600980270a6e18ac783806521be3ff491b8e811fae18f485d4065806e004c1c8838f004e14dc9118539070a0e2c1d8803f0c463bf43158f071146437c7fe827d03923f5c85d82390cb614cc1ad8803230205540f781e480af131c7fb4051806e009c8c5403f804e004c01f8ffd009314dc783403f806e04fc3428819006e04fc02e801303be00ac31585390a6e170c846403b8a2e00dc840865b0a3a1d0c7d58313002900e64b5867b1351008640c81488033485c2b940138042006401d8013004e03743448f068027008400980b50c55004e3118021007212bc35e8199004e0b6c01b91c5071602cc01f8037070e004c089403f8c56437c7fe805d0a360e1c0d9854f079610cc0098fe1000204cc3b6850d140900e60108019211a00ec06e8199033e06741c3837f006e04fc013803900e23c1c315854b1ffa0f2c7eb805d0cee077c0da8735045a20840a38aea807747142d04021804e0d2c010853b1e0d00867fe90df006e1454289805d0a96104c7fb91851cfa0d3c112401990b20d2c013803708f6216428b851500320ecc048802080330ecc1c48091003200ac1c381df025222c445488c7104e21344038455107100de8368027006e145c28f862300f218ac9158efd042612bc33784330c2642ec86f8ffd007e0c4c13a8fe1018100de01b83b302de098428a803b051900de01b828d21be009c024920d042e02b40329167003e129c949920308f9012601b828d092a1024013920308d100de8368027252e124424a846907b2218429884a70ade017429c80370c56168478382750b863da43838393211a200c1818c8f2249008644d80211072201c46388a908be22c201ec76d1659009e315854d00a21fbc0138279007a03ec0248577081a02b2013c62b0a9a1fbc013806b058a0f2c02b406b842e014202bc05104ba3dc42a687ef004e038429e849508120e8403c8520804f01442488473092a471431582c3058201441fd840d0a9a0e847b8851700ae0ecc01382e70725014e4cc8ccf11e10146315854d1ee2014c03580510c46146c7f6857107ee101c0dd865304ee14bc1e3851f04ea076c2958793056a0c641cd881e80a3014402983c7037501460d2805100a639542a68f711fda15c40dd911d0efe09dc7218c9324a20afc09784c70f260ad400783190fa61db428688e080d7014c0dd83870c460e0415340538a9a17a47f68269037a3bfa028c54d00a2014c03585351ee201b406680dd04e501b688e847680d702f477f405789ee13fa029c54d0ae215342b985350a9a1fbc13782be80a30e047f681d91fe215347b88365070e0ec40dd4037870600dc1c2838103c202ec73e86a90a620e0c01b838507020784354929906fe02ec73e85350a6e14e42198861037200e478381e9203e46da01cc1b71fd500de01b80bb006e0e1486f838300ca00dc86f846b1e0d00de02b806b00a611bc2988861006e01441709153075600e4595862280a32184862862b052e1644311404d94fe288c50b81d3146900de1c1803707020dfc067867b008f1ab45368aa9039a2b6201bc05700d6014c1c0846f0a620dfc430846b07060e143fa83630a4611fc0238051001e0b848a983ad01c6125431586231e0e03f42c49191006e15940268074806f0c1c18b806d0d761a1c03785ef00ee00dc0398bb919ce274c66640759aea356464f8cfd031233d2028c0470a72015c035805308de14c41bf8383070a1fd41b1852308fe1254311879303ae00dc201805b00a2168434380e300de01dc0398d0119f201d45dc40779aba35545ec807588a208744e84073820a057c36486a30142326c6438ba9043a01d2037cd031aee357c65285871e9a42f2023c53900ae01ac029846f0a620e0c023806f00ee189c07d8fb5003601ca03bc37f0f260df417480738a6a) (ReplayFast.packedGroup 6 0xe24007812b001a19dc336864f154201d40e98096801b004c668400b8cc619c404790df0a96006c8c8804f0032003c70480490016003422d4019803600647f6401b88a63ff2006c00f009e30c4707800d1c1a12a4129400d81e2126c28a8069087a15ec00790f307aa1ccc39b8ec50e7e1a7c72b801b05c20a542f68321012637b46ff800d1ad1006e202800f0a96198c80f801b0c6a135c04885231976118c376809d00a1006e00783070202046408e8d311d5235a200cc54b009244643318f711f22006401f82950c6a134c05b8c930109002e2a58d8f08a615c2003c007070e46b41cb40078016007c00380868017002c1a9801f000e0e1c84980830366090c1c780810ad6032c0648381003a006c1da838d102205ac1268509026227dc4ef8a0913aa284c4ff839901b20aac659400b803e003c003872304863fd42b5800a803f007c90e800b800e003c3b6400780560084003921d07020f5c6fc82d9070e002c01482cd0e1200d402d87e3062a0e347d480728053001c1eb838705b237e41c08021005600a40178095086900a61eb8f6c80170f5c1c08df905b20e1c014801b005a01f48e4916b019a080c19c83330b1a0d4c3af841703823714005880a805b0e041eb8df905b20e1c016802f81be080c21884f0805b0f5c8bb84350a96144c0d7402b800e0f5c6fc82d9005647ec016850b069d00ae320800707020f5c6fc82d9070e141403e91c922d600b4101859523ba0d4c311903c8043001c1eb801d005600bc01085570e0a10dc80184351bb60e3c066834b0d15008601783d71bf20b64010802d0a16191a016c07d01ba053a010c02107020f5c6fc82d9070e080c00f833280430f5c6fc82d9086a07f419a801f86a60082003c007006600c416c802d07c2007c37183e30d8e404a003c381000e0e1c10184f4800f026c21980dd00ee0d4c6fc8521000e035c08590fa800f01dc1a9809b0a4210cc24b80cd01a6395468f843722d637e416c8387060e0ce42ca81fd018e109c273838d02c2453431485bb0b02017c02a80890326011400380a505261fa4684405f884e0e3c02f848d0165026e6fc82d90a0a13e419c8095086a037c111409585b21414281858d2499023e095804a80ef37e40478083019a10d421980f705b23fe403b8330811f003c380408d8cf226d2030c67b136900160458a62800700140418d7f01fa37d406680cb212632ec04082430ad6347c00e801f1b623444276843500c215ec35081ab1d76000c90982011a620c9403bc50b0b29001670790931976382424d856b243a344470185c90dca001202bd105027d012e944897900ee023449389c9009626e400989c48097012c4e0814900ae00da046d289071225e2025c9c9138a05249448979002626e43b389bd006e017402581d101161de438a8edd00ed022e2d49122808b02540228c988113022433f80a10146023c044808b011a027c0078677109e20a4009809b03a21e5c1bf8878813f004c044809f011d028604486770141028e1c3808e814319f4467409b8136022204fc26b013719dc45c40998cd2004c570408f811219dc44c4089811e02243e8408f8cf61fc2044c08f0a3a1f641c3808907161eda044c0890d9a1c3c3ab80370246137c31b800105dd0226045808902fa00da047c38b100a026c46280a1116a004c4658389106e023c456809f01160224046817d0d9e1bf43c385d704c5023e1c58805071220dc04d88c5014222d4045808f011202341c3837f109621d491a871d0dfa1d143c3809904ca150c2ec40a1813623140508389106d02867f387890dfe2094044808d0b71026e04d809f870e212a04dc38b100a0e2441b808b011202341bf887521521c7438f86fd0e8a1b447e1817d116a22b404c86df017102661f4808f011202347e188b50912102445340978256003c33682ed0c5a41ea04ac0ed01e6309a042c5e50c3a17a203fc211177501ee138806c80f313148cf407786fe01b203ac38715a101ce058805c80db01b403989570cf6259a039c05d0a3e01d44af807712c216a40138387006e01cc0e8895b0e4e145c4ae407780ea257c1ab851f006e01cc013851703a2256c2e0872712b901d600989630cf2259a039c51d00db259433b8966804b009400082eb004e147448e83ef00ba0fe42e082f104e21ffc1c28916804b0bac012851d072201742af8027071201b420883a303a2170431582751b6d01be264867b0ce901b602e85c10706074403682d3195601bc47189a312d602a44d481f9133901be0e883ef04e101b64ad88dd07de01ae09181d105ea056412c8712804f263c33d8969004e0e2448d402780da263c33d8969070e00dc4c29287131a074c28b9287131a14740358989250e2634036898f0cf2262c0138987130219ec4b48387006e01bc4a382d1071626144bf8251097a0a42037c98f0cf625a49438fc7131901b600991d280d7474c03585eb22fa263c2fb8987210218941e581b080d7263c0d88389002626142a3805d123608d41c3803702b617541bf895880cb074491e405d8f520174035859700ca2424036890100de240c25e842b20fa15144868767121501ae48987a900e601ac03a851d0f9901d603a89050caa1ea4036890100d600dc0328909000214741c2890311f6448425e82d30ea61d7434187150ac23b7203ac5170f51))) (q (q (ReplayFast.packedGroup 6 0x4201ec03d00661d22017c03b070e00cc017403d8712002433c89290006004402e8679067600ec0e682f50e261d6c26f84bd0a2e26ba008c0030a3e000c84080030ce219741c583870066002400081370021009e68f80271a2a007468940278036009c68c403b870e00da003c07f000d003e0078021079e004c8454023870e00d41c08022806b46b4001402d8a2e000a015c00105e9004668880111a164724686802d1a1d004600e8d0e8013002428f838b00660e1c08f400987120e2c01983870f9a00d4009908b0042047c28b80010022078400485fd0f0242046d78bf702ba00ac6d64009a11610440048db6806b00cc1c3838b067900ce28e8002806319ec4df4027887e009a016c445004d00ae22380268053113401340218b82009a00ec44b004d006e22080268033113c013400f8b8e009a006c0010285002e00082288013157c1b840079772087467c40038096003c00d8007002600d400140078012000e00188190016001c896400b903219f404c8007903214fc00581e1000e00640e688190002000c334813721160bd467e871506ba1e9c006401980160062003c00b000e00660018e74800f206400581e10a3600843d0870d0cd2001c12580030a7e00040e691ff1b6220044af400b8cfa14fc00e81cd0016004c0148001001a1e843868edd23b5002e0098030800f001c3b3800b00061ce2005c029001600ac00c812b0002144c01640318cd20dfc81e402b8b3200663b38006802f00040368edd006d001e007801303ee0c4400c800f0056019c28d8409002e124c00380591fc21bc2015c00f002601c40008669207a0e1c1a0401d80261cea00cc3110031006e00981f68033003c00981f70cee003c09f81c9002619a4014800d0f4219f435f873b173a40f437c8a11013a099411d8566801f19dc00189ba8013000c3e74005971e2aa458e8b3d00a62b62001c0190006003c16b400380320b5c0018509001a1e843b8812b001207242b6800507da146c01340098006006433f838906e9001600c82d7006219a459a812b001a1e843b88005039200c4214867f00060dd2002c509000700641c1800300360bac00c83910cfe0e242e2896c800719dc00c800304ae19fc1c48e4680070a2400687a10eaa00140138b5f0c9e006c38687710f3e04ac00c82d31dbe0484001854720ce19fc34183e9097613ac1c4896a8007000c00c867f071225d2001c669000600c481e4003806200640018391000a009c00d82eb003204dc1c181650bfa00f42e2815d0039000e00d82eb0cd200c41b08005051204ac00c834b00660efc0048003004d002621b8e5519c1001600c839100360a2400687a10e1a006400280091dbe19f433b8383163d002628d800500360bac1b640058056146c00d82eb026e0a2400687a10eaa1c3409580190cd20e0c0548389000a0d8434288110076125413c803d1dbe1da40048a3c807b0bac037403b85d604dc1f480650f9a3442015c51b00360a2400687a10ee204ac00c83830076419c1f4802a80770bac3868ee50b3e3b7c0e88a3e8037006c1c68018806b19a41c4903c80670e4400c403187120062015c49504f218aa00dc019071242da00cc677003609ac00687a10e1a003c2af801906fe2a3c01580471dba2a12015c3870035006600d8387003609ac00c812b001e00343d0831f00561be43b8855f008e08dc49d900b0ada2b741f484952306337a00cc01b04d600343d087710256157c6758387003100ae39d801b04d604ac007800d0f420c7c334867d070e2b8200dc02b071e0a24095800f003642dc18f82468037157c3d0800d003500ae09e800d0f421dc4095802b0cfe19dc54c8b431a96293a015c13d001a1e843b8867f20721d9c33b81f2804300340154007800e0082017c041038d00b6334819b068100a601484d8805700ac01481f68057006c09f881d005218e4010866900564a4c216812122f619b43d0870d0cee19f487f9077160900ae00d881d005218e401083408053004c00d40218cee006c1c38013168d006e14487990cee09ac4dd400580c225bc1c580050035007e1f78026800b008400f800480433f1c014400587120dfc0468b83163600140098b7e800b00ac4de8aa300422b4c014800f03a63b743888775000900ae0468b83154600845698029001e0dfc4da8b1b00262dfc186803d170100a600f804b004200dc04685170a3a147c013802915f228345b68b7d05a2000400982bb07de2dea014c08d0a3e00a4473894d13660b4400985fb1362074c01240298a3a2672010c3870037006c4da401f8cee26d200ec77d07b6433a001c0030ed9006e33d896e803319dc023400b803a0e0c005801900360bac1c880c2803744c400d800b001e00343d0870d1dba0bac17a867d00260a3a00dc01900160bac061800b001e00343d0870d0a9600ec0e48edd003600343d087651ee2124c435887310da1494434401b8a9600ec0ea81c9001600343d0870d01b6152c331800f0836006c323401d8032002c17580c2803719141678c7109d5006628d800b0a96015c33f801906fe0e1400687a10e1a072400782f505d619dc1074019801e00343d0870d03923b74036400b8032004c003800b06a240e200cc0132201003684686770cfa271c1c48013001a04ac33b85130a2a001c02381e1071604dc33a8d02801b) (ReplayFast.packedGroup 5 0x54000401b8cf6000200cc03316e5005e0198b6e802300cc58c40098066001c01b80110012048c00f805100b6074c0124015802e00c2008c4150001001e0318001806600dc0248045005201740e8801500a21d9c0008007003e0084030803b0a8e003481b801b0ede1e141c185d2800f00cc02480110096001c25e84df00561d72000c00f006601141c2803700ba0744024801f00420e4402f80010031005602280270066005c01b804500ba07440248385002a01643888775001e007c010908307220072013c00f004d00a6007805100660114024801f006e00b40148257004900b60198045070a012400f8037005a012c733875d0e2a01040268065008d01060198049003e00b40258e670eb21dd401b805d03a200842144029806600dc0248055000e016a013c0330092007c00b80370052013c0108060802f005c0138051002626ea013c67b00ae011400bc043002e00dc033805d221e00f4325838500d9005e020838500d200dc02e81d1002e19ec3889151004d01a61c88041806e019c091867b0081019e01b805d011600dc02e81d10ef200ae38a802a80cb074402c400b8b52151400540538066014a021c033001100fe33d85f3225e00fa000c00100850186000806a80bf0004138405b800243c202cc0011db9015e009805080870e140e9807a8007010c0014025804a000a003c0070991015600380ce80a7001c5994051800e475a027c00713f501360038b0a8097001c4b64049800e25aa023c007148d011600389708083001c46f403f800e25da01ec00712f500ee00389fc8073001c4b9402f800e2512014c0071495009e0038918803b001c54a401b800e27ca00cc007151900560038b0c802314640014005800e00144bd8037125201b40a689c2801f147c00140098072001e001851f07120e2c01e80070026002402088ef0006017401e801106aa0cec01d82bb048a0b440e68a8880130e1c019838b007a001c00983cf026e002401480191a310026001838700660e2c01e8011000e004c1e78009026e0d5428b8027008a2f2473e8015003610dc5e2400987d2001c0e48578800f017401e803b000e07440e6803f1549001e003838703c200cc1c5813700ba0024007801d1a0100261c381e100660e2c09b80091a05001e001838700220784019838b026e0d5419d803b005e011c74785b1000e340c46d908b00f21ffa003c003008a00441c38033071604dc02e8355001e001c1178ee319f5011e1c38033071604dc02e8cff001e36da022c38700660e2c09b805d1772003c5ff402f80060e2c0088355067600ec1c3804d005e14a43064041807a00cc4d2403f8f02)) (q (ReplayFast.packedGroup 2 0x174022803900da00f4002802e8013008c0004007800e000e0018000800f00c4028805d002619ec4dd8001006a2554119838d1251001601f800a8003015c003800107220022000c0010cf6005402880090ece0e14006801f000a0172006c053002a002401b87670036005c02e8019004200341c28010802b) (ReplayFast.packedGroup 0 0x1e001c0288001070200d400980030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26305 : (runProg 6 (evenMask 217) (s26305,get4 s26305 0) p26305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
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
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s26305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4100,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z4990 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1750,Z6806,Z1750,Z1750⟩,⟨Z2854,(R Z7743 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4424,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5195,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z6925,Z1925,Z1925⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z387,(R (R (R Z4757 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1328,(R Z5502 u127 127),Z1328,Z1328⟩,⟨(R u111 (R u108 Z2222 108) 111),(R Z7090 u104 104),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,Z3545⟩,⟨⟨(R u94 Z686 94),(R (R Z4840 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5833,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2623,(R (R Z7469 u80 80) u104 104),Z2623,Z2623⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4177 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R Z5072 u84 84) u127 127),Z982,Z982⟩,⟨Z1787,Z6829,Z1787,Z1787⟩,⟨Z2897,Z7797,Z2897,Z2897⟩⟩,⟨⟨Z269,Z4504,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5284 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z6950,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375⟩,⟨⟨Z440,(R (R Z4778 u12 12) u76 76),Z440,Z440⟩,⟨Z1378,(R Z5586 u127 127),Z1378,Z1378⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7202,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3609⟩,⟨⟨(R Z779 u12 12),(R (R Z4863 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1574,(R Z5872 u127 127),Z1574,Z1574⟩,⟨Z2665,Z7514,Z2665,Z2665⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4284,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨Z1821,(R Z6858 u104 104),Z1821,Z1821⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),Z4704,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,Z5361,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z7017 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1398,Z5648,Z1398,Z1398⟩,⟨(R (R u111 Z2453 111) u127 127),(R Z7292 u116 116),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3665⟩,⟨⟨(R u65 Z853 65),(R (R Z4899 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z6738,Z1614,Z1614⟩,⟨Z2682,Z7578,Z2682,Z2682⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4356,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5164 u84 84) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1885,Z6893,Z1885,Z1885⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4739 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z5415,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7061,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z625,(R (R Z4821 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5704 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2564,Z7322,Z2564,Z2564⟩,Z3722⟩,⟨⟨(R Z912 u84 84),(R Z4936 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1700 65),Z6772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z7622,Z2764,Z2764⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4124 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5010,Z969,Z969⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,⟨Z2863,(R Z7752 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4448,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5219,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6933 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3322⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1346,Z5509,Z1346,Z1346⟩,⟨(R u111 Z2226 111),(R Z7126 u116 116),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3551⟩,⟨⟨(R u7 Z707 7),(R (R Z4845 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5854,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2651,Z7490,Z2651,Z2651⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4187 u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z5077 u84 84),Z986,Z986⟩,⟨Z1797,Z6839,Z1797,Z1797⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7817 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z289,Z4548,Z289,Z289⟩,⟨Z1182,(R Z5302 u127 127),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6961,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1385,Z5592,Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7213 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z811,(R (R (R Z4867 u12 12) u76 76) u127 127),Z811,Z811⟩,⟨Z1585,Z6717,Z1585,Z1585⟩,⟨Z2670,(R Z7520 u116 116),Z2670,Z2670⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R Z5121 u84 84),Z1060,Z1060⟩,⟨Z1828,(R Z6867 u116 116),Z1828,Z1828⟩,Z3018⟩,⟨⟨(R u71 Z320 71),(R Z4720 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),Z5376,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R Z7036 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨Z535,(R (R Z4803 u12 12) u76 76),Z535,Z535⟩,⟨Z1405,(R Z5652 u127 127),Z1405,Z1405⟩,⟨(R u57 Z2518 57),(R Z7297 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨Z864,(R (R (R Z4903 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨Z1637,(R Z6746 u116 116),Z1637,Z1637⟩,⟨Z2686,Z7589,Z2686,Z2686⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5180 u84 84),Z1103,Z1103⟩,⟨Z1898,(R Z6899 u116 116),Z1898,Z1898⟩,Z3071⟩,⟨⟨(R u7 Z337 7),(R (R Z4745 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2177 108),(R Z7069 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3508⟩,⟨⟨Z644,(R (R Z4826 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5716 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),(R Z7360 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3739⟩,⟨⟨(R Z916 u84 84),(R Z4951 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1712,(R Z6782 u80 80),Z1712,Z1712⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7638 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4132 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,(R Z5055 u127 127),Z974,Z974⟩,⟨Z1759,Z6817,Z1759,Z1759⟩,⟨(R Z2876 u127 127),Z7769,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4460,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z6938 u80 80),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R Z5520 u127 127),Z1363,Z1363⟩,⟨(R u111 Z2234 111),(R Z7135 u116 116),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3568⟩,⟨⟨(R u7 Z719 7),(R (R Z4849 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5860,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2657,(R Z7499 u116 116),Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R (R Z5087 u84 84) u127 127),Z990,Z990⟩,⟨Z1808,(R Z6846 u116 116),Z1808,Z1808⟩,(R u57 Z2941 57)⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R Z2052 u48 48),(R Z6980 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3388⟩,⟨⟨Z486,(R (R Z4787 u12 12) u76 76),Z486,Z486⟩,⟨Z1389,(R Z5607 u127 127),Z1389,Z1389⟩,⟨Z2339,(R Z7255 u116 116),Z2339,Z2339⟩,Z3642⟩,⟨⟨(R u1 Z825 1),(R (R Z4877 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1601 u127 127),Z6724,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2674,(R Z7529 u116 116),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4312 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,(R Z5132 u84 84),Z1073,Z1073⟩,⟨Z1837,Z6885,Z1837,Z1837⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z325 71),(R Z4728 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5389 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z7048 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456⟩,⟨⟨(R Z544 u76 76),(R (R Z4808 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1421,Z5695,Z1421,Z1421⟩,⟨(R u121 Z2542 121),(R Z7301 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z879,(R Z4909 u84 84),Z879,Z879⟩,⟨(R u1 Z1663 1),Z6758,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7595 u116 116),Z2735,Z2735⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4404,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5185 u84 84),Z1108,Z1108⟩,⟨Z1903,Z6905,Z1903,Z1903⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z4749 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u58 58),Z5441,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2209,(R Z7074 u80 80),Z2209,Z2209⟩,Z3521⟩,⟨⟨Z651,(R (R Z4832 u12 12) u76 76),Z651,Z651⟩,⟨(R u94 Z1478 94),(R Z5782 u127 127),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7381 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3776⟩,⟨⟨Z935,(R Z4965 u127 127),Z935,Z935⟩,⟨Z1729,Z6793,Z1729,Z1729⟩,⟨Z2829,(R Z7668 u104 104),Z2829,Z2829⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z5060 u84 84),Z978,Z978⟩,⟨Z1763,Z6821,Z1763,Z1763⟩,⟨Z2885,(R Z7780 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z247,(R Z4467 u127 127),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5246 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R (R Z6944 u80 80) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R (R Z4771 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5550 u127 127),Z1374,Z1374⟩,⟨(R u108 Z2276 108),(R (R Z7165 u104 104) u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3589⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4857 u12 12) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1557,(R Z5868 u127 127),Z1557,Z1557⟩,⟨(R Z2661 u116 116),(R Z7507 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,(R (R Z5101 u84 84) u127 127),Z1030,Z1030⟩,⟨Z1816,(R Z6851 u104 104),Z1816,Z1816⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z306 7),(R Z4691 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1207,(R Z5339 u127 127),Z1207,Z1207⟩,⟨(R Z2056 u48 48),Z6994,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3422⟩,⟨⟨(R Z490 u76 76),(R (R Z4794 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7270 u116 116),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R Z4892 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u127 127),Z6734,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2678,(R Z7547 u104 104),Z2678,Z2678⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5137 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u108 Z1859 108),Z6889,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4734 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R Z5407 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z7057,Z2136,Z2136⟩,Z3472⟩,⟨⟨Z615,(R (R Z4814 u12 12) u76 76),Z615,Z615⟩,⟨(R (R Z1441 u76 76) u84 84),Z5699,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u121 Z2550 121),Z7310,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨Z908,Z4921,Z908,Z908⟩,⟨(R u65 Z1692 65),Z6765,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7605,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4419 u127 127),Z164,Z164⟩,⟨(R u94 Z1116 94),(R Z5190 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1920,Z6920,Z1920,Z1920⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,Z5473,Z1316,Z1316⟩,⟨(R u108 Z2217 108),Z7082,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3528⟩,⟨⟨Z657,(R (R Z4836 u12 12) u76 76),Z657,Z657⟩,⟨Z1487,(R Z5788 u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7413 u80 80),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3783⟩,⟨⟨Z943,(R Z4978 u127 127),Z943,Z943⟩,⟨Z1743,Z6797,Z1743,Z1743⟩,⟨Z2839,(R Z7713 u104 104),Z2839,Z2839⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z4997,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1751,Z6807,Z1751,Z1751⟩,⟨Z2855,(R Z7746 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4428,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,Z3317⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1331 94),(R Z5505 u127 127),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u108 Z2223 108),(R Z7093 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3546⟩,⟨⟨(R u94 Z695 94),(R (R Z4841 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5835,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2625,(R (R Z7472 u80 80) u116 116),Z2625,Z2625⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4179 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R Z5073 u84 84),Z983,Z983⟩,⟨Z1788,Z6830,Z1788,Z1788⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7798 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z270,Z4508,Z270,Z270⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6953,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨Z459,(R (R Z4779 u12 12) u76 76),Z459,Z459⟩,⟨Z1379,Z5587,Z1379,Z1379⟩,⟨Z2295,Z7204,Z2295,Z2295⟩,Z3610⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4864 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1578,Z6713,Z1578,Z1578⟩,⟨Z2667,Z7515,Z2667,Z2667⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5114 u84 84) u127 127),Z1046,Z1046⟩,⟨Z1822,(R Z6861 u116 116),Z1822,Z1822⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),(R Z4708 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1228,(R Z5362 u127 127),Z1228,Z1228⟩,⟨(R u57 Z2099 57),(R Z7020 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R (R Z4799 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1399,(R Z5649 u127 127),Z1399,Z1399⟩,⟨Z2507,(R Z7293 u80 80),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1623,Z6739,Z1623,Z1623⟩,⟨Z2683,Z7581,Z2683,Z2683⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R (R Z4741 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5416 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7062,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z632,(R (R Z4823 u12 12) u76 76),Z632,Z632⟩,⟨Z1447,Z5705,Z1447,Z1447⟩,⟨Z2576,Z7325,Z2576,Z2576⟩,Z3733⟩,⟨⟨(R Z913 u84 84),Z4946,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1701 65),Z6773,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7625 u104 104) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4128 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5020 u127 127),Z971,Z971⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,⟨(R Z2872 u127 127),Z7753,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4450,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5221 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z6934 u80 80),Z1957,Z1957⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5510,Z1347,Z1347⟩,⟨Z2230,Z7129,Z2230,Z2230⟩,Z3563⟩,⟨⟨(R u7 Z710 7),(R (R Z4846 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5855,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2652,Z7491,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4188 u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z987,(R Z5079 u84 84),Z987,Z987⟩,⟨Z1799,Z6840,Z1799,Z1799⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7822,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z293,Z4572,Z293,Z293⟩,⟨Z1193,Z5310,Z1193,Z1193⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6972,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3384⟩,⟨⟨Z473,(R (R Z4784 u12 12) u76 76),Z473,Z473⟩,⟨Z1386,Z5593,Z1386,Z1386⟩,⟨(R u111 Z2332 111),Z7217,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R (R Z4873 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,Z6719,Z1590,Z1590⟩,⟨Z2671,Z7522,Z2671,Z2671⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z5122 u84 84),Z1067,Z1067⟩,⟨Z1830,Z6868,Z1830,Z1830⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z321 71),Z4723,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),Z5380,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z7037,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z538,(R (R Z4804 u12 12) u76 76),Z538,Z538⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨(R u121 Z2535 121),(R Z7298 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨Z873,(R Z4904 u84 84),Z873,Z873⟩,⟨(R u94 Z1643 94),Z6751,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2689,Z7590,Z2689,Z2689⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5181 u84 84),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1899,Z6900,Z1899,Z1899⟩,(R u64 Z3089 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4746 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R Z5430 u127 127),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7070 u80 80),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3515⟩,⟨⟨Z646,(R (R Z4828 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5751 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z922,Z4952,Z922,Z922⟩,⟨Z1723,(R Z6786 u80 80),Z1723,Z1723⟩,⟨Z2825,(R Z7641 u116 116),Z2825,Z2825⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4136 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,(R Z5056 u127 127),Z975,Z975⟩,⟨Z1760,Z6818,Z1760,Z1760⟩,⟨(R Z2877 u127 127),(R Z7771 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4462,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6939 u80 80),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5531 u127 127),Z1369,Z1369⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7153 u104 104),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R (R Z4850 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1547 94),(R Z5861 u127 127),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2658,Z7501,Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4232,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,(R Z5088 u84 84),Z992,Z992⟩,⟨Z1813,Z6848,Z1813,Z1813⟩,(R u57 Z2945 57)⟩,⟨⟨Z297,Z4676,Z297,Z297⟩,⟨Z1203,(R Z5326 u127 127),Z1203,Z1203⟩,⟨Z2053,Z6983,Z2053,Z2053⟩,Z3390⟩,⟨⟨(R Z487 u76 76),(R (R Z4789 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1390,Z5614,Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z7258,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u1 Z827 1),(R (R Z4880 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1602 u127 127),(R Z6729 u116 116),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2675,(R Z7537 u116 116),Z2675,Z2675⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,(R Z5133 u84 84),Z1074,Z1074⟩,⟨(R u108 Z1846 108),(R Z6886 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z326 71),(R Z4730 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z5395,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z7054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨Z545,(R (R Z4811 u12 12) u76 76),Z545,Z545⟩,⟨Z1424,Z5696,Z1424,Z1424⟩,⟨(R u121 Z2544 121),(R (R Z7302 u80 80) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z882,(R Z4915 u84 84),Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z6759 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7596,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨(R u94 Z1110 94),(R (R Z5186 u84 84) u127 127),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1905,Z6907,Z1905,Z1905⟩,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5442 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7075 u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3522⟩,⟨⟨Z652,(R (R Z4833 u12 12) u76 76),Z652,Z652⟩,⟨(R u94 Z1481 94),(R Z5785 u127 127),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7390 u104 104) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3778⟩,⟨⟨Z938,Z4966,Z938,Z938⟩,⟨Z1734,Z6794,Z1734,Z1734⟩,⟨Z2830,(R Z7671 u116 116),Z2830,Z2830⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z5061 u84 84),Z979,Z979⟩,⟨Z1764,Z6822,Z1764,Z1764⟩,⟨(R u64 Z2887 64),Z7781,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z265,(R Z4468 u127 127),Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z5257 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6946,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R Z4772 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7172 u116 116),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,Z5869,Z1560,Z1560⟩,⟨(R Z2662 u116 116),(R Z7510 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5102 u84 84),Z1032,Z1032⟩,⟨Z1817,(R Z6854 u116 116),Z1817,Z1817⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z308 7),(R Z4692 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1212,Z5346,Z1212,Z1212⟩,⟨Z2083,(R Z6999 u116 116),Z2083,Z2083⟩,Z3425⟩,⟨⟨Z491,(R (R Z4795 u12 12) u76 76),Z491,Z491⟩,⟨Z1394,(R Z5631 u127 127),Z1394,Z1394⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7273 u104 104),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,Z6735,Z1606,Z1606⟩,⟨Z2679,(R Z7550 u116 116),Z2679,Z2679⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5147 u84 84) u127 127),Z1079,Z1079⟩,⟨(R (R Z1867 u104 104) u116 116),Z6890,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4736 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z7058,Z2145,Z2145⟩,Z3475⟩,⟨⟨Z620,(R (R Z4816 u12 12) u76 76),Z620,Z620⟩,⟨(R Z1442 u84 84),Z5700,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u121 Z2551 121),Z7313,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨Z909,Z4922,Z909,Z909⟩,⟨(R u65 Z1694 65),Z6766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z7612,Z2757,Z2757⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4420 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u94 Z1119 94),(R (R Z5191 u84 84) u127 127),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1921,Z6922,Z1921,Z1921⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1319 94),Z5476,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u108 Z2219 108),Z7084,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3530⟩,⟨⟨Z663,(R (R (R Z4837 u12 12) u76 76) u127 127),Z663,Z663⟩,⟨Z1490,Z5790,Z1490,Z1490⟩,⟨Z2613,(R (R Z7418 u80 80) u104 104),Z2613,Z2613⟩,Z3789⟩,⟨⟨Z954,Z4986,Z954,Z954⟩,⟨Z1744,Z6798,Z1744,Z1744⟩,⟨Z2848,(R Z7732 u116 116),Z2848,Z2848⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1752,Z6808,Z1752,Z1752⟩,⟨Z2857,Z7748,Z2857,Z2857⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4434,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5207 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R Z6927 u104 104),Z1931,Z1931⟩,Z3318⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),(R Z5507 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2224 108),Z7097,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3547⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4843 u12 12) u76 76),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5836 u127 127),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2632,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2632,Z2632⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4183 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z5075 u84 84),Z984,Z984⟩,⟨Z1790,Z6832,Z1790,Z1790⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7801 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z271,Z4532,Z271,Z271⟩,⟨(R u71 Z1174 71),Z5300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z6957 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3378⟩,⟨⟨(R Z461 u12 12),(R (R Z4781 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,Z5588,Z1381,Z1381⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7205,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3611⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4865 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1579,Z6715,Z1579,Z1579⟩,⟨Z2668,Z7516,Z2668,Z2668⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4296,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5115 u84 84),Z1049,Z1049⟩,⟨Z1824,Z6863,Z1824,Z1824⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z318 71),Z4715,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5371,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),(R Z7025 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨(R Z518 u12 12),(R (R Z4800 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1401,Z5650,Z1401,Z1401⟩,⟨(R u57 Z2509 57),(R Z7294 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R u65 Z856 65),(R (R Z4901 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1633 94),Z6741,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2684,(R Z7586 u116 116),Z2684,Z2684⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5171 u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,Z6895,Z1894,Z1894⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4742 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5417 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),(R Z7063 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3505⟩,⟨⟨Z638,(R (R Z4824 u12 12) u76 76),Z638,Z638⟩,⟨Z1461,(R Z5706 u127 127),Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z7336,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R Z914 u84 84),Z4947,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1703 65),(R Z6774 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7634,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z972,Z5021,Z972,Z972⟩,⟨Z1757,(R Z6813 u104 104),Z1757,Z1757⟩,⟨(R Z2873 u127 127),(R Z7757 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4452,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5222,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6936 u80 80),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5516,Z1349,Z1349⟩,⟨(R u111 Z2232 111),Z7130,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3564⟩,⟨⟨(R u7 Z713 7),(R (R Z4847 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5856 u127 127),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2655,Z7492,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R Z5083 u84 84),Z988,Z988⟩,⟨Z1803,Z6841,Z1803,Z1803⟩,⟨(R u57 Z2939 57),(R (R Z7825 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,Z4583,Z294,Z294⟩,⟨Z1195,(R Z5311 u127 127),Z1195,Z1195⟩,⟨(R u71 Z2022 71),Z6973,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨Z476,(R (R Z4785 u12 12) u76 76),Z476,Z476⟩,⟨Z1387,Z5596,Z1387,Z1387⟩,⟨(R u111 Z2334 111),Z7220,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3635⟩,⟨⟨(R u1 Z817 1),(R (R Z4874 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1591,Z6720,Z1591,Z1591⟩,⟨Z2672,Z7524,Z2672,Z2672⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5125 u84 84),Z1070,Z1070⟩,⟨Z1831,(R (R Z6876 u104 104) u116 116),Z1831,Z1831⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),Z4724,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),(R Z5381 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2121 121),Z7039,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3454⟩,⟨⟨(R Z540 u76 76),(R (R Z4805 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1409,(R Z5686 u127 127),Z1409,Z1409⟩,⟨(R u121 Z2538 121),(R Z7299 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨Z875,(R Z4905 u84 84),Z875,Z875⟩,⟨(R (R Z1657 u80 80) u128 128),Z6755,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2691,Z7591,Z2691,Z2691⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4392,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5182 u84 84) u127 127),Z1105,Z1105⟩,⟨Z1900,Z6901,Z1900,Z1900⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u7 Z339 7),(R (R Z4747 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5431,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,(R Z7072 u80 80),Z2189,Z2189⟩,Z3517⟩,⟨⟨Z647,(R (R Z4829 u12 12) u76 76),Z647,Z647⟩,⟨(R u94 Z1475 94),Z5753,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7377,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z924,Z4953,Z924,Z924⟩,⟨Z1724,(R (R Z6788 u80 80) u104 104),Z1724,Z1724⟩,⟨Z2826,(R Z7650 u116 116),Z2826,Z2826⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5057 u84 84),Z976,Z976⟩,⟨Z1761,Z6819,Z1761,Z1761⟩,⟨Z2878,(R Z7774 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6940 u80 80),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R (R Z4768 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5540,Z1372,Z1372⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7156 u116 116),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R Z4853 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨Z2659,Z7503,Z2659,Z2659⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R Z5096 u84 84),Z996,Z996⟩,⟨Z1814,Z6849,Z1814,Z1814⟩,(R u57 Z2946 57)⟩,⟨⟨Z298,Z4687,Z298,Z298⟩,⟨Z1205,Z5337,Z1205,Z1205⟩,⟨(R Z2054 u48 48),(R Z6990 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3413⟩,⟨⟨(R Z488 u76 76),(R (R Z4790 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,Z5615,Z1391,Z1391⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7263 u116 116),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u127 127),Z6732,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2676,Z7538,Z2676,Z2676⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z5135 u84 84),Z1075,Z1075⟩,⟨Z1848,Z6887,Z1848,Z1848⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z327 71),(R Z4732 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z5396 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z7055,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨Z599,(R (R (R Z4812 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨Z1427,(R Z5697 u127 127),Z1427,Z1427⟩,⟨(R u121 Z2547 121),Z7307,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z897,(R Z4919 u84 84),Z897,Z897⟩,⟨(R u1 Z1672 1),(R Z6762 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7598,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4415,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u94 Z1113 94),(R Z5187 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1914,Z6918,Z1914,Z1914⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5453 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7076 u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3524⟩,⟨⟨Z653,(R (R Z4834 u12 12) u76 76),Z653,Z653⟩,⟨Z1484,Z5786,Z1484,Z1484⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7401 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3780⟩,⟨⟨Z940,Z4976,Z940,Z940⟩,⟨Z1735,Z6795,Z1735,Z1735⟩,⟨Z2832,(R Z7695 u116 116),Z2832,Z2832⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5063 u84 84),Z980,Z980⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨Z2888,(R (R Z7789 u104 104) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z267,Z4472,Z267,Z267⟩,⟨(R u71 Z1167 71),Z5271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6948,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3372⟩,⟨⟨(R u65 Z431 65),(R (R Z4774 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5576 u127 127),Z1376,Z1376⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7173 u80 80),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3594⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4860 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1564,(R Z5870 u127 127),Z1564,Z1564⟩,⟨(R Z2663 u116 116),Z7512,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5105 u84 84),Z1038,Z1038⟩,⟨Z1818,Z6855,Z1818,Z1818⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z314 7),Z4696,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,Z5350,Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z7001,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R Z492 u76 76),(R (R Z4796 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1395,(R Z5642 u127 127),Z1395,Z1395⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7276 u116 116),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3661⟩,⟨⟨(R u65 Z849 65),(R (R Z4896 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1611,Z6736,Z1611,Z1611⟩,⟨Z2680,(R (R Z7559 u104 104) u116 116),Z2680,Z2680⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4348,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5151 u84 84),Z1082,Z1082⟩,⟨Z1871,Z6891,Z1871,Z1871⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4737 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z5411 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7059,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z621,(R (R Z4817 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5701 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2556,(R Z7315 u104 104),Z2556,Z2556⟩,Z3715⟩,⟨⟨Z910,Z4931,Z910,Z910⟩,⟨(R u65 Z1695 65),Z6770,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,(R Z7613 u104 104),Z2758,Z2758⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4422,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1125 u118 118),(R (R Z5192 u84 84) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1923,Z6923,Z1923,Z1923⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1325 94),(R Z5480 u127 127),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z7085,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,Z3531⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5793,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2619,(R (R Z7442 u80 80) u116 116),Z2619,Z2619⟩,Z3792⟩,⟨⟨Z958,Z4987,Z958,Z958⟩,⟨Z1746,Z6799,Z1746,Z1746⟩,⟨Z2849,Z7734,Z2849,Z2849⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5001 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1754,Z6809,Z1754,Z1754⟩,⟨Z2858,(R Z7749 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z194,Z4440,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,(R Z6932 u80 80),Z1937,Z1937⟩,Z3319⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,(R Z5508 u127 127),Z1341,Z1341⟩,⟨(R u108 Z2225 108),Z7118,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3550⟩,⟨⟨Z705,(R (R Z4844 u12 12) u76 76),Z705,Z705⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5837 u127 127),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2635,(R (R Z7488 u80 80) u116 116),Z2635,Z2635⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4184 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R Z5076 u84 84),Z985,Z985⟩,⟨Z1791,(R Z6837 u116 116),Z1791,Z1791⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7810 u104 104) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6959,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3380⟩,⟨⟨(R Z462 u12 12),(R (R Z4782 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,Z5589,Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7206,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3613⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4866 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1584,(R Z6716 u80 80),Z1584,Z1584⟩,⟨Z2669,(R Z7517 u104 104),Z2669,Z2669⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4300,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5116 u84 84),Z1058,Z1058⟩,⟨Z1825,(R Z6864 u104 104),Z1825,Z1825⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4716,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1230 u84 84),(R Z5372 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2115 121),(R (R Z7029 u104 104) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨Z519,(R (R Z4801 u12 12) u76 76),Z519,Z519⟩,⟨Z1403,(R Z5651 u127 127),Z1403,Z1403⟩,⟨(R u57 Z2512 57),(R Z7295 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨Z859,(R (R (R Z4902 u12 12) u76 76) u127 127),Z859,Z859⟩,⟨(R u94 Z1634 94),(R Z6743 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2685,Z7588,Z2685,Z2685⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,(R Z6896 u104 104),Z1897,Z1897⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z4743 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5419,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2166 108),(R Z7068 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3506⟩,⟨⟨Z641,(R (R (R Z4825 u12 12) u76 76) u127 127),Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7355,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3737⟩,⟨⟨Z915,Z4950,Z915,Z915⟩,⟨(R u65 Z1704 65),(R Z6777 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7635,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5028 u127 127),Z973,Z973⟩,⟨Z1758,(R Z6816 u116 116),Z1758,Z1758⟩,⟨(R Z2875 u127 127),(R (R Z7761 u104 104) u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4456,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5234 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6937 u80 80),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5519,Z1358,Z1358⟩,⟨(R u111 Z2233 111),(R Z7132 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3566⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5859 u127 127),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2656,Z7494,Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5086 u84 84),Z989,Z989⟩,⟨Z1805,(R Z6843 u104 104),Z1805,Z1805⟩,⟨(R u57 Z2940 57),(R Z7842 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,Z4584,Z295,Z295⟩,⟨Z1197,Z5314,Z1197,Z1197⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6976,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3386⟩,⟨⟨Z484,(R (R Z4786 u12 12) u76 76),Z484,Z484⟩,⟨Z1388,(R Z5597 u127 127),Z1388,Z1388⟩,⟨(R u111 Z2336 111),(R Z7225 u116 116),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1600,Z6722,Z1600,Z1600⟩,⟨Z2673,(R Z7526 u104 104),Z2673,Z2673⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z5126 u84 84) u127 127),Z1072,Z1072⟩,⟨Z1834,Z6884,Z1834,Z1834⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z324 71),(R Z4727 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z7046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3455⟩,⟨⟨(R Z541 u76 76),(R (R Z4807 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1412,Z5693,Z1412,Z1412⟩,⟨(R u121 Z2541 121),(R Z7300 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3694⟩,⟨⟨Z877,(R Z4906 u84 84),Z877,Z877⟩,⟨Z1659,Z6757,Z1659,Z1659⟩,⟨Z2719,(R Z7592 u104 104),Z2719,Z2719⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4400,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1107 94),(R Z5184 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1902,Z6904,Z1902,Z1902⟩,(R u108 Z3107 108)⟩,⟨⟨(R u7 Z340 7),(R (R Z4748 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5438,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2204,(R Z7073 u80 80),Z2204,Z2204⟩,Z3519⟩,⟨⟨Z649,(R (R Z4830 u12 12) u76 76),Z649,Z649⟩,⟨(R u94 Z1476 94),(R Z5778 u127 127),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2596,(R Z7378 u104 104),Z2596,Z2596⟩,Z3775⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨Z1726,(R (R Z6791 u80 80) u116 116),Z1726,Z1726⟩,⟨Z2827,Z7659,Z2827,Z2827⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4144 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,(R Z5058 u84 84),Z977,Z977⟩,⟨Z1762,Z6820,Z1762,Z1762⟩,⟨Z2884,(R Z7777 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R (R Z6941 u80 80) u104 104),Z1977,Z1977⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R Z4770 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5548,Z1373,Z1373⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7158 u104 104),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R (R Z4854 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,Z5866,Z1554,Z1554⟩,⟨(R Z2660 u116 116),Z7504,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨Z35,Z4247,Z35,Z35⟩,⟨Z1023,(R Z5100 u84 84),Z1023,Z1023⟩,⟨Z1815,Z6850,Z1815,Z1815⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z305 7),Z4688,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,Z5338,Z1206,Z1206⟩,⟨(R Z2055 u48 48),Z6992,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3415⟩,⟨⟨(R Z489 u76 76),(R (R Z4793 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1392,(R Z5616 u127 127),Z1392,Z1392⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7265,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R Z4891 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u127 127),(R Z6733 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2677,(R Z7544 u116 116),Z2677,Z2677⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5136 u84 84),Z1076,Z1076⟩,⟨(R u108 Z1853 108),Z6888,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z7056,Z2131,Z2131⟩,Z3471⟩,⟨⟨Z609,(R (R Z4813 u12 12) u76 76),Z609,Z609⟩,⟨Z1433,Z5698,Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z7309,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z899,(R (R Z4920 u84 84) u127 127),Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z6764 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7603 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4416,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,(R (R Z5189 u84 84) u127 127),Z1114,Z1114⟩,⟨Z1919,Z6919,Z1919,Z1919⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1315 94),(R Z5472 u127 127),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u111 (R u108 Z2216 108) 111),(R (R Z7077 u80 80) u104 104),(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,Z3527⟩,⟨⟨Z654,(R (R Z4835 u12 12) u76 76),Z654,Z654⟩,⟨Z1485,(R Z5787 u127 127),Z1485,Z1485⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7409 u80 80) u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3782⟩,⟨⟨Z942,Z4977,Z942,Z942⟩,⟨Z1741,Z6796,Z1741,Z1741⟩,⟨Z2836,Z7704,Z2836,Z2836⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4172 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,(R Z5071 u84 84),Z981,Z981⟩,⟨Z1773,(R Z6827 u116 116),Z1773,Z1773⟩,⟨(R u64 Z2895 64),(R Z7796 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z268,Z4496,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5276 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6949,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨Z436,(R (R Z4775 u12 12) u76 76),Z436,Z436⟩,⟨Z1377,(R Z5585 u127 127),Z1377,Z1377⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7181,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3595⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4862 u12 12) u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1566,(R Z5871 u127 127),Z1566,Z1566⟩,⟨(R Z2664 u116 116),Z7513,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4272,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5111 u84 84),Z1041,Z1041⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),Z4700,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R Z5351 u127 127),Z1223,Z1223⟩,⟨(R u57 Z2089 57),(R Z7014 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z493,(R (R Z4797 u12 12) u76 76),Z493,Z493⟩,⟨Z1396,(R Z5646 u127 127),Z1396,Z1396⟩,⟨(R u111 Z2440 111),(R (R Z7285 u104 104) u116 116),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3663⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1612,Z6737,Z1612,Z1612⟩,⟨Z2681,Z7568,Z2681,Z2681⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z87,Z4352,Z87,Z87⟩,⟨Z1088,(R (R Z5156 u84 84) u127 127),Z1088,Z1088⟩,⟨Z1879,Z6892,Z1879,Z1879⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4738 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7060,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z624,(R (R Z4820 u12 12) u76 76),Z624,Z624⟩,⟨(R (R Z1445 u76 76) u84 84),Z5702,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2560,(R Z7318 u116 116),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R Z911 u84 84),Z4935,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1698 65),Z6771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R Z7616 u116 116),Z2761,Z2761⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4423,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨Z1924,Z6924,Z1924,Z1924⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u94 Z1326 94),(R Z5498 u127 127),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z7087,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,Z3534⟩,⟨⟨(R u94 Z684 94),(R (R Z4839 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5826,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2620,(R (R Z7451 u80 80) u116 116),Z2620,Z2620⟩,Z3793⟩,⟨⟨Z961,Z4989,Z961,Z961⟩,⟨Z1749,(R Z6804 u116 116),Z1749,Z1749⟩,⟨Z2852,(R Z7739 u116 116),Z2852,Z2852⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26305 ok26305)
