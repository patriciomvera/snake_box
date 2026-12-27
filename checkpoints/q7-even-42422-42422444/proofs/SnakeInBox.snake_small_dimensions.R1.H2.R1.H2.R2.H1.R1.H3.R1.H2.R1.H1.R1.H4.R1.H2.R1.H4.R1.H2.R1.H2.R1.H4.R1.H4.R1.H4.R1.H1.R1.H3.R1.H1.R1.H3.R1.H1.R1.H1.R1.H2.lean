import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 999881587628425238) (lf 90117)) (node (lf 130304007577765) (lf 1116978477548781596) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 954868682575216704) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210993) (lf 1130514568956166192) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552835717) (lf 126452293746699) (lf 7453250308979743342630) (lf 112711552835717)) (node (lf 31339772698647) (lf 1080983764853276712) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 9150666036628746534988) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 7231790284410349322248) (lf 2056411) (lf 2056411))) (node (node (lf 12215050386) (lf 12080463924) (lf 101162049732664) (lf 12215050386)) (node (lf 69823216705591) (lf 8412535051706494795828) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 909801896888844296) (lf 3244321) (lf 3244321))) (node (node (lf 99517413499043) (lf 14228111444) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167501956) (lf 7822338321638029361206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 1130493676758532122) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 7969885229540465754124) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 1032203) (lf 909818389160312864) (lf 1597587)) (node (lf 1958079) (lf 918833285130780712) (lf 1958079) (lf 1958079)) (node (lf 8707854107422429315212) (lf 1080969471202246720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 1130522266477199422) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 117658213859356) (lf 7453340380972290916390) (lf 2214731785)) (node (lf 135802102669463) (lf 131949851967528) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1117009263874359380) (lf 119311441748167) (lf 119311441748167)) (node (lf 991297) (lf 7010501413119470108680) (lf 991297) (lf 991297))) (node (node (lf 119859250954395) (lf 12214845494) (lf 891820485338775620) (lf 119859250954395)) (node (lf 106115624272048) (lf 9150485879449511854132) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658223678075989245982) (lf 134699302060040) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 6789068428839538032652) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912192706764806) (lf 15435907174) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 48933166964805) (lf 8855464076158700388406) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 138000118136864) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490133) (lf 8781343814799604269076) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 7453232293481722200100) (lf 10000375941)) (node (lf 132504104607917) (lf 1116994970222805032) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716465226540220432) (lf 963880279876485192) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 14362001448) (lf 828755796904312874) (lf 10403111059)) (node (lf 66524279136297) (lf 8043645201829859950636) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8781397851398063046664) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 125357211287616) (lf 999907975907491910) (lf 4228128799)) (node (lf 14161633475) (lf 981883681927544884) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1130525561656688652) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 7010456379322219577356) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128485) (lf 981870486713860124) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852041) (lf 9150449853951027707962) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205487591464) (lf 1130512369127571492) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375461) (lf 6494001592850987663380) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205152083120300038) (lf 1080973869248479243) (lf 828752498369429540) (lf 9740205152083120300038)) (node (lf 1482805) (lf 109959619084328) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1080973870188331080) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 125355869110316) (lf 891809490222497840) (lf 117108525670533)) (node (lf 34638576050203) (lf 954857687458938924) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 1080989263351119972) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 7231979435594699227144) (lf 3277077) (lf 3277077))) (node (node (lf 2886000675) (lf 116561923440716) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8486340043499488362550) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 137998642249748) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 6494001588452941152268) (lf 3277119) (lf 3277119))) (node (node (lf 102266125508770) (lf 8043618171436002656284) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829979639883) (lf 9150666026733141884986) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929871) (lf 1130525563401519142) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539307) (lf 999880488116797460) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 882790193923620890) (lf 155655)) (node (lf 1062946280693907596) (lf 819749693805658152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1495239061920055308) (lf 963875881829974080) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7583965233) (lf 134701986414640) (lf 7583965233) (lf 7583965233))) (node (node (lf 112161729912964) (lf 1117024657037197323) (lf 7453277330577507614758) (lf 112161729912964)) (node (lf 65424633159703) (lf 125351439925288) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 9150548947436481200212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 5682272789415183171592) (lf 2007277) (lf 2007277))) (node (node (lf 117659959222418) (lf 102266795671606) (lf 882809985938522174) (lf 117659959222418)) (node (lf 106115691405495) (lf 9150422829054728552500) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810637) (lf 1130496974085505032) (lf 1810637) (lf 1810637)) (node (lf 3162407) (lf 74773770665992) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 918834387998048310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1130504671874973722) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 999876090070286348) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 94560953106439) (lf 107757508788256) (lf 872488965)) (node (lf 26941055115281) (lf 1116991671687872552) (lf 26941055115281) (lf 26941055115281)) (node (lf 6376005711) (lf 1080969472141819968) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130534361105285182) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 10469851164) (lf 882796793409601574) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 8855247897879028072492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1117009264277127252) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 738665111048454152) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 117660227125306) (lf 972885278631592004) (lf 18143888236565)) (node (lf 12953518256) (lf 9150503893848021368884) (lf 12953518256) (lf 12953518256)) (node (lf 14899970264) (lf 1130484879725854732) (lf 14899970264) (lf 14899970264)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941))) (node (node (lf 126456052375714) (lf 16107044970) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874311) (lf 1116992771199942710) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 138002265882656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490135) (lf 882786895388737556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 1116987273641295883) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 3959857203) (lf 1035933474257109032) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 981894678385999944) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 134703731245130) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 868392) (lf 909820590197129258) (lf 14161240211)) (node (lf 66524816023593) (lf 8486403088396713525292) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 8855473103149164445786) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 6789194527430081380360) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 136352327729216) (lf 111057654382666) (lf 6375596059)) (node (lf 46734412161093) (lf 1026919679543509044) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1130488178797658132) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8781343810401557757964) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061833) (lf 85770363011100) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527523827993837576) (lf 954865384040333370) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1630363545428901930) (lf 1130534359360454692) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 6494019607249497178132) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13422895236) (lf 1117004865827602443) (lf 8781505953182282924068) (lf 13422895236)) (node (lf 1387137825643986964) (lf 112158642372648) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972369477) (lf 9150539935839179931724) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 6124949611188743929864) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 136350985551916) (lf 7231979461982978293816) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 8486484153190006341676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 9150666050922397696102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 855758702970912776) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 126457528238156) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1130493676490096662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178821) (lf 747674510937079820) (lf 3178821) (lf 3178821))) (node (node (lf 24741897609229) (lf 864776897476165660) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 8855337980866691924032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1103478677137915946) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342703) (lf 82470351667222) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 8781415875692177211418) (lf 286739)) (node (lf 1450151) (lf 981879282806915112) (lf 1450151) (lf 1450151)) (node (lf 121509793849485) (lf 981890280339488832) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990128) (lf 1130507972423172152) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647185) (lf 94568469331996) (lf 7231952430489609371686) (lf 647185)) (node (lf 105015777091763) (lf 126450951569448) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 9150566961834990714964) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735135) (lf 747672307484590088) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590831888008332066826) (lf 116560447045686) (lf 891817186803892286) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 8043645206227906461748) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832738461) (lf 1130507969201946632) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 1071931485487693832) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049378) (lf 14630600794) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 954863185017077814) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 1130514567479771162) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 675621313334919188) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 112155286634507) (lf 108858631045152) (lf 1409392645)) (node (lf 62126769446953) (lf 918834384642424872) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731147) (lf 918844282260521032) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 134703328591940) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 11543085096) (lf 909818391173873702) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 981902374967394390) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 131953878499386) (lf 8191264204709729747014) (lf 1279038238836817932)) (node (lf 5033746499) (lf 8412670159695316156468) (lf 5033746499) (lf 5033746499)) (node (lf 1802456) (lf 1130493675819008012) (lf 1802456) (lf 1802456)) (node (lf 3178801) (lf 666609717644263436) (lf 3178801) (lf 3178801))) (node (node (lf 57727112241189) (lf 16107159664) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1116992771602710582) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227497) (lf 138004682096672) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391835) (lf 6272631656766815633428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 98963160465419) (lf 6789194542823244169252) (lf 188423)) (node (lf 12550840499) (lf 105561572507688) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 1026930674659786824) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 16442523728) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 98967589650476) (lf 7010591507102250238000) (lf 10182836931262867980292)) (node (lf 136902151184565) (lf 8855355984270085161004) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441764553) (lf 9150666044325327929434) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 792708308187611144) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796176) (lf 117661166649416) (lf 118754235842640) (lf 10625612834976808796176)) (node (lf 97926090784102505085681668) (lf 9150666023434607001652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 1130494775867523092) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359035) (lf 882782497342226444) (lf 3359035) (lf 3359035))) (node (node (lf 89464347826477860678582308) (lf 774704906270769180) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119310502109321) (lf 8855419042361449857082) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 1103483074916057126) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 828743702276407316) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 1035945568885194763) (lf 7969876235535350530084) (lf 221195)) (node (lf 99517816152213) (lf 116556688949288) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522515988) (lf 963882478899740748) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 630578719991365640) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519248516) (lf 105565196386356) (lf 882806687403638840) (lf 954862087519248516)) (node (lf 1126004372998078618) (lf 1026915281496997932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765570287405265141786) (lf 131949851967594) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 882780299124572168) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 13691240524) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8043645207327418089526) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 1130507970141470742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342661) (lf 792710507210866700) (lf 3342661) (lf 3342661))) (node (node (lf 11068262641749675245580) (lf 900805695837372444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13691871426) (lf 8043699256020504772672) (lf 13691871426) (lf 13691871426)) (node (lf 13503584177088541540430) (lf 1130512369530224682) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3424627) (lf 7453250300183650320406) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 14630469643) (lf 972862188887408666) (lf 1204357)) (node (lf 1564843) (lf 1080958476085461032) (lf 1564843) (lf 1564843)) (node (lf 1062970472097464516) (lf 9150611986836148224064) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 1130534360702631992) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 105563585773596) (lf 7969822193439333613606) (lf 1140957193)) (node (lf 105015777091735) (lf 131948912394280) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 8855473099850629562452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040505) (lf 74773770272776) (lf 1040505) (lf 1040505))) (node (node (lf 120407060603027) (lf 126456051843126) (lf 972881980096708670) (lf 120407060603027)) (node (lf 4362592305) (lf 864790092957876276) (lf 4362592305) (lf 4362592305)) (node (lf 69825364418639) (lf 134699301863432) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522857) (lf 6051198665889813790732) (lf 3522857) (lf 3522857))) (node (node (lf 1368103) (lf 15301689444) (lf 1368103) (lf 1368103)) (node (lf 126458200129735) (lf 963870384271835190) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129454243941) (lf 137999044902938) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 7231817312605183361044) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 131948911853579) (lf 122052770775072) (lf 9463472261)) (node (lf 11216124835161333628944) (lf 864793387331960872) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843434569) (lf 8043735289215570313288) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 138001997496390) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 12885426216) (lf 1071947978162110502) (lf 10134659219)) (node (lf 31339772813353) (lf 9150404810258172526636) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1035945570495938646) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7453232278088559411208) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 112163071557696) (lf 999907975236288582) (lf 990878240020267148)) (node (lf 15235326147) (lf 8043744285419708792884) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 1130507969470382092) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 675616916899020812) (lf 3309873) (lf 3309873))) (node (node (lf 31338833174537) (lf 819740897712603164) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 8043645209526441345082) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1103478676735262756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539291) (lf 7305649324896429572116) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926016521) (lf 1116992771199516683) (lf 792723701350400036) (lf 40134926016521)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1035937873914544200) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1130534362850115672) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 112161729380396) (lf 855780693203468336) (lf 99516339626131)) (node (lf 136351858475188) (lf 8043735273822407524396) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043081) (lf 9150621013826612281444) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 7305739390291907379208) (lf 3293455) (lf 3293455))) (node (node (lf 1297071879269613584) (lf 13422641224) (lf 1071975465952804952) (lf 1297071879269613584)) (node (lf 117111478853827) (lf 7527109351664846848054) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727093284) (lf 1103483073708097556) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506491) (lf 7231862344203410636812) (lf 3506491) (lf 3506491))) (node (node (lf 58827831877675) (lf 7527091322972686172188) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303624) (lf 8855473085556978401338) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080994217999302828) (lf 1130512369261789222) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3391851) (lf 882786897804951572) (lf 3391851) (lf 3391851)))) (node (node (node (lf 42334217805837) (lf 125351439925259) (lf 90166933454884) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 1117010363385823272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 8855473095452583051340) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708437688) (lf 6051198663690790535176) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256777044238822162438) (lf 117659824472116) (lf 891813888269008952) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 1116987274044571692) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675210) (lf 1130484879457419272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 7969885227341442498568) (lf 3293467) (lf 3293467))) (node (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 1130525562327777302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 855760901994168332) (lf 3260743) (lf 3260743))) (node (node (lf 97318390292645) (lf 8855419025868775440412) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 138000118644778) (lf 7584211049) (lf 7584211049)) (node (lf 3252619) (lf 8781541974282720559126) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 738675003700281370) (lf 155653)) (node (lf 130304007577741) (lf 85770363551772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 8043744292016778559552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 134701986218032) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 131948912394251) (lf 765703203097755686) (lf 112711552966797)) (node (lf 34638307680295) (lf 1117012562409111592) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 1080976069211586636) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056379) (lf 7305577260705321746440) (lf 2056379) (lf 2056379))) (node (node (lf 14362534034) (lf 131953475846196) (lf 8781623057767711047736) (lf 14362534034)) (node (lf 11732417495893935570974) (lf 8855256909476329340980) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 909801898499457032) (lf 3277089) (lf 3277089))) (node (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 918834386655871030) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1130494776270176282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 891789699013197836) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 864776894657298439) (lf 91266444738592) (lf 1597603)) (node (lf 1071961176731369638) (lf 954862082686615592) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1062970472097415308) (lf 1116998268758081600) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 119857237147676) (lf 855775195645329446) (lf 3288473609)) (node (lf 105015642841239) (lf 136347898544168) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 116556689129556) (lf 119311441748119) (lf 119311441748119)) (node (lf 925761) (lf 7231862342004387381256) (lf 925761) (lf 925761))) (node (node (lf 981886983818403986) (lf 105565599039546) (lf 909834883848290372) (lf 981886983818403986)) (node (lf 12953567416) (lf 900818889976905780) (lf 12953567416) (lf 12953567416)) (node (lf 14967070935) (lf 137997836943368) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 7010429357724455305228) (lf 3326251) (lf 3326251))) (node (node (lf 10847144912192639614982) (lf 131956831289446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 1026920779055136822) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 138000520839200) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539285) (lf 738671705165398036) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 1026915279751708683) (lf 7969741127546529169444) (lf 11074117765)) (node (lf 131954281685164) (lf 102263037575208) (lf 131954281685164) (lf 131954281685164)) (node (lf 12396716465226540187664) (lf 981894677043822664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 134703731048522) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 14630469672) (lf 7453340383171314171946) (lf 12013723795)) (node (lf 35737953542185) (lf 8855301941074556616748) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 1080981566769725526) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7453250292487068925960) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 126456722931776) (lf 1071965570348154950) (lf 6375612447)) (node (lf 15235375299) (lf 8855419039062914973748) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 134699570495500) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7231817308207136849932) (lf 3473717) (lf 3473717))) (node (node (lf 31338833158153) (lf 1026906483658653724) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 864793391492759610) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 6789149498030877360148) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122436) (lf 1026932871938015243) (lf 8781478931584518651940) (lf 1122436)) (node (lf 1387139475112869924) (lf 954875276826345512) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 1117002667207360584) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 5534653800828964536328) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 126455380754476) (lf 96764003221552) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 8043744281021662281772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117012018962530504) (lf 1117018060370149476) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326229) (lf 7305766411889671651336) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 117661435084876) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 837769593363054646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 1130534358286712852) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 6789149493632830849036) (lf 3309887) (lf 3309887))) (node (node (lf 1417261) (lf 837755299711893532) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1080966173606936634) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 134701315325990) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260783) (lf 693636808134836246) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 972862187813208090) (lf 155659)) (node (lf 1062944631225090188) (lf 864785690750451752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849541) (lf 981890278997311552) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192107185) (lf 138000521297968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112161730035853) (lf 131949851967499) (lf 7969786164642314584102) (lf 112161730035853)) (node (lf 93696104730989123407855654) (lf 1080989262411497512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 963886876946251860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 675614716265152520) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 105565330604086) (lf 882809987549134910) (lf 1269787)) (node (lf 12953575611) (lf 837768495193604148) (lf 12953575611) (lf 12953575611)) (node (lf 1810589) (lf 1103478674856214536) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 1071931485487497224) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565637) (lf 136353804124246) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 7896161326730020814902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1130507970409906202) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 1071933684510949388) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 94560953106443) (lf 972885277557686304) (lf 1409359877)) (node (lf 62125695672361) (lf 98964502642728) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449747535) (lf 1116998269160849472) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 131951865233436) (lf 7453376409769309945894) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 9150395803058917769260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 8412697199984778100822) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 7969732104954111623176) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 125356808634426) (lf 999906876395864132) (lf 18143888236557)) (node (lf 1597507) (lf 918833288486420532) (lf 1597507) (lf 1597507)) (node (lf 14899970264) (lf 1130485979237498892) (lf 14899970264) (lf 14899970264)) (node (lf 3457325) (lf 666609716033650700) (lf 3457325) (lf 3457325))) (node (node (lf 26940786663461) (lf 16643981418) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 100064014712886) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 16844980256) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178841) (lf 972858889278324756) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 94566456066059) (lf 7453250307880231714852) (lf 13221798021)) (node (lf 3557187619) (lf 105560230330408) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 138002266128458) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 16107044904) (lf 93465468338218) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 9150485875051465343020) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549287205854937160) (lf 1035947769519194202) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3260685) (lf 7010555456314998652936) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 12885934144) (lf 972888577166475338) (lf 4228112407)) (node (lf 55530505183301) (lf 1035926877456089140) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 137998641659924) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408183) (lf 738667307118886924) (lf 3408183) (lf 3408183))) (node (node (lf 57728186064937) (lf 6641602571436743295004) (lf 57728186064937) (lf 57728186064937)) (node (lf 119310502125765) (lf 963872583295090746) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630361895557480490) (lf 1130496976098770982) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 792714905257377812) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1638537) (lf 112158642372619) (lf 7305793448880598712356) (lf 1638537)) (node (lf 1387139475112755220) (lf 963886874261880872) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 46734814781461) (lf 954875279644983372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087519248530) (lf 11543756844) (lf 7969849224932702535736) (lf 954862087519248530)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1080990362862747750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 8781505937789120135176) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 13691076684) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 1130494776001740822) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 7453250294686092181516) (lf 3195205) (lf 3195205))) (node (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 9150485886046581620800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1130500274902138922) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 6789140491931134230550) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 327691) (lf 7969876230037792391194) (lf 548883)) (node (lf 1564849) (lf 1026915279751708712) (lf 1564849) (lf 1564849)) (node (lf 130305886871693) (lf 8486529200181396406336) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186096) (lf 1130522266074546232) (lf 16175186096) (lf 16175186096))) (node (node (lf 253963) (lf 98966515908636) (lf 7305739406784581795878) (lf 253963)) (node (lf 101717107957927) (lf 1080990361923141672) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 981901275455766612) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735103) (lf 792708304429383688) (lf 8523735103) (lf 8523735103))) (node (node (lf 85232590957989897477251082) (lf 117659958689846) (lf 8781541996272953114686) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 8486367063997741006900) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 5534689831825006821388) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 131956025983066) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117661167575234) (lf 8043744286519220420662) (lf 117661167575234) (lf 117661167575234)) (node (lf 1108012517094375590) (lf 137999044706330) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 6051225691885624573972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 125351036780555) (lf 111057654333472) (lf 2483134469)) (node (lf 62125695639569) (lf 1026920777309929512) (lf 62125695639569) (lf 62125695639569)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 12080021544) (lf 8781559997477323096102) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1035945569153761366) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 136351925076026) (lf 909835983359918150) (lf 86322065875085)) (node (lf 13356277955) (lf 8855392017465150701620) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1130494775330652172) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569))) (node (node (lf 31339370061863) (lf 16644030584) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933703852101) (lf 7379562422871689527354) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 1103473179177041956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 6493992585651732906004) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 7010555471708161441828) (lf 319495)) (node (lf 12148170915) (lf 918844280247222312) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1035937872572366920) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 16845176912) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 102266124582956) (lf 7453313364872084783152) (lf 10182981046450943836164)) (node (lf 105565532897460) (lf 9150503889449974857772) (lf 105565532897460) (lf 105565532897460)) (node (lf 136903762043093) (lf 1080983765792981082) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 8781442887394336833544) (lf 3211535) (lf 3211535))) (node (node (lf 1297054836638056464) (lf 119860189937736) (lf 122052770775120) (lf 1297054836638056464)) (node (lf 97926681079912863791333380) (lf 1080962875072053300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 1130496974890811412) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391803) (lf 972854491231813644) (lf 3391803) (lf 3391803))) (node (node (lf 89464347826474012186542088) (lf 7527082315773431414812) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118760746303684) (lf 981886981804605498) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676941) (lf 1130504672680280102) (lf 15906676941) (lf 15906676941)) (node (lf 3539303) (lf 7453367392674450538516) (lf 3539303) (lf 3539303)))) (node (node (node (lf 352267) (lf 1117010363385823243) (lf 882795693897973796) (lf 352267)) (node (lf 101716973625493) (lf 981902372551442472) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544182333624451366932) (lf 9150566957436944203852) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13872496543862660726840) (lf 630578721601978376) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237015) (lf 109963242962996) (lf 882806689014251576) (lf 1237015)) (node (lf 1126002723126591642) (lf 94566456573996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350219) (lf 136347898544234) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 7969876220142187741192) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 8486367065097252634678) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 1130512368188047382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 8781442889593360089100) (lf 3162439) (lf 3162439))) (node (node (lf 1351106279510458380) (lf 918820093004709916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14631403723) (lf 8412634137495366893632) (lf 14631403723) (lf 14631403723)) (node (lf 16175194343) (lf 1130514568553513002) (lf 16175194343) (lf 16175194343)) (node (lf 3473779) (lf 8781478923887937257494) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 828752495148040224) (lf 1335429)) (node (lf 1958059) (lf 1116987273641295912) (lf 1958059) (lf 1958059)) (node (lf 990904631520952460) (lf 1026926276613275712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 109961632350236) (lf 8191183122324250886182) (lf 2214731789)) (node (lf 135802505339063) (lf 136347495776296) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 9150621005030519259220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040497) (lf 6125057697579801018376) (lf 1040497) (lf 1040497))) (node (node (lf 120409073885339) (lf 12214681654) (lf 1071961172301643838) (lf 120409073885339)) (node (lf 35737953509409) (lf 7822320306140008218676) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825364418591) (lf 137997836746760) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411))) (node (node (lf 56628540153895) (lf 131956697071716) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200121538) (lf 981884781439172662) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 7305604288900155785236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 136347495235595) (lf 6494001601647080685604) (lf 10000343173)) (node (lf 12953460909) (lf 981886979388424232) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 8486457146985404858440) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 1130522267014070342) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 13422362664) (lf 7453277332776530870314) (lf 10403094675)) (node (lf 66524279136309) (lf 819749698637578284) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 1080981565830152278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 747672310303211528) (lf 3211529) (lf 3211529))) (node (node (lf 120956816359564) (lf 116561118134336) (lf 108858631127110) (lf 120956816359564)) (node (lf 13624729795) (lf 963869283418030132) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 6051225687487578062860) (lf 3326257) (lf 3326257))) (node (node (lf 57728185999399) (lf 837755296490520604) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 8486367067296275890234) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 1103483074781839396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277151) (lf 738671708118220820) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 1116994970222805003) (lf 8781442902787499622436) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1080973869248757832) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1130534363252768862) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 116559775957036) (lf 8781505959779352690736) (lf 117108525670547)) (node (lf 136352328261814) (lf 8412670155297269645356) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 1117018059967381604) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 828737103596027912) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 131954818023496) (lf 1071978764487688286) (lf 1335331)) (node (lf 125907571876035) (lf 7822257256844736544822) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497681093) (lf 1130507970007253012) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522875) (lf 7453223273088327909388) (lf 3522875) (lf 3522875))) (node (node (lf 10994520700901422022666) (lf 819740902544556060) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 118760746287240) (lf 1035930177333149754) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 891794097059708948) (lf 3441003) (lf 3441003)))) (node (node (node (lf 80999653353768227677749252) (lf 1080989262411497483) (lf 972867686445547556) (lf 80999653353768227677749252)) (node (lf 1098977826827436180) (lf 117656200593448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530389) (lf 9150621000632472748108) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 6124985639985762959368) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777044239291965446) (lf 119858847760436) (lf 8781541992974418231352) (lf 10256777044239291965446)) (node (lf 35738356244511) (lf 7084369478396991160372) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956933029675162) (lf 1130485978969063432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 8191246156226359771144) (lf 3490077) (lf 3490077))) (node (node (lf 55528894308389) (lf 14227947604) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 7822320307239519846454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 134700241584150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 7305793435686459179020) (lf 3293511) (lf 3293511))) (node (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 8043735284817523802176) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 1130534359763107882) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375481) (lf 909809595080851478) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 747682203089240090) (lf 286725)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 963875880487796800) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584161873) (lf 138000521101360) (lf 7584161873) (lf 7584161873))) (node (node (lf 94568470126724) (lf 136347495776267) (lf 8781415882289246978086) (lf 94568470126724)) (node (lf 34638307581975) (lf 119855223881768) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 1117004866230616140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 666607517010395144) (lf 2056429) (lf 2056429))) (node (node (lf 117659959222418) (lf 136351522422836) (lf 1071957873766760504) (lf 117659959222418)) (node (lf 11732696719620923899934) (lf 9150404814656219037748) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832853149) (lf 1103473177297993736) (lf 14832853149) (lf 14832853149)) (node (lf 3326241) (lf 972852292208951304) (lf 3326241) (lf 3326241))) (node (node (lf 125906229436579) (lf 126458199326806) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 8855355989767643299894) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1130496975293464602) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 76972793921548) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106663500726404) (lf 85769020735495) (lf 909820588183601184) (lf 106663500726404)) (node (lf 1450033) (lf 981883680853491752) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 105561572851776) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 134702925938750) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 125354795368476) (lf 882796791798988838) (lf 5435957257)) (node (lf 105015642742935) (lf 6715425585324827770924) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 9150666041026793046100) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7305649318299359805448) (lf 3162371) (lf 3162371))) (node (node (lf 119859250946194) (lf 109963645616186) (lf 972885277557784644) (lf 119859250946194)) (node (lf 12953567408) (lf 7822338320538517733428) (lf 12953567408) (lf 12953567408)) (node (lf 14967062742) (lf 1130534357481406472) (lf 14967062742) (lf 14967062742)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243881) (lf 138001460477984) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 747678904554356756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 94565113888779) (lf 747687705076613156) (lf 13221601413)) (node (lf 1466419) (lf 900825483422728232) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 8855419050058031251528) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2040053) (lf 138002265931850) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 15301640232) (lf 8781505956480817807402) (lf 14161207443)) (node (lf 66524816023605) (lf 9150449846254446313516) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 1117010363788755030) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 765686710423339016) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 12885770304) (lf 972888576092667978) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150566944242804670516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7305604284502109274124) (lf 3506485) (lf 3506485))) (node (node (lf 57728185999397) (lf 85769020833820) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 900822188511789114) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 134701180911652) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 7453232284685629177876) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13422895236) (lf 112157300195339) (lf 7231979450987862016036) (lf 13422895236)) (node (lf 1387139475112869908) (lf 1026932871938015272) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 7896161338824648720460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 5682227753418909384712) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 11543593004) (lf 972874283515314224) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 9150548925446248644652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 855758701360300040) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 119860458373196) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9150422830154240180278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 1130488178931875862) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 7231871351402665394188) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1116994970625966138) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897103) (lf 137999850209318) (lf 62129856897103) (lf 62129856897103)) (node (lf 3285391) (lf 7010456384819777716246) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 84669374922778) (lf 286731)) (node (lf 1062946280693858444) (lf 900814488306286632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 8855419045659984740416) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186156) (lf 1130534360165761072) (lf 16175186156) (lf 16175186156))) (node (node (lf 918828892453707908) (lf 136347898544139) (lf 792724800862027814) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 1117018059967332392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 981901274113589332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 675614717875765256) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 109963377180726) (lf 891817185193279550) (lf 50031738724379)) (node (lf 12953575607) (lf 7379562419573154644020) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 972852293282758664) (lf 3227943) (lf 3227943))) (node (node (lf 125906229436549) (lf 14362329174) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 8043735279319965663286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1130511268944838682) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539277) (lf 6051207677487115059220) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 98959536488459) (lf 107759119400992) (lf 2483101701)) (node (lf 62126769446957) (lf 837769590141796392) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 8043699260418551283784) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 138001863278660) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 136349911810076) (lf 891803992664358950) (lf 1204243)) (node (lf 9076653869361651925142) (lf 810742499382820908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 8855419057754612645974) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 738665112659066888) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 126456320278586) (lf 1071964470836527172) (lf 15944730714125)) (node (lf 4765294659) (lf 7896161325630509187124) (lf 4765294659) (lf 4765294659)) (node (lf 1818844) (lf 1130488178260787212) (lf 1818844) (lf 1818844)) (node (lf 3506477) (lf 7969660049559096819724) (lf 3506477) (lf 3506477))) (node (node (lf 31338833174565) (lf 1032298) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 9150666024534118629430) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 138003608223776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227993) (lf 1071938082556870676) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7231862348606289805445) (lf 918833285130780683) (lf 765702103586127908) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 1080969471201902632) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 8855464086054305038408) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 1130534361910591562) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 16643981352) (lf 972870984980430890) (lf 1220629)) (node (lf 136901614297269) (lf 900814491930394668) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248486494280) (lf 1080983764853407834) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293453) (lf 7453277314084833198088) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 112163608428616) (lf 999910174930747466) (lf 6375596055)) (node (lf 55531042054213) (lf 1116991671688314932) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264549) (lf 1103472078591655956) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424567) (lf 747674506507845644) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128457) (lf 8412490002516081475612) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 8486484160886587736122) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 1103478676869480486) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 7305739396888977145876) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13422895236) (lf 1080980466318344203) (lf 7453367401470543560740) (lf 13422895236)) (node (lf 101716973740197) (lf 981901273039798312) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 8043744298613848326220) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087049461892) (lf 100067638165556) (lf 855785091249979448) (lf 954862087049461892)) (node (lf 105015911211163) (lf 981879285223211052) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 1117019159881777254) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 7305793433487435923464) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 131955086458956) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 765688909446594572) (lf 3227973) (lf 3227973))) (node (node (lf 11068262641749675245580) (lf 864776898818342940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119860459299010) (lf 900825487046672448) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438291535) (lf 1130507971483648042) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359091) (lf 6789149499130388987926) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 882790196339834906) (lf 548899)) (node (lf 1958065) (lf 1035922479140667432) (lf 1958065) (lf 1958065)) (node (lf 121509793800333) (lf 1026926275271098432) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175169712) (lf 134702523285560) (lf 16175169712) (lf 16175169712))) (node (node (lf 647199) (lf 100066027552796) (lf 7453313359374526644262) (lf 647199)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1026937271729553492) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 891787497707929608) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 119858981978166) (lf 972881979022901310) (lf 85232590957989897410068490)) (node (lf 35738356228145) (lf 864790091615698996) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909938767) (lf 1130512367248523272) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408169) (lf 5682263784414951669772) (lf 3408169) (lf 3408169))) (node (node (lf 1026919682161262724) (lf 136354072559706) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126457260597442) (lf 8486466144289054965814) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108016365720617126) (lf 1130522264061280282) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293521) (lf 6125012668180596998164) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 126450682626059) (lf 6979977248) (lf 4630618117)) (node (lf 11215908654132547092496) (lf 1116992771199516712) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 7449731143) (lf 918844283602698312) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 12214255656) (lf 91266445082662) (lf 5570207763)) (node (lf 1515577) (lf 8412535047308448284716) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 8855473100950141190230) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 6789149491433807593480) (lf 3514795) (lf 3514795))) (node (node (lf 120956816408724) (lf 12483280954) (lf 8781560015069509140550) (lf 120956816408724)) (node (lf 13624713411) (lf 9150539922645040398388) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 5682272791614206427148) (lf 3244337) (lf 3244337))) (node (node (lf 26940786663433) (lf 774704900767809564) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 7822284280641524072506) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 1130494776941264932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 6789140490831622602772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 7453277329477995986980) (lf 581639)) (node (lf 12148170899) (lf 954873077803057192) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 8855473093253559795784) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 134706147213392) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 105564659515436) (lf 828759095439196208) (lf 10182981059645083369476)) (node (lf 1116998273120780468) (lf 918828890439909420) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14564384969) (lf 1117012562812010586) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 7010591485112017682440) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 125357748158536) (lf 130849266532432) (lf 10625612834976808796176)) (node (lf 97926681115943860034904068) (lf 1116991672091082804) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134550210374361710628) (lf 1103478675661520916) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 6125057699778824273932) (lf 3440955) (lf 3440955))) (node (node (lf 89464347826477860678582280) (lf 8412526031313100505116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972888033719779464) (lf 1026922978078392378) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676909) (lf 1130507971215212582) (lf 15906676909) (lf 15906676909)) (node (lf 3228009) (lf 882786896194338836) (lf 3228009) (lf 3228009)))) (node (node (node (lf 614411) (lf 1080983764853276683) (lf 891802891542118436) (lf 614411)) (node (lf 1098979476296319140) (lf 1026938369496236072) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531270608053633044) (lf 981896877409255500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775325369) (lf 5682263782215928414216) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856606773254) (lf 112162266251316) (lf 8781532985775163473976) (lf 10256632915856606773254)) (node (lf 9224227823600260169882) (lf 9150666019036560490540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1117024657439916144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 882780300735184904) (lf 3244315) (lf 3244315))) (node (node (lf 55528894275619) (lf 119860995244116) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 864791191127326774) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365639) (lf 1130514567211335702) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 7010591487311040937996) (lf 3211591) (lf 3211591))) (node (node (lf 1351104630041640972) (lf 954848891365916700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860459299010) (lf 9150503900445091135552) (lf 119860459299010) (lf 119860459299010)) (node (lf 16108085478) (lf 138000118448170) (lf 16108085478) (lf 16108085478)) (node (lf 3506547) (lf 882787997316579350) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 868363) (lf 792724797103849504) (lf 1597573)) (node (lf 1564839) (lf 94566456066088) (lf 1564839) (lf 1564839)) (node (lf 1062962225558880396) (lf 1035933474525855808) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 112160655638556) (lf 828753597881057318) (lf 3288473613)) (node (lf 101717107859607) (lf 8456585256) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1035944470984310868) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040449) (lf 6493992579054663139336) (lf 1040449) (lf 1040449))) (node (node (lf 102265051635858) (lf 131953610063926) (lf 891820483728162884) (lf 102265051635858)) (node (lf 4362477601) (lf 8043681235024925491252) (lf 4362477601) (lf 4362477601)) (node (lf 12913288357382577569822) (lf 1130522262853320712) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 6272559594774731063308) (lf 3195179) (lf 3195179))) (node (node (lf 10846928731713944436742) (lf 136354743648356) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 137999715434528) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 693635711844433940) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 8456044555) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 16174686381) (lf 1035930175722176552) (lf 16174686381) (lf 16174686381)) (node (lf 12396576851988690042896) (lf 9150539933640156676168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 13690830888) (lf 792726999885283370) (lf 12013707411)) (node (lf 35737953558569) (lf 7084387488397454164012) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 1117010363385987158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 7969741112153366380552) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 117660629778496) (lf 1071965570347958342) (lf 2214846491)) (node (lf 14161600707) (lf 8855401024664405458996) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1130514566540247052) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 6125012663782550487052) (lf 3375413) (lf 3375413))) (node (node (lf 57727112241161) (lf 900805692213231644) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 864793390150582330) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1130507971080994852) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 7969732111551181389844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 105560230330379) (lf 7010591500505180471332) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 1080973869248479272) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 109959619362888) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 134706147213416) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 117659287601196) (lf 7969876242132420296752) (lf 117110136283283)) (node (lf 136352328261812) (lf 8855392013067104190508) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711885013) (lf 125352782151780) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 828737105206640648) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 7896044233139708969014) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497681061) (lf 1130514567077117972) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211583) (lf 7969732107153134878732) (lf 3211583) (lf 3211583))) (node (node (lf 10994736873683535806474) (lf 7084387479601361141788) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 1080966172667363386) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 134701315129382) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 909808493958610964) (lf 3457387) (lf 3457387)))) (node (node (node (lf 81000833945388945089052676) (lf 1117018059967332363) (lf 1071946878650482724) (lf 81000833945388945089052676)) (node (lf 1098979476296204436) (lf 1035947767908483112) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 1080976068272013388) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 6493920521460625080328) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 125356405981236) (lf 909828286778523704) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 7527091336166825705524) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224362949183415074970) (lf 1130488177992351752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 891787499989942280) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9150485880549023481910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 1130534358420930582) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342663) (lf 7969876222341210996748) (lf 3342663) (lf 3342663))) (node (node (lf 95119232770189) (lf 1035913683316555804) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 8855392024062220468288) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 1130507971886301232) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408249) (lf 82470352060438) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 855768595756744730) (lf 548869)) (node (lf 1062946280693907620) (lf 1116978477951549468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495237412451287052) (lf 9150548936441364922432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 1130525564072607792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112160656171140) (lf 8456585227) (lf 6789194543922755797030) (lf 112160656171140)) (node (lf 65425170161703) (lf 1035953265466703912) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406036) (lf 8043744303011894837332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 666607518621007880) (lf 2056413) (lf 2056413))) (node (node (lf 14362787991) (lf 12080627764) (lf 7305793463174249873470) (lf 14362787991)) (node (lf 11732696719070832541726) (lf 819754096684089396) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1810645) (lf 1130494775062216712) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 999873890375827464) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 14362165334) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 9150503894947532996662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 1130500273828397082) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375437) (lf 1071933684510752780) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 1116978477548142603) (lf 96764002959392) (lf 1089541)) (node (lf 35737416605737) (lf 1080962874132037672) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 138001460822078) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 126454307012636) (lf 7969876236634862157862) (lf 3288604689)) (node (lf 135802505322647) (lf 7822230229749414133804) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653084887) (lf 1080980467258097748) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 7453223270889304653832) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 116560715481146) (lf 107759119499332) (lf 1286173)) (node (lf 106115624272048) (lf 7896125296833490157620) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967087321) (lf 1103463281961631756) (lf 14967087321) (lf 14967087321)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))) (node (node (lf 15503646887) (lf 15436071014) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 1035927978309894198) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 138001997414432) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424599) (lf 855765297221861396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 1080958476085461003) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9150566955237920948296) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1130525565817438282) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 15435874344) (lf 882798992432857130) (lf 12013756563)) (node (lf 66524279119913) (lf 864785694911365164) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882121) (lf 1035947768177016922) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 8781415865796572561416) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 131954281152576) (lf 999910174259544138) (lf 4228112411)) (node (lf 1613893) (lf 981883683269722164) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 1130485979774369812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7969687071156861091852) (lf 3522869) (lf 3522869))) (node (node (lf 57727112224777) (lf 1116978477548240924) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 918836587021303866) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545429098538) (lf 134701181108260) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 747678908983590932) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13422895236) (lf 1080976068271767563) (lf 855774096133701668) (lf 13422895236)) (node (lf 11363446580124630417428) (lf 1117004865827602472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 630578716770140168) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 131952938975276) (lf 1071953475720249392) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 963864886713696300) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 126452293779558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7969849198544423469064) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 125358016593996) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 837769594705231926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099004218327990436) (lf 137998775877654) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 8043681241621995257920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 855766396733489174) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 6789149501329412243482) (lf 548875)) (node (lf 1450155) (lf 954857684640038952) (lf 1450155) (lf 1450155)) (node (lf 112713566560397) (lf 9150566950839874437184) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 1103486374658949176) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253969) (lf 10469310492) (lf 7010591501604692099110) (lf 253969)) (node (lf 93696104703966975552176150) (lf 125352782102568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8855419056655101018196) (lf 1761367) (lf 1761367)) (node (lf 137455329968348) (lf 693629111553441800) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 50031738740763) (lf 112162400469046) (lf 7969885257028256448574) (lf 50031738740763)) (node (lf 12819325111) (lf 7527136372163099492404) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1130504670667014152) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 999873891047030792) (lf 3260711) (lf 3260711))) (node (node (lf 810742502000967812) (lf 125358956118106) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 9150539923744552026166) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 1130512368456482842) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 7305586274501646270484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 100059182333963) (lf 108857020432416) (lf 4630585349)) (node (lf 62125695672337) (lf 864791188308672552) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989323) (lf 8486421118188385828936) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130522266879852612) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 10470015004) (lf 8781541983078813581350) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9150566962934502342742) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 8781388844198808289288) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 12483117114) (lf 909835981749305414) (lf 18143888187405)) (node (lf 5033730115) (lf 8043735278220454035508) (lf 5033730115) (lf 5033730115)) (node (lf 1818840) (lf 137998104789004) (lf 1818840) (lf 1818840)) (node (lf 3522861) (lf 8191020978444014092300) (lf 3522861) (lf 3522861))) (node (node (lf 22542605918217) (lf 136355548954736) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 1080963974583681078) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 16442523680) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359067) (lf 6125057704176870785044) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1026919677798285323) (lf 8781415881189735350308) (lf 73735)) (node (lf 12282405043) (lf 1116998268757737512) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 138003608223824) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 1032232) (lf 999892582744703018) (lf 46732801187861)) (node (lf 136902151184567) (lf 8412634126500250615852) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 119855224012890) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 7969786148149640167432) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 116561655005256) (lf 1071967769371410506) (lf 6375858207)) (node (lf 55531042086981) (lf 98964503085108) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130493676355878932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 855760899175350284) (lf 3522871) (lf 3522871))) (node (node (lf 57728185999369) (lf 9150359765465805717532) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 981886980462428218) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177933) (lf 1130500274633703462) (lf 16175177933) (lf 16175177933)) (node (lf 3408231) (lf 828743700665794580) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106507) (lf 1117009263874179083) (lf 882795692287361060) (lf 106507)) (node (lf 101716973740181) (lf 1026937269984591912) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522516036) (lf 9150548943038434689100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1117028512710705334) (lf 7453115184498247565320) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7305793459875714990136) (lf 7822230220957683957892)) (node (lf 1126004372998078634) (lf 8855464070661142249516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558295504352788506) (lf 1117024657037197418) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 7453367386077380771848) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 7896071254737473241142) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 1130500273559961622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260741) (lf 7453277316283856453644) (lf 3260741) (lf 3260741))) (node (node (lf 1351106279510458404) (lf 9150485866255372320796) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119860459299010) (lf 7896125303430559924288) (lf 119860459299010) (lf 119860459299010)) (node (lf 13503521126143666995278) (lf 1130511270018580522) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3391859) (lf 747680008495218710) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 84669375315994) (lf 77978150488493595035746308)) (node (lf 1400999) (lf 94565113888808) (lf 1400999) (lf 1400999)) (node (lf 130305886822541) (lf 8855464081656258527296) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 138001058168888) (lf 974947) (lf 974947))) (node (node (lf 9961593097067841011718) (lf 102265050841116) (lf 828753596270444582) (lf 9961593097067841011718)) (node (lf 105015777091751) (lf 126452293746728) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1035944469642133588) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884494345342271550) (lf 74772159660040) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 102814874558611) (lf 125356540198966) (lf 104460584615998) (lf 102814874558611)) (node (lf 35738356162593) (lf 9150449850652492824628) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 1130514566271811592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 666609712812425228) (lf 3457321) (lf 3457321))) (node (node (lf 1026919682631049348) (lf 14630764634) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575462789314) (lf 9150548930943806783542) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870067985174806694) (lf 1130525562596212762) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 7010456383720266088468) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 131948911853575) (lf 118754235842592) (lf 4630683653)) (node (lf 11216124826914660876304) (lf 100064014286888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7449862223) (lf 7896161336625625464904) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 134703462613062) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 12482723880) (lf 972868785957175334) (lf 1812127763)) (node (lf 35737953558581) (lf 8855256905078282829868) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 7010510420318724866056) (lf 3547567) (lf 3547567))) (node (node (lf 120956816408716) (lf 109964048269376) (lf 972886377069412422) (lf 120956816408716)) (node (lf 14161584323) (lf 954862085505450036) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 6124994649384040972300) (lf 3260721) (lf 3260721))) (node (node (lf 57727649128487) (lf 810733698323644444) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 7896071256936496496698) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 1130496975964553252) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 7231862348601457147924) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 98964502642699) (lf 7969786163542802956324) (lf 1122313)) (node (lf 12550856883) (lf 981894675969933352) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 138004682096720) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645553156100) (lf 109962706092076) (lf 8781478938181588418608) (lf 10182981059645553156100)) (node (lf 1116998273120780468) (lf 7896161321232462676012) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16711885015) (lf 8855473108646722584676) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 7231952413996934955016) (lf 3260687) (lf 3260687))) (node (node (lf 1297071879269629968) (lf 126457259802696) (lf 999917871512141912) (lf 1297071879269629968)) (node (lf 112713432342723) (lf 7379535399074901999670) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603336999258325028) (lf 1130500273425743892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 7010501415318493364236) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 810733703289798684) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 1035930175990972474) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906480301) (lf 1130511269750145062) (lf 15906480301) (lf 15906480301)) (node (lf 3359083) (lf 7969876226739257507860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155085) (lf 1117012562409111563) (lf 891802893152731172) (lf 1155085)) (node (lf 1098979476296319124) (lf 1080981565829988392) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531272257522401300) (lf 8855464088253328293964) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437720) (lf 666607513789169672) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 891813886658396216) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1080958477025542188) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1130480481410842632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 891787498379329544) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9150449851752004452406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 137998776270870) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7453313345080875483148) (lf 3227975) (lf 3227975))) (node (node (lf 1351106279510409228) (lf 8043744272225569259548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14631395522) (lf 918839885556187200) (lf 14631395522) (lf 14631395522)) (node (lf 1974385) (lf 1130525563669954602) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 891795196571336726) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 828753594659684384) (lf 1335443)) (node (lf 1958055) (lf 819754091852234792) (lf 1958055) (lf 1958055)) (node (lf 1062970472097464460) (lf 1035933475868033088) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 138001460625470) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 116558702215196) (lf 8781478932684030279718) (lf 5435957261)) (node (lf 135802102669479) (lf 1117024657037197352) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110882003) (lf 1080980466318524500) (lf 122610110882003) (lf 122610110882003)) (node (lf 991345) (lf 6789140484234552836104) (lf 991345) (lf 991345))) (node (node (lf 119857237680274) (lf 136351656640566) (lf 7969885260326791331908) (lf 119857237680274)) (node (lf 106115691389105) (lf 8855337974269622157364) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382309134366) (lf 1130525561388253192) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244331) (lf 6493920523659648335884) (lf 3244331) (lf 3244331))) (node (node (lf 10847144904496058220550) (lf 15301853284) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453701) (lf 981884782781349942) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 137999849668640) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473749) (lf 7969687075554907602964) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 810742494416699403) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 16174817457) (lf 102261695397928) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 954873080621727816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 134703462809670) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 14227767336) (lf 7453313361573549899818) (lf 14161191059)) (node (lf 66524816023607) (lf 7379562415175108132908) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 117656200757334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 747672311913824264) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 119859653066816) (lf 972886378143219782) (lf 2214846487)) (node (lf 15235342531) (lf 963869284760207412) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 134699570298892) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 6272586616372495335436) (lf 3391797) (lf 3391797))) (node (node (lf 26940786647049) (lf 918820090991149084) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333810761) (lf 8855301948771138011194) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 1130511269615927332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 738671709728833556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 105561572507659) (lf 7453313358275015016484) (lf 79791760605864921497911300)) (node (lf 6863008549520194945170) (lf 1117002666804314152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 9150666034429723279432) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 138004682096744) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 119858310889516) (lf 882802290967740464) (lf 99516339626117)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 8781478916191355863048) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 13422805064) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8043618185729653817398) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 134700107366420) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 738667311682322444) (lf 3244351) (lf 3244351))) (node (node (lf 10994736881380117200906) (lf 7527109337371195686940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 58829979623499) (lf 102263037968442) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 137999850012710) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506539) (lf 81370840432660) (lf 3506539) (lf 3506539)))) (node (node (node (lf 81000834017446539126980612) (lf 125352782102539) (lf 6789167522324991524902) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 119853881704488) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 112158642618444) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905573990584) (lf 6789068426640514777096) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 118209782145171) (lf 126455917625396) (lf 972878680488017976) (lf 118209782145171)) (node (lf 69823350956087) (lf 8043600170231632674868) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810651) (lf 137997836353544) (lf 1810651) (lf 1810651)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 136353669906516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 900819989488533558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 137999044313114) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 882782499758440460) (lf 3408201) (lf 3408201))) (node (node (lf 97318390243469) (lf 8855473069064303984668) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211025) (lf 1130512369932877872) (lf 7584211025) (lf 7584211025)) (node (lf 3449251) (lf 972859989864153110) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p34191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0401080b907ee354409a8ddb0252170c4129216a50f1a9c37e8154a4e70874942927b1ad649cc09f8d9ea50b01cc10c8dcaa4e708746b58051054a4a0404b86d10daa1a9c35586fd0dd2367c93980510d0603d413f83110626055a941c5c31bb54a063408431086a49fe6ed919b1bb149f60288097244e03f293dc0a3013a341c8fc8d32a4e702b405b9272a4f31a0424784970a4a378293bc80d0ea149d630185fd1ca549ce8e68d82a4e31a048cd8e389847308c34c8c24a4df04fc0a28d7ea4db00ac02d526b9bb615dc71a46c790121b1a934d1e7046d499e3408d831b2215dc8cd8d8ea4cb38e491e8e4ea4c734ec91e8d40a4c3154c8fec62323fa1f0292fc5e30bba333a92ec0430109496e039805302c2490c0ee870b24b3202438e5225a44a1c3292bc053248549562ef8ccaa327376c68b92430146464a929c09700fa1b4440386c4a4a300e4042524f8d062f6c2ef8bd693ff1a0c3408cc917b204344ff524d8d0e00e401d8138a43f10c421a8e348efb1df4359c0970d661b6a358c7090e221a9c35886b90ef6487a925c6d5012d492604b86d10daa1a9c35586b90eee487e90f805ea48f1fe43bb524580a601546ec524382c2067a920cdff247f15dc198838ca47b1a0491dc4b70a4948e63408431086a48de700919b1bfd48d68cd8e3ca467363c8cd8d90a463016c00180f4a45f10ac68d522d8076018a915d227012d488e9118096a4531fe437452278dd248963fc86d4a4471b5c910d18b01e91ce63588738a43f001c1c4521b8b8635d290cc07100e63612906c0ab0146346a900c8070dc9479604b91e50d711bde3f286f6a3df1a0c0ec8a430bce28f250aca17143a179c50a4e198d060c7c14b8310854b486c70c82a50d0a089410c8206a3c7014c341809723d21b5418986ab06221c3413f819c9c3308746d89219054a07fc706920d1a4a07f46fd8de700a6480403981e30d0647bc70c83110626478a903d2070e11480690c82a503fe3834021821d1bce06d4900520da432010c0314e19a4320a940ff8e0d036a07f46fd816100a6029c0f1827f033a48343848d7d0d4e0a643988e19063608d290ec8070e114866152821323c11cde07a87370dc9484e40486f2a3c31a1410c8208a3bf201c3b94439812e1bcc40486d2854b36c48ef82191bf610e49029213054a379c0b0827f1b6247bc70c91e12432486e1098e0ca433014c0d9831b033a054438488070df9485e0a88097242b479437e51e1a3c236c2909c439240a18ec3179211843a0aba8efc127241e477c6cd520f8d061a0409052058d0647c68f883109b931a9c35c805a9053025c36887378d4e1bf40a94439905208646fd80730d0608741098de71c1a07940f38dc91a8a010c0428127240a0c441898db108724802357c0b9020110e60da80a723de014c0a886fd0e021c0c35386ab0d5e1b4435e8737012e018411c84391cad4836029819d0e121a9c35c80a323de4834001805aa41b014c0da80f5033a482e37587e50e1d482607a805b0dca481e40386b8a40b0a5c6f38829043237ec34182131c1a07940f38dc91a8a010c0318d25036a22dc0ec88c8a4071bfc36ec8090db948060318d24905320a410e82131bce38340da81ab1a4a37248ffc03d00c547f640687eca3f71ac43884829943a20a434e8a0aa3f300e403147d990161f62414c82923e3084c1944829862620a441591f1063e38348f1d1e31cad47de14c8100a3eb1c4404b86b10db1065e341868123d506460c8801b032d47ce1e88068a3e336c48f7c6830d0204f409f8d9b23d635f28f6c161033947ae0608124a3d308d48f3c0970e62479640386d0a3c71a0405582350e621a9c3688097084a109c8ec51e18152395a8efc127025204ac6b18d4523bb010404251db8d0210cc21791d99c82466c72651d794361a6450e51d5803a008c0c751d395f2474634d8af4a39f1a1c31c862706d212128e6c6830d0204928e5c69f15ed1d3e32483630a1a121235bc6b70e9d470e8e1875090071924269867a82db05ac0b6864289bf191426f86768d6b1ad440151c98ffa1cfe405873ea38f192c1278276a38b199c32282cf0cf51d264068748a387203439e51c1889611c23f8c7f10c451e763ff879ca37f191433c51bd8c8a198c33c831f0c251d663db87bf0eb146ee3cc87af901a1eba8dcc68d0c1946de3d984eaa36b191433b51b389321e643d2c80d0f4946c68d586428e831ffc3a051af847e0c928d6c44f09d546ae00f80210a8d46a631b862922dd469e26191a5889211ba8d1c01900420de27becf7d03d643728d0c2f104320bca8cfc4b70962032a8cec33b07dd466e19d83f6a33302e40735197a32e3c141d48ef8a32f463c78483ad1ded4656073801f0329464e11b91918e12201c39842f38d060bca8c7c3bf074e3bf28c6c77923171f94375518984a209d20b3c16702d2190a8c3c60d042a1852232c0bf08c94616284841e8cfb198c33e5183884a11028c0c0b901d145fe28484228cff138433f517d8bae1a3a8bdc6450cfd45e63418bdea2ef201c3c751758d0e14c28b9cd1709ce347a8b8c18d030a00928b7c5110d1d45b63fe87c390161f0a315c6390c56175c8b5c5090d1d45a61ef84eea2cf032408f51658c7a18cc2c99163843e16328b0c45708b200928afc44f09d145760cd82bd03a1) (ReplayFast.packedGroup 6 0x6d4968c1bd1c154b3e02781af005a016a966c2e106054b2e93d8734a593479403052c7814206d490452218fca1c0c0a94d51805200ac69992211aa14b16027802f077a01726dac6811b694b0e04b92c1814202946d552bf862e08e2904c04f24621ef4388819d002200149045231809e1b043769230a3b710dc8ed5225a44a068295ec6810d062e7c17e8b5ea57736a48cd8da6a5731f943b05215812e48540ab52b79bfa0a146b74737827e483c3408683024a02b409387368e431ef439052b3a566366a953c165254d4ad62548102a5670b846fd476d8ff21db2958c16504114abe05c91f6a55b1ef437c49f18d3227c2955c6d3012d45de04b844322ee1b42954cdeb05c237f2953c68303f20782952d28502a1481634c8ce099b7013c04c807b00ba2d2e93d86c896770b840ed47b180e6076a3a6c7b1012d19e60798b4b0e9a19e23a9c80b0ea524be02780a1027e054407a92290e0119e63178627135a1a6433c491b81e6232459d8d87123633f40e481b51b12360c14b8d8b064a24ba48dc91b245a352259dc91b1a9248b44648cfd19b62cec18f92049677336c079863b0c5e2cec3a682ac9677232459d80f311920a74902528f8f2e1d94367525d8a2e26b266dc21319b548166c481cf1b31336e6c5892f8d0624ba366c7210f7a1b32612c69b184930560ff925c9237246c5a5c9ad0d3a2512359c6b30f2d2cee6c181bd1b3124be4d6892f05fa251248dc0f312361d36167874c962b24044bd80cf1151246e07980cd12362324313862f1b12240416386798cf226aa48dc6270c760b2c13b47178fd61c5a412c019007204ec09147b18fca1b5a079c7b101e6246c18089ac901f1a1c29646b58d6a1e823d8c683125d1d46341831f062103ce341892f12364a9c4a280f3240a0c8a079c8c90c6e18bc079831f043a088434b819b0b1e2682079c75101e6362c4078dfd0d021a0c09281210d0e007c00c80bb0f62063a407c22506491ec60ff813a8ea30b443a6d28f13591a5e4128dce81e74a9c46486270c7603cc13a827b0d2e1d34696831f1b02361c0e08d988e9b18ec313827b1a5a362a34bc2db05a22512079d2a71192189c31b86850d061a5c0798311162a36f40bd856518291a5e46482b912010a3640587b081e726b432d824d1192189c31b86850d3203cc17287510eaa20343ff873d0e9a098c145817b036206ac146856519b50a36313862f0cf2389c18f8e0a81e726b434c8b4d0cb6093446486370c5e0b943aa875b0ffe1d9c3a6880f051a0a2c079819903362cec5a586970bb6163a59dc681168218bc31c85130a2e4a9459d52a78d3a26b2952c4d709754a8e914871ea5431b6404b529f9b16065c6b8479b90161e6a94dc24904c945e612482e496eb0c4c3418b75253645e25bacb7505f20c046124b7597560bf45ba529d8d4633c294dc2ff16c54a663428610a52f1a7c67852958492098a949ce1d086238a2944c68325114a3e34c89aaa513078493ac01f239949be0ad81e0a45f1a8467952218d021a0c05d8133024545ce126830105c91c6e11082a5043a1c6c9444e179b0a170c6c8471b843a1c6c0d981cb1bc91c6e10e871b1ba606dc70b4e53a2e633f238dc71b044220926dac433085e49fa6a5c1bf1b6934b605d91cc9027204c6a58d29025234b26a5c12f02563522409cd4b1afe04b4697471b84421a9c38d8813142f473450ac01900c527fe6d4813f1ae9204e031801923ee285238dc71b142e06d4409471b8d4e0a9410c883513fe1c6a50ad26f1aca04f46b349ff854a086435388350b86066434086370c5e065c50a8149027a36b467f8525096e06d44ff4a1583321a0431b862f19fa36440da919b13ff165c50a48359b4204f409f8d85032e35b238dc19900a61a0431b862f0b861c6c0da8a15143a15b42cb85df2336464a38dc68119f6345c0a283f719fa00848e646a7844a1a9a2f6d22100a61b5c38780970bda068a355c8070e351a9e152882500a620d405386ab245e4a3c03a80970da21a9c3c78063104a08741528687003200e401d91cd02764a4c34286370c5e183c2c792751b26394c2b889fea527029c152860300d60e74221528f8d564a3c03583cf22e94a3e412821d054a1a1434086370c5e165c308928f07ee4a4600e8062a51f39149358603152606dc725522f885610c421a8e390d0247be8cd8e448d5720d415288250d5648bc1528825106a1aac05382191a1201cc6ce8813836e348a355c1b510261aac46785eb1191478e3408df3233637c2355c1b5014e014c04b86d10daa1a9c35586b90e1a016c46788c9000a179c0cf4d9d80a6025c36a86ab0e1a1b4435387310d06058492191ed23c615b413f91ef06222a7418985e3047120d64128053054a087434086370c5e36749068cff036a4a3c6d4919b0b2e369c21a8577106a2a4454b82190bbe36848f79268a51f014c03a8431012e1b4436a86a70d561cc4386928f04323682947c0530d06170c8f69243153a09fc2f18311062608e2946c1610aee068a945c7f90e194a2631b862f0b1e28526cec0630d0e006401c803d007647348f08d2f026e36746a58d7f025a07ac0d589b4a50b1c0493dc7f90d7949ce3408d1723363452936c053036a49b2412c2a5043a1a0c93d928524e60a6418883130432372c08081971b06367c09e92810d0e)) (q (ReplayFast.packedGroup 6 0x13c04b86d10daa201c3fc878f0eee24bc715927116eb0edc21e492f809e24bc1c383a51c59088e4078223267a2dd49a68e3496eb203c36c8223267a0b84218842507c22dd410f8e5696eb1a0c17b863b0c5e2dd410a921f2646379c91e828505662d8a5bac2f70c7618bc3419331247a0acc5ba832517794cc617b86831bfe369c1929183862e2ef2111c6d9028e203c038804f0d02025c36a87f90dd2088c8c192f11c6a48f49988d74a307088c0388147009e025c36a87f90dd2203c3408525091e4cdc10f935323064be471a923d1ae94cde3408525091e013c9919329816e03da8c1c681101e149424786d900e2051c02780970daa1fe437486d310121c7436888070f1e0b84289935302c2077c1ef92f92646085496985f50bee460c992d2651aed4b4e027856d25a64b72991ce41247a35f297cc14700e24cda111c6d900e2051c02780970daa1fe43bb880f0d02088c9788525091e0c64991838a86330eac722422384460c6410f8e4c86331b640388147009e025c36a87f90eee1b4c404871d0de6203c34083e3043e14942479349070d088e99286d900e2051c02780970daa1fe438686d1100e1cc41118e4d1bb638040da92430ada0c642fa42238db201c40a3804f012e1b543fc87770da6202438e86f30da2201c39881d705ee203c34083e325f21494111848f071a15b42fa85f71bbe38140da92bf1b554c9699282151c994c9636c8071028e013c04b86d50ff21ddc36988090e3a1bcc40783e325f2085472b52f9809e1a041d59344925f0eac21e46d9828e203c03886d907ba24bc6f7821b25f24c2e98591d89bdf0f748f18dd7884e37d2497c6810a4a123c1fb83350656466c027892f042e086c10780970da21b5440387f90d721ddc9948dd7269e37626ebc04f070e0e341d285771bad24be34083f7066a0cac1f983f907ba478c6f7892f074a1dcc403878f087a37d236cc80f26261b649a6921e8db3051c4078071009e1a0404b86d50ff21ddc37486d9042e37cc9928df1247a4cc46b65325842e0cc4497c04f0d0214942478387075637d236cc92f101e4d1c1079325101e051c038804f012e1b543fc86e90db24d4e02786811bb248f46b593318a4a02dc24780f68db3013c04b86d50ff21ba436888070e620bdc340863b0c5e1a0c292848f269e48f41599351036a4cc40f081e3046a08dc5ba85dd0bbe1b62998c6d50ff21c3436888070d72013c011815b02ca067c0ce856d050a0e546b4839d26614d4602792b701f635ba9a7c6d50ff21c3436888070e62013c3418dff036a4d3c0f181e1003e056c0ce827f050a04046b9534f846a0c5c6d3532580e2051c02780970daa1fe4386877707064d3c6ed926b1c0206d40cf81a1002a09fc142838d264a35d29a7c071009e025c36a87f90eee1a04198933f0a4a123c1c383ab1bbd4cfe198804f012e1b543fc87770d0215dc99f838ca69b1a1c340934ba67214929a3c071028e013c04b86d50ff21ddc3408df31b964d1c6f8923d269635b29a3c577263e37d2497c80f26260bdc31d862f0d0637ec72682171bce4d1c90f83e1247a0acc6be8b75016e0a146d88b63021a24ba9a3cdfb042e379c0a38071009e1a0404b86d50ff21ddc9a38e41247a35f49a5c525016e0a14247927ca68f0cc49a393498756395a9a3c04f0d024d161c3933f891e1492989c21f028e0854989933f247a086c6e58deb1ada4d0e0da9341850a482299fd33d1c6a109471c533d885a109c7225313828e01c402780970daa1fe43bb9313267a1a04292848f028e01c491e821b1b964cdc6b6533d843637c2989c6810a4a123c027931306620e1c1d5933b843637d299cc4a50a614cde05b828524f92f7634286830c0618445f185e717b94cd66f08e5b0c6e18bc3418e3d0b2e4cce2bb8bd6a66300b402f532f8aee377a996c0a51cad38a61528e28a657028c0528e04a653013c6f38e411c1a38cc0da802f074a017a993c02900fd4c9624781069c9715c472546d9812e1b643de87e70c0217c2991c56f1c954c8672686370c5e1a0c9904d9d836a3672990c59724d62f6a98dd31b0da14c7e212804f06620eac1c452ef814610cc2b992eea6234c4404b531d836a4b7298dc8070bea1cc418cc5f7063208e2973cd3d0412079c9735319870e4c5e2478102a62b079438d5313843637ca988c6d524f6017a987ce5b092e35f2986cd7d1c5202dc1708114a61710ac93853098db6025a978c2e10d064bc2983cd7d086235d2982d1e3086237ea8ecc68123b14c0e8f184e71bed4c0634a83068a3b1a5428e52ff87f20fca97ec3ab00b94bee02780f69c2f19e470b8d9a87d7170c1f552e1a5c237da4fdc6810d2a139c4fd52f9886a109c72b52f787161dcc97ac8070f1e110a979d27b0f254bc62e1869317bd0f8e1708013002a04541f181dea5df07341d89249809e4922976d19b1c8d4bae34e8ccea43f487c720842d1c994ba63688096a5cf0c5c1708abca5cb1a1430a52e3a43236140b092dca4671a042178433246548d691a8e46a5c31a54273851ca5bf170c5e752dda3ea067a96dcd7d0d0218dc317868303be2f5c38e85971012466c3698d750862025a95dc681086210d495d47ef90161fbc31152d985fa28b295ec6810d064af417c82ff17a54b5e340868316e230441808bb8a5ab201c37e8156a5a7) (ReplayFast.packedGroup 6 0x1c402780970da6202438e86f30da2201c3c786b904460fb4342861125ea0eac99782e103b54cbe5ec8dfaa60f0fb434292a90c220e0c1118071009e18dc3178597260e025c0a38e29266e37f2983c3830c5e18dc2cb86850c220eac34086d10daa201c3fc86b90eee1c3436c848f0a4a4c1c99793378c064b52997c48f009e379c98781b500be00140ce827f020d4c1e1c1862f0c6e165c3408dfd1b9e383470386950aee332a954c22107da087c34092a9028e3704292848f26894aa61d58071009e4c1c04b86d10da6201c40486b90de61c74954931705c237540da8060a62f0fb4342861503b54aa6038804f07da025c36a87f90eee1b4c40486f303ae088c9548115015a004c05b8387262e35ba983d3070756086c994c071009e025c36a87f90e1a1b4c40486f30da2201c39886b90446372c6f681b5244e017c2b68003000a17d408a819d0bee0be411c530787da086c6f54ccd9c3a170c66641db844601c402786810d0604545e880030022017c11581daa5eb1a0434192a91c1a2f3c5e992ed8bbe2f4296fce07092e35ba96ac68119a633342f38cc8a44b0b8451d43ed84220fb2727c6810d060b8434a8bd29c7b123c0278df1096e4ca46b64e3b8d021a0c71e8df71cb6466c17092df1c8d38ae19883ea9b83051c0a48e2287db084c1f64d3ba47a14b25cdd225012d0fb61f68b9b1c3d2ba67148dd50d0218dc3178683070615dc2cb8cc7179a332c2ef820f199237b411e81d915d12e6e1f682230d0218ec31781471a76370410a8e2b1c72466c91e82b3260e4af471d9281050a2e7c2f58b9a9c774cdc37292d51b6138ae21a8e569b831a0410a91db1cb610d421892ed25e934ee0a383ed00e2013c7158215012e1b543fc87770dd2395c99793531c560fb40a38071009e088c10a80970daa1fe43bb8e57265e1b4440386fd0d721a04292848f0c7618bc97c8d3b247a0acc6b392bd02ad34ee6d38153259e049c0958dc1182a34ea715c14700e2013c1f68215012e1b5c3f287bb1cae393c0a3851d84461472497c12b13f50fb671d8e2b1baa203c1118071009e1a042928215091e38a449786810c6e18bc1c183ab0db215dc2cb877319960fb466352c990121e12715ce2b1c77109c2158425042a4762715c80f0d0e1a0429293390d021494247821500e2051c02780970daa1fe43bb86d90da620243c2871d0de61b44403878f0d72376472092f91ae612a471d83c1087a0fe471583f31c6938ae11180711c560fac96446d9809e0eac36c533d8d0210a42129234a5eb1a043418e3d1c821a545e982e12593083c6f85227809e025c36888070d72017c00292dc8a431a542904e2b828e01c4027800707c6017c6f881af254e3702710cde7147b15cc72f46d987060e1c1c5832b06624cc49358e4c87db177c97a4223a582088c1f68681101e149434393391c71088e11186d9043e38a4215821d14791b661f68681101e149411186870db238a42158a3d04264ce45eec6850c2218dc3178dd91bfe165c0da8603153128f61f6880f0d021494247822300e2013c497ce1b247a35c405b81450db7025c91380f68db3088c10a83ed0d02088470d86d92336109470e46d987da203c3408525044601c40278dd51c3637f40da923d094a35c4710814507824b221f6c22307da1b6410e8e1e8db30fb436c83830446203c038804f0c6e18bc34186db1c52165c21a932f0eee1fe436a8097027a043c6d18d9f0aee06d451e46db87da088c1108e1e87db1b64340880f0a4a123c1118071009e109c1d583ed043e38a410e8dfd0c06110c3c987970ff21d943bb86db0716025c0878bdc87db0eac21386d90d02203c292848f044601c402793451c5224bc08780971c560fb2497c62f070618dc2cb892f26794d161d58427009e088410d8ded1baa37f40b081b5268a0e1c1958331266238729a2c7730ef6201c3de878f0e22110c0cf85f70ada17d236cc2110db14bde26a85309b5715b497b46d98446203c038804f042a38a421a86d9265e1ddc3fc86d5012e04f46d5532f886a0e0c3408525091e013c997832b06624cc4935831907154cc634083f6a65f10d43408525091e013c997838c8db3088c10a8e29086a1a044078525091e01c402783ab0db20fb49988577012e04f46cf5331809e203c3408525091e088c1c182151c520eac36c83ed086a18bc31b859700e24cc499ec435249e4bda1f6c43507061a0436886d5100e1fe43c78777087a0e1c1c583f906560fb493546d98756088c1c182151c5210d431786370b2e1a044078525091e01c40278331070e1dcc3bb88070ff21e3c36a8443087a0f7c36c9331821e025a36cc5f70d062f7c2f186d895332a4c54c85e715414c8e5488a930bbe2a5a715c6d50ff21ddc36888070f1e0eac98f85771b9e2f663018442925f15dc5ee8dce8db31a0c9278bd884474b0411183dd125e1b647159271261710ac10f91d89c571a041fb8335233638ac1f983f91bb24c2c10a8dff24e206d4017804f076e017c35e87f90f261824222530b87ba4c2a36cc92f04461b6421a84271cae087c716c68107ee0cd41958021042a38b2717c3af074a38ba716c071009e377c7028e2d02c206d401783a500be1ae440386a50e12005c8f680b704fe04046bb492f8d02203c1118525091e0fdc19a832b07e60fe48cd814700e2))) (q (q (ReplayFast.packedGroup 6 0x379c142932d24f90fa610a8383243e044c1f68679009e1a0431d862f0d0602941f48197024a0acc056820f17a617b403980970daa1fe43bb86e90db2333c24b921a87d302941c1921f0226366c6c18d910aee0fa26ebc1131c2d36f6039927c9b57044c6c94cb9892e32e25e9c62f0c6e0e0c2cb8df7198e2f4a667c04f1afa33246f34ccd829635f46ba8ccb8b8635b2664c28501e917b608983ed070618bc31b8597009e396c6fb8de11af201cc2bb8161050a17b45d34cc79bf615dc6e54bd39bf6372c6b68695050a2e9a540c5731b311df61c3871da3be1ae21f6c14b029e35e40cb8d9687d3013c03a877d263d044e960811287c7375471486810c6e18bc2cb8e1b0aee331a089c1130e39088e700842f1c0d044e11083e307da088c340868307d22a0428e811305c22f3c5e985eb064a36c418b8bb882270f8c54081130d024a4c714919b086a38e2540c3e907c6044c11186810c7618bc3418e1f043e0b846ef8a811c72466c722842f264a499414282b316bd2a061f1821f022610b47168e4487d30f8c08983ed04461a0431d862f07d2476c28e8785086a10c49828217147638e419292bb233648f41598e1d14fb0c5c96b4a3b8d0248d23c2c6811c5237ec10b8de7064a36c40da8317148d1c761f181130d02395c21a843123de38e228ed2391c190fa61f1821b1bda375c8f183dd085e4c4c6fb43e387da088c38e83e30a3a0a9410e878507d2013c02b86810c6e18bc3418a3b150a29fc2f381d90b86177c53e91932336165a3c2c3e3022608646fa451d84420f8e0898e1f07c6147408983ed04460b84341868117a62f3c342861125da395a379d2bd064a4b5a1f1c3e3042e044c6fa451d843e0f8e08987850e3a01c402783e3012e1b4436986d5100e20243fc87310de61c34540851d1c3e088c08986810d060b845e7927119924a0c6f34cc98f0a01c411182e1022a02b4341868117a6013c0da91ed248609fc6658101261914760898e1f15021e14038804f07c6025c36a87f90dd20fb411186851992379c9a9851d1bc13326089878500e2013c1f1871d07da088c0da8cc899971a0434185e70bc62f3c17e823899931a043428df50c22395c664856d24be4b52664c0970da2201c398868317364b7413f815b257a07840f182349503044c1f183ed04462a025eec1e103c649a2540c62f0c6e0e0c2cb86810d0a377c3088e570aee38ac6644785828e04f46d243e38f0a1c7408982230d021a0c6ef83e31c3d1e16089933a8e3b044c1f68e048d2f1ae4030451d8d2a183c3408ccf0c6e18bc66985dd0b1e332a089c3ed04461a0431d862f0d06044c213842b084a4cf48ec930b0442076c34b919b247a38746ed851d26251a5e2158427084a476411186810d06376470d8e35036a086c9128dee8a3b0acc6ba82e1050a2d7a1f1c1b52449076e340923682270fb411186810d0a044c30881db043a0a941f1860315020fa60e481b50d2e374a1f1cdab07da044c0ed821d054a2f746e783e3043237aa1f1c6812336380411185c325a229fa0edc3ed0d0a044c3088dab044601c402786810d060fa40ed8217199a051c04b86d50ff21ba41f186031b7a2f4471d82e11c7a14921f1c11303b6085c038804f044636ac1f686850c220fa46668147012e1b4c40487850e3a1bcc36888070d72042c340868307c5076e1f483ed0d0a044c3088dab04461a0428e8df9028e05140ed8dc09bf3044c1f483ed0d0a18446d5822300e2013c3418df91c5237546668603266e06d42b6926925ba078c9374df9822601c402780970daa1fe437486d1100e1cc41f483ed0d0a18446d582230d021a0c6fc86031b7a334c5e882fd047206d49a98de09bf3044c038804f012e1b4440386b9044636ac1f686850c220fa428e91d91bce06d46fc805f073a0f041db8e591c660ccc1c9848f095a4be46be4df980e2013c04b86d310121e143798223004e001c001800500520f940888df91a8a0fe4093923b83c60232666c6811c52386c6f68603233633326fcc071009e025c36a87f90e1a088c0da91e9033a09fc95e43e3a3b237ec95983e3262e2f4421d83e49b7b1a04301869519a5147631b862f1c82165c99b43e987da1a1408986111b56088c038804f1bfa37fc70692f5028e085c04b8dcf0daa1fe4374851d07d2381a28ec6810a4a12dc247935087d3051c038804f012e1b5c3f287bb0a39044e110821f1b561a040898147028a370470d81dba47635c2089cdab25520fb41118071009e1a040ed8e1b1baa466c10d81b51c3a37b404b81610da64b4c40485f50de61e142fb926903c6079c0f28d391b7a010c044808507f2049c1f481d90225076e1f686850c2a01c40278dab2552025c36988090f0a1c7437986d1100e1ae41f682230d021a0c2fa8df905c2076c08a8bd10026004421d92d307ca49fa6fcd2a904364ca41e18df8a5530fb403886851bfa051c10d821f1bd6373c0b092d324ab18542fa4dab87da088c34086370c5e1a141c192a90c2236ac10e82a50b2e4cdc96a8dcf0aee38ae92a8cc69b570fb434292a90c220eac111804f0d024c1c10b92f51c56051c6e08e290a4a180c99b848f1b5538ae9549307042e088c1f686850c224bd41d58071009e1a0404b86d10da6201c404878f0f0a4cbc7148ded0c0638ac21f92ff1c394cbe9549307042e) (ReplayFast.packedGroup 6 0xac02d81cd1cbd07f6143822305060c640cb86d30506088c14383192656065c0fe8cb903b507f61118283050e0c640cb863b0c5e0acc089867907d2075c0fe851d08620f843c241fda512078c03a86810d060494056920f024e4cac0cb804f012e1b4436a88070ff21b1435c86e9199e11343758d5100f634cc02d81fd1a951bae03a804f012e1b543fc870d0da2201c39886c503c6044c33c81b5046e47a42ee92bd25ba06841ef800502ba0a1403f8d6903fa34aa226c04f1ade33246e743e98d021a0c09280ad032e113439b43198226366c6eb8d871b22363c6c1807508620c640a583ed247a359218cc1b50146044c33c804f0d06025c36886d50dae201c3fc87e50d721c343dd83191aca0a145cd819d0bba056c5ee43198146044c91e8d970d2a0c6405c926d1a910c66089923d1b2e040c247851e850f088c14181130cf20fa410b8dd7032e4cac2f68ccd1bae1a04341812501760e0c90f804f050e37cc6ae80730056025c36888070d720c6402e4287809e01d404b86d1100e1bf435c81130cf21a0434181250176483c09382870b8636c4354c31702a11a5e6658d7c8bdb38046f585c31c190fa611182830d2e065c369828304461a5c340863b0c5e065c159932b0706487c31c83e90a4a12f426a888107560c6472b8ddf00ea4cfa1f4c22305061a5c0cb932b0d021a0c09280ad0706487c02786eb012e1b543fc86e91a8e088c1418697032e1bac3408683024a02b431d862f05664cac1c1921f07d21aa494481e30bd91bae31c862f070612fc31b859700ea39346ba8e4724d6125c43845ed836a0e0c31786370b2e013c2f691e924d215dc92782f917351aa670092b71ade4b7c03a927c87d31a5c0cb932b0706487c02786a917a60fa4700807302c249ac98e4697870618bc31b8597243e044c6cd8d911b061dcc2bb80750226361c0da80a3267e365c34a8a968447087c34b82831aae065c36982830d2e355c0cb932b0d021a0c092821b015a013c1118525091e35e46e58d6b1bb601cc07b86eb0fca1b5c37980969af30a0c34292550d02088c292848f05061a5c6ab819726561a0c092821b015a013c2b68d79036a36ac921807302c21c4496987bd0dda1bcc6ba828501f91bce31d862f05660a0c089867907c21bca6bcc283256e35bc70581bd2411088e14186971aae4cac10d804f0446373c6e58d511bc201cc6da80971bca1b440e68dc884470a0c34b8d57032e4cac3408683024a086c0568021044606d46d58def1af24d046ba4defa5ca17d26cad3411ae535e60b08073009e15b49699243085e1c446bc87bd050a48c2111c2831c0237fc95b8d6f044601d493e8d95091e0e6a6d5d3411ad936566f5822302c24b4a6abc1130d02361c6c88d8f1b06028c0da8d570a4a12dc6b2814b2681355e089821b1b0a058403a8d87036a028c02783ed1b2e48cc04b92d326351a5e10f8697032e1b4c141932b04361aa47008cb99bb64d0c6ba46d3829605046b346a9866210b403a86810d0604940568197009e025c36886d30daa201c40487f90d721aa4374870d147632e46a3cd6b24f203da65cc6810d06049405d80ad032e013c0b080170056355c6a381b5050a47b251dc6810d06049405d8deb1aa649b46e546978226364410f86968ee705046bf4697866210b414181131b0e028c340863b0c5e360c0da8a3b0a4a1a5c6ca84a909aa35941598d93064a35fc14283ab062e2da234bc6810a4a123c02783af070e1dcc40386969477044c6c1807507da365c9778d98850f4b040278d531bea00ac97e4283822619e43408683042a0a0c6c58e29024a008414385c30eeb0fdc70e42878506083c6f642838422044c340868305060a1c8cd86d987ee363c0108124850f0a0c10a81130cf2013c340863b0c5e1a0c1438197024a0acc056820f0db2149424787370eea170c6ed8d7502c20a1407c86eb0fca1c3c72581a28eeb065c6f98d6d0296113239bc04f1afa37ec6f3814b050a333c37587e50e1e47b40de8e5e8db3083c3408683024a02b40cb81130cf2013c1f683e9089a478c51d8ddb1aea058434a828516ce03d40ec86eb15761f9411e870f175e17740d1444d8d021a0c09280ad032e044c33c804f00ea10c42e18dcb1ada0a1407a86eb0fca1b5c04b80a11b410fa608983ed0d021a0c09280ad032e013c6fd8e5b199e01cc8ed86eb0fca1b5c9968096850f083c6eb4283842a044c027868107d2149424786d907ba0fcc1fb83f900420cac19a91cd1b1a366c6c19267005e0e9421a838d0ee61dd43bd880710121ef43b486a90e220d4c1a8820f022619e429b804f243236140b09243251a005c0de81af050e0a0c22692608db31a041f48525091e0e0c10a81130cf218ec31786390db2065c15984bd041e1354960873711020eac18c85c31be92206341890d12be0c044924737832e013c6be8de71b620a1439b46d98706487c089804f1b36360c6c88dd70aee0cc4953838d1b021dec0ae81af0f7a1c440cf43e98c5e085431b83830b2e044c027868107da0fa41ee83f700420cac19a91cd1b1a366c6cb9267074a10d434a838911021ddc3fc86d525850fa631782150c6e0e0c2cb81130cf218ec31c921f07d236ac0cb82b3097e083c5e980730bda170c9358e471aea1a5465c45ed8d021a0c09280ad032e044c1f68d7d261e)) (q (ReplayFast.packedGroup 6 0x4ac411844c8bdb051c0388053089a04ac6a2843125f2025c69586d524c61fe419885770eee0e32226c6810899088e087832500ca088c8fc808f0d02349467f8e531a3e0c5c34a8c1084470c9434381370bda1a1c09b82231b6236b44fd922d102517b618b85ed0cf23504095869313d917b63408e5b1a8a139c09589e48447023c6928cff0446347a28ecdcf1b46147470686791c0e17b4029814700e21a0469b809b012e1b543fc87770a4a123c97c8d6f247a490233cc68109ce1a544cb41fd811e1a0c6928d0919fe170c170918280cb086c08781fd1be60b840478d171c021a1c34083251b520c5c33c803907da1a043418bb91786023c68b86871c8e145c5db80650a5519e66f98e010d0a1a0c97345ed811e47e4686444d82aa27a44f2870307c21d32143c6d7012d07f608782870d0e1a040fe8039101e0fb6292853100cb135403243e3884a025c05580a91b4507f634386810c7618bc40785250a6212a415981fc850f051c038808f1a0e346c6848d0d00a602ac21280970dae1f943b08147011e1a1c3408cff101e0c5c29292cd0a620a142548cfa8507387c70e86870d0a34e420f813707fa04ac4f94223925e33da0fec6870d0a1a0c20f813705060b840fe8287050a377c6cf82231a650a1e3418d671aee088c69542839bea36846e58d351ada0ff4095828513b1088e09583fd13bd07f6340868316c62d7c1ef8b5882271a7c669410f841e18dc31786830226085470b8147028a370470e8dd51bda38a46b8923d0b86165c70d83e30aee043c5eb41138d0e1a04089934b101d044e0fe82151c2e18bc04786370d06165c0898d111c3a375470d8e290aee170c14383e2822718bc10a86370b2e07f470b863b02260acc34182e10446376c6ba8e4d24d60a145b0422383fa085470b863b0c5e044c159921905c2088c14192f11bcd0a0e9228161050a35cc6b38d771afa1a5c2bb80a925b5088e31786370b2e1a0c5b18b610b86379c51e8e4083fb085470b863b0c5e044c1598ded1b9635b46fd828503fa0e0c9a686811bee4c0c34a8b9e83fb37ec31b862f1be2165c6638693174d044e08982151c2e07f431786370b2e088c34182831c3a375470d8e2915d215dc2e1828797ae04344fe924d00c50a0e343868105c20a0c72693210d2a0a1c72342838d0e1a0414182878a4a12a4298428385c21a0c14185c317be1a5499a42838c5e18dc2cb8e411cb6139c340868305c2393c7108bcc8447023c34086370c5e1a0c6838d111a2e349417085c3179e394c91e8597266634520fec6871a75076e0478cff0152346a089cdf3042a37ec2188dcb00a6023c6848d85243236840898097013647e469a41139bf610c46e580530d021b543fc8777022648f42928df1091e0cc4663838c82271b5c3f287bb1bf610c49708dec80db00fc036408f83b608743408683050611340ed8113011e08646c2408f83fa044c6c38d83036a1a04141919b1b1e0f741118095011e076c02783ed054a499c92186b10756364a141c1db04320a0c0cb81db07da0a1c15245e98fca1b82143c223022619e441a85c313fd088e0ed92c1043a0a1c3408683089a0a1c0fe86812336076c089804f1b06363c6c381b504460a9421a857704324b8a143c1db043a076c143821326550a1e0ed8219050e07f40ed81130cf2013c02b868307da0a942f6843508624a042f485e10bd6478c0da8a4303b2464a1f6c22103b50a1e0ed8219050e01cc03a8df2850f044c33c81fd03b60a0c10c82210bda0a9402780970da2201c35c8a3b0b8636746ed428383b608641108dd683fb084c0edc1130d021a0c0ed8d8b024a00843ba811303b619e40fe8dd5042e37b42e1821f1c5107f608981db253e07f409f8da483fb0a0c0ed8dfd02264a7c6c586810d06049405d8d5b265649b435c88070dca1b4403a80ad009e025c07b842f091e149471141db8506044c0fe81db042e087c14381410da6065c6bf42878d02466c08986830db21a043418287089a0fb2375c603087d0fb6089804f0d02361c6b292191b36028c21a80970daa1fe43bb933106560cd46c683a5070e123c24b85251b2d0a1e089804f032e361c90c8d9b014610d404b86d50ff21ddc998802106560cd46c683a52631076e34081fd23360a0c089804f03b6023c04a83ed0a4a4cc4369848f06560cd40cb84a91b1a361c6c78d831c5e00bc0da877d00bd076e141868103fa466c1ee8113050e076c6c78dd90146065c0da8d94850f0a0c0fe86810d060a1c226c125063300841fb428784460f74089804f1b36361c6c19267086a028c0da9331066a36341d292270d6200340cf42238d02466c089804f04364cc40108335239a36346c38d8f1b06361401783a5014606d402f86b9100e1c24540924283fb044c33c822303fa085c6eb8197199a088c0fe82171bae1a043418125017602b401082832656065c08986790bda0a1c027831923b238d46ba8d5d1be600ac039844d012e17ac19292bb062e252a226c04f0da21b5440387f90d721ba42264319844607f410b8dd70d021a0c09280bb015a0084141932b032e044c33c85ed050e013c03a8319012e10c41f083251b620c5c49f4319822619e410b8697009e1b4436a88070ff21ae437483190b8637c46a9802b089b017407b839d07d3123c1c943198da2201c35c804f1ac6) (q (ReplayFast.packedGroup 6 0x481c0ce4cfb849e09d267cc3cf00cd33de214878299b700a41db840100ba333e5a5807c999b1e5c22146bd8d7a4b3a665c5350aad332607480f1017a09d2663c4d108a61d3a65cc32d070d302e35e805a97bb15b41ca4bd782a601f436386fe97a727841be4bcf805204ac36c4bcd8ae217f42f74bbf8dbe1b225dec12b02a52ee612482e29737100403e4b7586660de25b1c02306f52d7e0b3819296b319143474b3b892e03f2574c46d01a52a06199839a94fb123c2b6839a947b14343474a3ba4f6017a50bc333072927fe356873c93fb0cb41c449fb86ca174c8d485628f531ea43f949e586660dea4f1c33306f90c7618e86d893c30ce419b8642840b010c102841701112036102868e8563040c33682aa85530aa431a82b09017014c96e46b180aa1ac228ec0530a3920260398b3a900f02945ba47ff8852110a1f5c07507d5148621b85208ff301bc66d47f7808e46523fac6832341113609f844c8fe304fc97d47eb827e4b1a3f4c06f264d1f9e0478e528fcb0f048c7467f8c8a19fa02fc04f00bd016e027805a80bb013c02e4061809e01820cec053033901fe037807e83bb01cc0ee411180e2044208ac07102290e2602a838880f701bc03d43e780ea0f9a1c3c055070d0e3602a838c871701541c541a380a6068a0cfc053033d068602981a081fb014407e40f780a203da07cc05101f103ee02880fa81eb014407a43e580ea0f9203ec06f00f9077e03981de8cef191433b47d58ffe1fc23d3c7ff0f4d1f163ff87c48e4f202c39347bf8ff21f523d6c7f90f591b7e3fc86de8f07201c97446a5900e1a923b3c8070f051d6e3b3875a8e8f1d9c3a3472f8ece1cba38cc7670e311ede3df87b68f531efc3d447a18f7e1e823c5c7bf0f151bee3df86fa8fbb1fac3ee47d18fd61f423c4c7eb0f111e063f587808f8f1fac3e346ad901a1ab23ebc80d0fad1f3640687cc8ecb1d943f447978eca1e5a3b8c7650ee11ef63de87e68f771f943dd47038fca1c0a3b5c8090ed51c1e40487068c471fdc31147f38fea188a3f6c7f30c451ab63f68622802f1ab400b46a58d4a005a36cc0a1009e1b624ecc2e1028e0c0a497c04f027a028c0da802b02521b6248dc05323d9200e33288028cfb191433e45658c8e159213cc64b04f109ee325827a85e31a0c17844878c92121a27dc68109f513f634084fc89f31a0427c45638c8e158a2b5c6470ad5159e32385668ad3191c2b4448d8c921232244c6490911121632484848917192424542778c9609da13ec64b04f909d632582748cf7191433d42f58d060bd2177c68305dd22061ee815090e3023c93948358cc646d2412c64b2311208e19d8392902700f4033480f811e34923c2c08f1a3d1df60478d1c8eef023c68d4775811e345a3b9c08f1a291d8e0478d128ec3023c687474d811e343239bc08f1a111cae0478d068e23023c681470d811e33fa384c08f19f51bce0478cf88de3023c67b46e9811e33f2372c08f1a211b860478d228d7b1af43fc870102a51b66952805a8daf1d0c36ac7eb0e551b4e2eb82068cef136433286768da3175c20c46978f7a1d8a1f1c053028e4b341f191ec8cf34ab438845ed8502482228ec14705c247b418383e38e1a1fe43af415184260192079c8070de1025e9758c0a80cb019404783e300ca023c28e80f300ca285c0cb808f1a1a483467d8cff02960c5c6968cf9015e023c0cb8cfb00a201d4340920f024e054438087030ff21f9437486d701ee025c247842f0a4a347a28eca171a2d113605780f487db00841bf40f3842203ca1f1ca171a210a0e351815683fb00ec34386810d062092079c065032e18ec31782b3142e03ca087c05100a635aa079c10b01e6023c68b82151a4a170c1078d0880cb043c0328217043e385a087c10f1c3a019410b8ded043e38a42e18da5011e34448fc8282821f043c1928065042e1a1434181fd1c0236a46f9831705c22f0c5de821f089a393218dc163032507f6032810f064a07f410b831b07da0b841f1806287db1a143088deb1bf636846fa83170c061a4c61443e38d0e1a043428683007600e4926803f102610844f089e307be277a18dc21f00c907f610b808f1a1a087c0fe4223871e12f2087c21100cb01946c8810f1b0e0c946bf880f1b16360c48d863b0c5e088c21683e11b1e29f491e82b2844701d4111831b1b25088e053814100a6025c36888070e62088c95f431b8c0e3662111c1b71b310196032810f1c3a37f46d2813d1baa014c03883ed1c220c6c0d98e1f1bfa369405383e30da2201c398822304710fb640783250d0e1a0431d862f0a4a14c426b84a905660b6a111c6071c4d0196087832500ca051c04786870d02088c68b8ddb1c0239346d48053062e029c28e8e4707da38046d480a700e21a1c69e8137025627b44f485eb242d14766d48e4d028e01c4340868323b61a5404b8c1117861b440869286889b177c3088bbe8447043c19280650a3a088c22685ed011e47e467f45ed811e1a1c34085ed07da341a2f6c6870d0217b41f6814700e2029c0298431012e1b543fc8777011e1a04292848f25f233ec91e923f1a2917b604786870d0234941f6c03907d91136289814700e21a1c34081370a4a123c2268d9f1b624aec6978053013a025c97c86d51ace1fe491e8777247e369a226c14700e20c5c05385ed1a66) (ReplayFast.packedGroup 6 0x44dc1e2913a8d6b1ad433952b38ef2491c8c5924b001603da956c3a31de14aa629e8564a54f18f431884bca5034a0475f4e8f8c9645ba2cac73f04d516462ca86310b212efe0978bbe9be70a146f94e778bae020c2114e6782f64a52732ce651cee39840958e749ccb3994733812d1d1d399609781291cc934f60be8558977f01f45df80d2800b00540028d3ca54b17342b152a38a6a154294fc24106514a4e2818e40a51b199c16791bea5130eac1d48f0ea50f175434749ff93fe098a767c1ab035e3b3a941c1a3241603f2940c1ab1da140a6282811b02693a7681483bd20693a4e0db8e9c9d233a440db8e92a03b06f40e6901c9f9714143474e7d9f9639f40de8fc0a4ff06d40d79050a4f317540c48dab04e949ce2ea856aa4e314f42c940078d7e1de41d58387000e017269dc1411a751ac6358819ea4df12b4081526d8a0a04ea935c32d07420e1a934c15d033d499e07680e724cb143c2424a3b94761e4a8f9c03900cd409e01f91f2a047409c0da9022a4c7103c930c33507dd13d627a8124a4bf139c08a525b829e4c0292ac145016e03f2898c3430c851c8e27b919c845f052c07e422980ea170c0b082291016067c92d8713045e1d942f742298452077439192590eca4aac11985ee845308ac11491310bdd493e09b8d3701760492926c34307e149163ee87b4a4871f5c39e524182060aca91fc3dd0b89152e39e87470d5a20142a586729f7b23f44528fb9819e25da7c6cfb91f7a12547c6523d8d061a3a91cc453246f19b43215235807601a2919c34d08ee1e7c3d187c70e8e155c30f8266a4630d3472dc5370aa1186630c861b1cb548ae285852ca44f0d2c2d98550854b088415252258d1a04dc09a80410111487e29e8562a4371e2c3e44db58aca158c0258db4a433095406e827aa42f177429d85c486b70d6c1b6802487db00641f65209808a0232903d0f51dbe0e9487d51efa0fe42542e1909ea3db14dc2a98dad9b5a1f2a684cd0900bd47a60bc855889b3136471d4bcf827a2f3a8f1c663237d476e26b8e3aa3b30d3c8d4c7f323431e8423751958f421fca8c9c5cd0d1d463e26d8484a313154c8c1c7c70e85459e1238264844719a411151478a0e133c6ca51318f7a4a827a0cfa302563c6279acf351e7a0a147a0512f844a0bdc19250c38e7e4a52840c1791fe314dc2a94fa78b62154a7cbc53703b2171a7a9c4d31e9f19948da4e5f83b20f7c8618ff1050a420272dc4711cb3099472bc7470f45394e34681369c9f144c2754e4d83b20ba42e38e4b8fba1d5a723c7c70aa138e60bc8de69a8310b46a04e359c7238d47d3812d1e9d39163a9874a9c7338e48034e418c961a3a71ec6b508e138ee332867a9c733e5c0978f409c6b04a40958f229c6704b47a94a63808a02220b8ca6f14c60d2c52a416f82de05c43214e2f80e64a826ebc3f107ee140c6eb4e2d829e492a0fdc1fb01110726284840d0d1d06ce0d98ed1037242320d9c1cb0366072475f4ceb8d3233aa715c5b30b5a3152675c69f19d538a62d085a70b363132713c69f0d323182711cc291c461a6c34e8c269c4733d43518c2a98531a7c34c86a1185135fe22d8d7e9abb142c26784531ab9388629b85569c3f012c5e94e1d87fa0fec7924d359a6a0e1a70dc6651c2f135c8da4e1180520ff403e46cd83ce1b32706c04701d91b3603d86cd0f612d2e5a5807a95d300dc5744e0b815e02dc78a4e07818e049236dc0510db5381602580249c03150c6ffc66b0c8537f60af81e503b937ee21a856f071137e630182389bef03040844df5894a0e626f9c13f245603ea6f8c667059a19ea6f7c203011137b6184825705dd37ae28880830275379e29a85529bcb1f343e04de18a6a49826efc5070d1d376e28384849bb3199c8df4dd788b613ea078c0bb023903ae078801901d5375622a874e9b9f11542424dcb89ba368a6e4c33b072937063e287da8703173430a437786ee00741c04db5866a0de26d8d1b50c6215926d6c74704c536ae31f85689b53148c2954da78c6246d26d2c7b50f12101a6d1c50108aa121a6d0c79b0f86154430e846e9b3f11542454d9d831209ea6ccc66d0559365e22984889b2b114c2434d938fae1c926c6c36f0ad1362e8e1929a9b0f177c2e44d7f823613ea6bec541004935e603880751ab6112c6bbc7b30f3a11c26bac5410a7e00926b9c45509f135c6071827a8263033c0984d6f8e5e07d26b6c241064935ae3c487b49ad309043084d6784920ba26b2c07500e6358e29b85ca9abb038c2434d5b889613ba3bdc0530ef6491c8fd924b001a067a6abc07508621e0a6a9c50309f9354619983cb0725352e02280869a8f0fcc1fb833522fd351613980470329350619883b11a7b0e2438e805e889b00c4028809b1a7a113490086c49a7b04bc03d4d3b862e0c0a69cc31725421a5c1814d378a1604ea69ac71d00b934ce27f8509023e00640434d2f8072021a695c0c1023910862eb84209a4b13d48b346d9862e050436c4d2382960a1407a4d1f88b613fc29184f89a3b06440c9825304ed346e016805e9a2f345c2148433225d345e8a384272261161601080bd017e0e6c2bfc57f0b0a190a68ac4e50a49344e2a386429a23143c3474d0f867e0cf43214d0d8a121062684d207033d341e4f083789a071ecc2744cffa546077a67ec15d259e))))) (q (q (q (ReplayFast.packedGroup 6 0x2262761c6250d1d3a9e12086149cef359c8e1929497fb39dc600869b17f939de34e86a3194d38b62ee8c9c96672cdc34d8b329c570e142bc4c5b869a469a612cc250d3a4a72629cc5318b530966128c209bf31d5412687d49b370dcc0c5c18b0ad136466c8869b0d3233ba6c8d29719e5363e34c869f16a5336e66d869b0d3e2d526c2c93d070a250a6c1c2bb058e22d26bfd2cf08ed34ce2d7923097ff1a645ff4cdb96a61a645a84c0b920a2f5e34c890697371a6458c48838142302a43dc50b249d035601b80d490f3026c5eb4007814a001a2f6c1b90bd91b3604e86cc90eb4074811486d815637e2435c0531c59219e05081528a3f10a428f407f806601fa432c1b924fd218e1d892ac8293052492f48618c9248e242ec59b1c55214e04f8b9a909b142c699484b8b9e1852423c09f19b51ffe05487fe908b029c95f4521829e14823fcc0290ff12106283918e82d705ac983483380624b6a418c5111ced20be060926e905b14146bf482b818204023f4c0990fd11e36038868100ea36448cd8d8f00e6361410b8d830436366c31b862f0f19207612882ee8e5b0fcc1f884550d630cd424545c98436083c309409381261a34296440580e201cc6b3431d8d1a17fa049c81d105a1014289882f0e5a17242e688310d62064403a807300de3dac2e6882f0a261cb41fc904b012637bc86480391d86071c422409380e601d4825882f0a261cb41fc90bb00de01cc03a8f6b0002024c0458089024e00e48128ec3037e0c72358c82d105e1014289872d042e20c42e485cd0d62083c0c8806f00ea3d6c7b385cd1ede06ac42246b1842e173441783f90116022401c804300820864107812700ea01bc03986b1108220cc4158853108b20cc0be882a9083210475381b520a921060d581af1d991ac682090a11f8a42248108eb9037e1ac2418c82d080a20bc289872d07f201c4037807307e20fcc011801d06860cec27b883101123cfa418c07100de085c0f08219043602241788f491e8a3cf431a878d8aee165c40d45c9905e144c39683f90d1a211c2ec807500de01cc418888910821e1c3c687d70e5e17242e581f50bb614cc29d81731036198c8da85670b1a210e2528d50908320c4444807500de101c29884dd10da0d24270886090631a64445472d8d1a01c403a806f0baa174443d8d650fbe1e2c3db840709da0d1c1a7834b10ea21b44308455231d101641684050d36221a300c17d03e917fe26d8528880b20bc202807500e617fc6b28d871096175443f45ff905e10143ed87c50d36212c2ea887f0a6e213c41e440580ea01bc03984050b921f843ef872f0f1621340f9440580de01cc202860103e5101603a806f0e5a1e2c2ff8404905f01d4039882f0baa17342e9886510ce21044188d8710d520c603780730fc21cbc0f9822b106120be417806f00e6218c2eb85cf108621ec43c884503e608ac419484580ea01cc39287d71b0e21fa417c06f00e620bc422885d0b9e220c4238d6f9aca05f46b787e090bb21140378073108205f4432885383ea364c6b248458ba2175c433482f905e21142eb88651aca14dc3ed87c5109e20c2417c06f00e605f40fa87290e4a1d043eb8d65105e187c29a826310361a7c15a91e3110920be039806f02fa07d439287d71aca1ca43e28741109e154c2cc85ad1036221433191bf056a098c12386a310ba4a344174845908a359429b87db0f8a213c415485184ae0aaa427c17b1f4d20b6416930f10a521363048404907f1344242482d90a217344278d650fbe1e2c03a806f0b9e213420385d1107e01cc3f0872f105a153c0fa482d8ba220fc2e6884f10a235943ed87c50a6e154c0bc882ca62718cc8da530f8d36215a986c7e10e5e07ca71cc59f1c711c562cf817903a7074c6f387c30e29035623680d4a617007c00c8194a60f0a4c0d4530582c606a236cc63f0b251ac601586d8800b0014358530382c2068a860d0fd220a170c860500b869e38827a3c89f113613244564e339e8e38cc80553018a0e121a97ac5af25e94bfe336866b072d16e62d785a30b72336297ec3ab2575465e6298c590bba3172629c5e30bbe314a89fd13f0b4216ec52d513f94be169462b4cfd99fa465a3f2ccfd1e121f947864cfd99fa44fa97dd2f5189e16ec52c52f58b7a16e45464c9b869e0d345294c7b99360d3c63d52f18b3216bc2d68c569c53313c7148c4a938700a44e144f5819213d2977d20b01f52d2e01d918093ab05940c949cd8a8a00924e5c921120e0aec4d949c381322d2c02d49b7936e270c4e5817b1399270e0bb817913a926de4da89c302fa26da976c50b25810a5605c8295020145de055860722ed4bae0228084a5d3144409d52e78a1a122a972c44b08dd2f5e0188bd6a5c713dc08f4f6780de01d47b352e1874a449a7a3c12f02523d1a96fc14d092e03da95dd2bb076e0ef489d52dd8a161a3a96dc12f013601f25ebc12f17ad2efe018809b177d4b5e31e848aa5ab0ed477b52ad87524ab2969c2850fd501fe0f5807ea5774aec88e52d18b9a487a359c3a91d0d11063598440a59f1e8c3a3826aa59b058440552c784d64b0e8c1855899fb0ebc1d883ab22a11cce0d78cfc8e0f1c1c39952c18ba21a3a95ed3150e6d3c0644087749ce33c041ff8e70a5770f0c89052b78c8e174c8b7513fa56e0f041e1913ea56f) (ReplayFast.packedGroup 6 0x142ca108683279e260422594292846257a9f2c53702fa091c9f2542998c20d349ac85b71541509e351869b28462fb2a12c50b2841508e1a685af26b1507e0bc8a70981b1a0c28593cf181a4f64a0f542189c214c2a0fc99327c31a6c4cb53d982360c2c1784c0d8a161a0c9ec93cf181a304634e86a319a53036608869b18194f6608b850b02364f1c9d34b81869a30ca5bdc17915052ace29b87c527c22acc5c093d916f5507627587b30f3a4b94a0dc34d12995066123941786964682616c34f069a30b2a0ac44b089e3222a09c50f090d504610e82171039503e03b813aa3434684131530f82fa4c3c710540d9646489c5954f8b847e0ca23edc7b30fb6172c2e281d70d223e2c179540b8cd2190c4e6c5431399152e32a854aa813046c178540786ba122aa02c04b06f64e0e01181928e0b1e5c382532ba65630aa3a0c7c50e8209ac13180cd0c3e4e0c245540382361fd2a00ca1116894ffe71083df0f821ebc27653fd89a236529fdc21705654fe653493e915414fde2da8a50a7eb088410e85908fab091c32d87d4a7e70ae455153f1871e0f4a9f7c34f25b6402a9f6d28f08794fae1a7900b204a4b92996c47108de03342a7932d25d148be91793cc8a97091c15d86ad2352152c3fd82630a9e19ca4ffc247057627fa9f4c5cf269d4ece9d98e20a7cf091c56a93e718e14cee0be933aa343460c7104d038a2e340a601d0251c41291e5f88c03148e0d3c22491a120154f4616693d0a32b465423a4d03a7c2340a9f3c44f0cc205f44ff53e58d5a1f047f853e3869a46a2508c17b14214f8612386610fa94f7e0858134a7bb37dc082825d0fe94cee99d8aaca7b714449e753d982fa0d2c71053d7869a31aa9eac66727a70b348df53d181c609da9c1c3470aad0ade9c182b7058622d29e7c5cf16b14f3629b85c6a79707d49e4c72f0f954f1e08d93a8a78b104c09b53c382f222ca9e0d1831fe14efe0be91eca77b066c38a4a558b5e16c452a53bb8a76197c2ee93b9833615ea922d2450b894ede23a90251cb5100e1ef8402a76b05f4999533f89a620d27a4c3df069e4b947a4879f02161f7499f82f2948f2b040bc8a46a7671ebc3e053b19a1e0e6a9d7c34f25ca4eb68128558a7570d3c9ac53a984a21fd29d3c135026e4e9602080eca74711748b853a188ba190a9cfc5170f5e13aa9cec0df031a09ea9cdc3f1003a03b409a4a7397262b8c5399351848e4d429ccc69b15c14d460bb9350a72f0a5c177539586da159a9c9c349234d4e461c783d8a71f14f42b3538d8b9a4aa29c5c5cd0ad5434e3c4879ea17f112c8b44f778036008c1bc4dff8c8e14f46ff46cd86be15a2019d0d31eee42fc01986cca7030b0c46652bfa57e23b447882bf12094dfe4af869912b94afe9bf9381257d4e2632786550ca22e9a9c3c20f06492c6658c82c91455045e08b87f4a70b06d4405538392160ae445c5381858a0adc48f52bfa57e2dda9bfc2bb058a242a9bec2d30cf54dee069920302a5464e3239192a6f30cd41f85055888e188482a848aa4830c2412b9240a6ef05dc13153758726164a428cded061221429b9c5d124794dc68c18de6a6df0844307536d80420074073536b8cd6151432153698c92173c286923c942305f45085367868e122a8b6d16d0ce54d96024837aa6c72fdc03c8ac6a6c319a4321535f8096011c2454a6f82ee29ba6b4c5d11ad14d762ed82250c214d6e3e38e38a6b3468472d5231869a48c48d0d1a10f914d5e285811f05e54cf61a7933ca6ab11246574a0b82fa05ec50553538c6a46fa618c34f069a30c29a8c2b904c54d3e341916ea697338c34e8c18a693012c1be4da1869e368298dd04126360fca9a3c5090a514d1636a87dd03ee171411285db0c254d0e08084bea67f075c6b14e599cb211da99ec0cf260e388296dd2db0f914cee0bd8a1ca673095c6f683090cce0b3c10b82aaa66f16dc83953358a76179c7154d7d8ad615941b98d7ca667091c131532f8cd60aba996c07703ed214610b8850a6570b0c551532984360bba993c247056e05f4131521b880e486c2ab532589c246d2990c74104c64c7615a91bea263010c0464dad857636b48054341868244c298dc4ff0a594c6634c8ca2a62f095c18482f0a62b010c043530fa30609a24f5c9eb1e8b1a847a253078f921f2c3a387a104d2188423a52db8f4211da95fc2b9149d27ae503869d13d54ab65fa8fad8d3a32127d0cfa11f5a04ac799529d82f6379a94bc34f234949fe34182571c0149be19d83f0a4bf0f4c01f83d89f17042c2764f87844218426bcc0cf1af13dce7c38f730c0e3e2a91cc5bf0b4e2a1a358c02501ce1ac2917c7db0f8a396a8e1c0bb01cd303e8e1869d0d32303a8e1cc110d4233528c7c75905d132968c7869b0d3232928c7cca70d3e32a25ffd18f0d3a2ffa8c7cc010d4232a2611cc230d3a48ba864d0bb17371a845cd50bb96aa1a7458b50a1804200740765089803a065282ac0cd04c930863508c20a097117401250418a1214b2812c7a10f910d0e1fb8343066a158a811c10d1ab54086060811ea03b1ff439f879b04ca18842384c9f8a7a3f1264bcc97193d3f16331858c992f178c64b4fa78bbe179c62a4c998bbe179c64c4f6f819e22ba7b3c4650c8533f622f86428fcb33f43f24f498896356c8dd846e9e8b1a644f64ecd819e)) (q (ReplayFast.packedGroup 6 0x18b49f48a228fab025c3388c23012e1a8404b87d50d322b1a3eac7d5012e293441694030ce2142c34c8c0f219229cc0be85cf14fe0d1c1a6841917da4c6c53b8524905b1a8432593e9105a29ce3388699181e3d245fb482d905a1a646048bf708924fdc9d54a4d812e19c45ff4a118a2648aa2a5c5370a951fce12393be8fab30a404b479d89aa4fc2305c5b51499025e04b82450c5a097412882570c161e749f487d50f4e1fcc4d5850b0a6e28442258a7325ee2b7c53f91a902fa2be432d8ab895bf0d3c5c04a73889614dc5398a7f235205f48c28af894e70d3c4b74a1195d631cc5ce817d069e468415c8a828fe72ca45a68b05168a2d541a785370896196c8d447d58a162b7c6508c69166a2e3c654817d0a6e1e9c64883df0faa4bdc61e834b261e486c066940e8fab3224a0a8d028f4f142c08d93a68f3b025c305862d0a161a0c59282510f3a32946c8882d0a164bdc571479d84ae18b412286410a161a0c3478ca5161a3644285853713664614a1894150d5a1fcc3cc87b708e2033409a810b1c9e48aa305ca110faa18d4285932506ee095c128825d274e0644085811b0f4e182c915844b0a2613ac3d9879d25ca0d3ca0d4a5785a646fa507c17b141d295631a91b49447094412e86410a16046c9cd84fc8fab1f54508c6351c2d1f5631693e90a1609743ea939f2842042c08d897b1322112ca148cf08fab18b49f4850b04ae094412e82450faa4e7ca1082eb02360c8c19282b5044a288c52a8a110896295c473844b28461a6c5664a578c6a09140be932104c61ca43a187450f8e1e849968ff09423284429b826323421d0c1a687c7188a213c52b4a5595fe112c48194230d362c8a511cb33144605f44be826314aa4f023eac62d27d2095c1288635048a1f5458e8b1f08962cbc5818b3914e6509c34e8af69673112c0be8a7f069a509c630869d17d12cbe270937c963f2c7ca128b2f182229ca597c17d165e0d3471087cb0e8e2454993893e965f312434e8be6963f509457f4b1d8a161a0c5ac8641161b046c9e284fc9607112c29b8b0d167a2c7c581866127c52c36351942316192bfe29b8b3916862bfc58e84490cc247f46994b2d889e1ab2559c5dd1c551f5631693e917f9025e04b8e1b13562acc04b87d51c362cb45978f4915a630cc1a68ad914fd2cbe04b8e1b105a2652596ca77012d2c962ec868e95b305e45334ab3812e386c4bf482d8a4620b23eac0971c3626ac56c8ab30a6e1f545924ae39586112c56b834d284629fc57a817d16a11f56a0181170a1648ac2988513094e135495a93a715c6042c4ca844b09d61ecc3ce92e5069a318c5be87d516412c9665286118b9e08fc3088b1b84420c92571cded06124fea56cc64b27d2500c6528ac30c964fa4225850b245614c428984d50fea042c27587b30f3a4b941a68ad798c61a6c62f4ac3a8623352559cc2315662b1455fc69d15f12acea018bff1c46173c3418e8f181e43240be8a7714fe0d34553cc630d3a2faa53fcc0325c929de28592f694e72b045618abf0896508a535cf7d20e1288e9cc8adc812f29dc04b8a23280626ac4b78f49069e2bac657844908de1e7c3e38b7b201528960bc93ee944729dc04b897e87a705e455140978a161a0c5ac85d9012e4ce43fa810b02360f4c0c8942106ee1e9c305844b144630c44d692e50f321ebc2758517130d288e28594210a6e3d2451189630896145ca0e4a238bee19145958b8927f20ae49f3460b92f6288c5358c6515ae2cb45c5860b186d288e2278a730a2e113c51284eb0f661f145598e21154e05e45114a7395c230fc59b8b9114e216dc33093e4944b113c512851709d61ecc5598b2506962c6a512cc3f069631aa3d3c7a7185a289453f8b41188629b60bd9336944b28945718c6d167205f4805918314e52896616844908de4d643cf87c71c42284458e85b714491e9e6338c8d15b22cbc5c68a6d1872182e0be82470572505a1e9c0970a161a0c5ac85d90fea046c08582d1065209dc13a83230c1603340b9922b237a46fc33f85130c9a0f4c3d3844b1aee13aa3d3c97b0f4e319461b8a8586964ffa3d3c44f236e1f143d38e211fe212641d181710b3e30ea1e9c975185a264496d8e20812f0f4c3fa811b0216509404b897b18624b943cc87af150a32fc34e8c04950b113c92e84ea948f199c99243d38fea046c08583d3148e50945428bf91e921a745f74bf98d3a2fe2542c517089e2a147a4941c950b1a7449d4a47950a1a745234a858d3a2fea1e9c7f502362a141e98c8b1e9231c21e9c7f50236042c285868316b2176422783d318eb3d244b843d38a6e2b84635941f07be45a43d987b50f8a38841a3834b187e4d14270840107a6466c8a24a8598ea32c45768c93069e1124237879f0f8e402c0bc8a8494ef142c53b942f27b250de292852ca86b26cca19c69b135d50c634d8cd0a85f388ca16c5cf230d4f269e481f6a30b196432d8b969a8f351c8c2542b85a20c8a606c663264929de341850b279e045c6069421273e042c53b8cf112f6112ca14c959069a11bc3cc87af09d6145c34d8cba99e3142ca108ca315e633c462e844b069a16bc237879f0f8e47a454e4a77981a142ca108683279e50a434d8a76a75316744d1539f8a164ea49d34a7792fa112c3fa810b12b60d349ac846f0b6e1e649cf8a76a853) (q (ReplayFast.packedGroup 6 0x2dde3368cfc96e3159431f827496db159431f853f0a8209ec5b2c0d900492d3e16d82749673094c12a8024963b0d845a744af84b22d92251c4af0946190a162c2c50d322c72591cb3916452dae8ac91190d2a455a5b2c25b00492d7617f830114712d56110806496a3433488c82e120312d3e0718b3c968b2f041808b76968309f413d824f05b52cf690c827b04a6009259cc1bf03563ad259bc0e304f92cce76e90d5036a4272597c66d08be096c3214b198a1e458401280db090d0b164a582c526562d52162c2c516312cb617e82ff16b923ee47d851711f12c9617c89349647421c4328ec8963f01241bc80ed049e278258ec9052702252258bc949123e0af446642bf857e0b2445a4b11976a0c045b64b0f85fe0bf45b241b38366073c0e581bb1d652c362858b58960f02f405f8642960b193c8c24aff95fe421c0de8ec8884314442104b03a27e297462a85a918bd13ee23184fa95ff06dc0e68eb495db26044af84c313192bae4c0869b12f92b5634d89b2928f251c351869d1361251e4a3869b1295045e08b897e958316d450c482d899225ca3edc8db098a23723a0c6690b1d09764ad869b12bd045e4ae84c31315044e019809789820bb2019c50b012e097401987db022627fc41682571bda0c2408b81d7042e0c941919241044a0ad43198ac10e821a644754ac1822600cc04b825d0fb627fc4168ded0612095c17684db0646045c10b92410c9a0ad456a49ff8a16133c298482d905a2f5c17684db1b061a644ff8c7f17562bcc62e834b048e05f42d98aafa586098a4ffc53713fe2e245cc8ac116fd27fe29b8655048e27fc5768aaf15ce2cb43e049ff848e195429b817d277e27fc2d98c41089e312256ac699169e2c8c29b85b322da5032416c6830a161924347811b2449044e01981131bda0c249c341138a16025c34186490d1e20b417684cf27d21f6c12e811315a92b7e34c8920822719c46c885370d32044c8e58adf0d3e2eba56fc17d0caa27fc34f844f19852b569f48d8e905b115458647db8d06142c04b864900661a3c56a8adf0bb220b43ed474182fa1d0439481ee8fb700cc285809715aa2b7c29884db09ba2b8c3ed82451356257457f88e88fb7500c3ed4ae3923e0ae446647db935614dc5758ae312ba23a40be8aff048e2e1c1ef834b0aae1f143ed4aff82fa46841a5896e95c72be45d88c6315c63212575cc7315d62e746238ae382fa506256fc2ed15be095c9ec8afe95bf0bb426e89ab09ba19249f48adf28664fcc5d84adf89ba136c32493e915ae50cc57c8cf5176216bc3f94ad585da025c12e84dd12092b4e08084bc806700cc566c6990d42252a560c6530b6645b49134abf8a6e489a557cad5244e2b32511c69f1841282e0eb8b029387046c27e47d583d6270a176c50b0a6100ce285853104ba025c32484db099e137456993e90066432450582ed15be046c611810b155d0bb656980970c924fa40198adf09b6137412e84cf0236308c8648a0b0216142c3ea848b068e468431082ec8fab308c8648a0b088e0bb66078a2318c632141a593b322d100ce12e8097099e13743248ad327d200cc176811b18464324505810b08f6136c28587d5155f4cac511cc0f0d3a288a3eac52d0a26432450587410f66303c2768a2307be3eb2176c2570fe90b5e1f884fc8067142c04b84dd04ba4afc0198641048a0b5c245834721762b8c8d08c2285af025c267850b0c922b4c9f480e1286e046c582403384ba025c26e92bf05ae133c9ee864915a64fa426d850b00662b7c85d8a0b18460bb4177821702761f548f9820f155d0bb608d92bf05ae0bb411083f303222b02019c097099e00cc178811b15f5282e505817d157d00ce04b825d09ba4afc16b864915a64fa416f87f502360bb41098221043a0fcc0198c22960b142c044813696070f742e54ad3812e13747114033824e04cc0c88ac115a600ca57fc4cf15f714949154ae382fa05ec50d4adf8a1604d256cc50b0a552b4ea0083df15b22b4a560d04920c6170c82f415d86660e5a019d09502ba00ca2e2c5370b892abe74f8feb207a414482e92d32035282e5058b1684bb025c285825101c609ec12e813b0086064c0b2830b05dd2a162ce8ce884bb025c324825d27d2094407187d504f5288e6038bf518562fac28b8a848fab142c09d80430a16022409d45298b6616d42d68a5c84bb025c12e825127a2388a12ec2510fea046c6ae850b04ba1494294425d84a2038c13b84dd05b5025e12e80970f4f1a644d6454b8ce2364212ec0970a161a6455787d5048a18b412e825104ae4fa43d38ae30a962aec5cf8b0715822e222a5cafb0896152c51147d5955e025c34c87d5105a142c56f940315c62c0c55d8b9f160e05f453f834d24562bfc5bf4b038a162bec7a4844b0a9650b45954affa5ee149257dcaed168e152c0be82bb048e4684224834d19624bdc6244ae38a6e2cdc5c88ae1192605f415d8247277e19544ff85b3089e30fc97b8c8a95bf192c9f48981278e31d44cb4ac78ffa19ca55cd3890ce52abe04b8a738d3e293634c89b09447112c29b8b0714462caa416c309235d1f5604b867118461f5412b82510c5a091404b8537149a1a8461493e9105a29cc55c844b0a962abc5b58ac182fa4faa55ccac116e22fc40be8dac94e72c4457d8b0f0896288e32a91d8905b) (ReplayFast.packedGroup 6 0x15427ccc4dd23693e567ca90b1226615dc8a74f959f2a42ac2b790b29f2b15cc2b891349e873d0c09681291ea13d0e7a1812f20112a4e5498f1a9f233cb47cf812b1f552c067cc812b1f512a4e7ca812b1f4916862d08a92956b04bc096900c95273e445468a9f0b322a522d0d1c915262a2c2d08a86954b2a94580817715692a960bd817915492a4e2cd85ad152547262d485b50b76335a7c8cf9119be169466c4f918b3e16c46744f8f8b6e337a744c1b51ed130b61398328959700b492e49f1839a018238dc02d00b91bfe13987f68d671a644cf4111816e03da06bc0b70221016e2838c2d00b501ee27b926080b7026c91b8acb00ee34dc359803108ce0c4c8e5805b0e36451c4508159115a1c0437f86df0d8e034c06b807b016639d426d889b13e2223a73ac5070a611c6e8a3831308ce13748e292b3020e3a2409e80b10e35016e233831301361acc01880771a6e451c56585071142056438086ff24f61b7c3638f9b00b6034c06b807b016627c445684dd0a6127c626386530b7e0b1c33991c926ed1ace91b91471596141c29884db09ba27c4359852d0a62210c03b8d3700524b2c09e813f1cea461c7c78f90a59714b42988843110622b42df92c39fbe0eac7ed46b38a0e48dc565853109b613744f8852d10861aca4f8c0771a6e27be4f889eea57f22b434c88aea567141c95952bda59608d2959c52b1a4a121a949d28500b53f960a08fe4a4d70dec01080e6a4bb06fc02d524da41e1ba2920c69912bd4896168917a9f3700a402e4c33892a2542565d2370a0e192429884db09ba12047cd924d244a2b5c2e885cf159601e461952258c92141c91b853109b61204926852d108604bc09581271cea49042ea85d72449490691b85070a62120432484dd1f36493492085cf28691ace74186b31d09493609786f30d1d49064b7922780f223a27c7c3ab1f1d3e6e91b812f0a0e14c424086f30c921a3c34c8f9aa44b490408e8f9d803248927cdc69f136217442e792269ceb3e6c7ce83ab1ce90b9612682e4a487083c40e8ded05b1490611d830b064948de283803f0a62136c03451e7a3ce21b2913c8eb00f225c28e5c0af23954896010837aa44722b434f88aaa39704fc09780310e371c6c0ab51bd8ee21b3a8dbc03d032a063c2ea8562a35f02a40a951878182040a8c2c03b01d945b619d839aa2af064418d9145849e0b2c0238276802b003c00a880aa283071c73d513fa0be13f49bc8566a1cb174410350d581720412864c30b103a083c19050bb819e459a853c425087d41ee9a982748bff141c2ff45438a860e442c9506381c6471a82fc63d249a13f23edc7db11d141768b08484a0a3117c25e50498596471a81bc2cb19f5385e29b87c70fba385c2a9502b8d024a4a3acc04b188113ae3ac84eaa03715dc2b890f88dd702ac3755019809e4c42809c16d035132a601580b1025202840888ca900b905ae0b5839b2762008c14f81a8892705342498c389fd710cc9354fd7884e12549354fad885a0cc41c34f7d81824b8a59dc14d16753cde23683509cc73ce473181bd1e6d1dfe3cd877e9e93028c02f449b8d7e0172228c0af08a2126a24cc44909313b2612486ac9c9f37942be4003892e000a715c24d05f20a2a70bd3cd02e6075c1034e0d8c92190c23d827a9863144c6184421810610824e1c5092841141628289c29b37175c6cd4d8d8ba6363203fc09d00fd13ee28284fa9b9f14046e74df380a637ca69cc051244534d60a08d388d7b028435e441d80a24aca20dc41d0d1a106a3f8c13f1871001e1db802f00b9000e00383ab23161fc400980031a6936b602491a301d134ce2a183929a2f1f0c2ac4d03889e04342754cfd80920de2678c23b0419335607f8395097932fe07f82ae96ef12bc5bb4cb18c6618d40654caf8a7e0d842b14ca9a4261aea2c3c5870c853286225847499270bf44844c918cd6164a58ec3751639323610b85f30b1d322e09d813701763832644c57314b530ae02480ec97632ec46154c858cda4e8263ad07b1e1a06bc85b4c73847a08325dac18d176931b645c82c1121507be0ec81ee98d707645ce8c69a486171a38dd20301a51bc63a6871b0de1319e16e9050900b1d1c402867298cb0d8422b848a98c719a467e4c598e9a01946028710952f16fc2d38a9689f7046427d4c5583b20b8a623c5cd0ac91c6e10c871b03ce1cda429c03510a505960b281e098431a646104c4584a209da621c1371a5a04ea620c335004930866108906987b0fd429f83350ad130ee07b800b0f0530e605780f6986f0904106492fa056429c77990dd1fae24bc8094c31885e345a616c4810a61308616388ce982318dc2b24c0f8482081c10c8324980b086495e4c03861a0c920eec5c303b92ff6998806497f7040c1574bef8c8e2fbc5fcc64716ee4e8a5f8d0371e1a43947ff87eb216d2e365c68af897632f9417c8bb097df093c91b4beb8592233a158c2b105512fa6282846302320b5a5f3d41526aa32425e0c68325b92ed68b88b3917692d1633584af0c852c3e5878b44976b036413b4b5785fa2d5a5d5c02b00b92d7662c85a914c12c8e51b8a4305f22942517cb5d25b228ba432cb231d3e219481e4b9d82ee4a525a6cb0903b22d325c6ccf303b22f925c5c5cd230d2e068a0928922a52df61d483c31db12dee24f84a702cd)))) (q (q (ReplayFast.packedGroup 6 0x51660508f16a8af0f0c2149018a89b141c2454bcd843208741098f1d1e363c7c0398161289a028c5e6880aa8ab018c7304c89837a3222a29c32f07cd51461ce83bd072a0ccc792544f803a0e4aa26c571289708847994e0b842e3c7403982111e3e01443c186fd1c15511e2fe8f309c173c5c3b2c31702ad17c610b8f1d00e6084478f821f1e660144055842b0c064c249558765242617bc2f885c30d2a3ca4797852509ca13dc78a8e0b05c2045228fcf330c0610ac055856d091e0e3c28f8f1300a2052c0d18f1b042e3c7471787bd0bde17c42e18695288d068e0a58051050a4a0c925927d251600440d1528380160034941451f8722147aa24cf33086a10dc2188f27288f3cbc7948523233508a62188228a88b181c795544382023c4aa20c4b71e5d27c64f88f30a87f4f1c292543d8c2a50ee3468530a87315c47984c3b8f261e3c9148c3a9efb34dc7be543180e6492a702c9e11c0950be2b98f30a853029402f54278156181c221542386620cbc7938f2528430f3403652cd80e64b32a0fc1b71e615076053814322ed506e0538f168e27086478e92570e261d942f785c31e52333627b919a979b15c40db92570e261d945e685c31e5233348cd4bcd979a4d062158f2aa2ef15c40db8d09a2ee01cc684517790160584684c2191e39333678b813d02863cbc27b8f1490db00040068d088f7f4d04789473b9e621706213805507521cec2e0886d036e3c6c10e8f171e4605043df8dfb001e45da3dfc73b0b8221b478b81b71e36087479181410156109c02a9247249601cc10b8f1c8b8317040db8f1b043a3c5c18b8f228b83180c05583a9084e17043c984428b83180c2b783a90f7e1a842e0473b8752180c0558427199a1ceaa0cc4271e5520ae41594179e2a04f478b47e39e6206c48ff8f188a3f10ac1c98395091e12dc2b68f2f0d2a053c2f8851f0f761f8aa0ac5fb1e55362e6c59178a81f503c77983ab2249503e1cf83a51e09324e13a91c7174f011c0744b7396e62f6c17c8ba696c32dcc17f82fd16c112d625584a10c8512c625884b502d92c965d88b2512952ec66498920961f2c3c5d84e7d9cfa2602a06c4af1b31491646d8891019e23427eac44f2489387670e8fd49fbb50347ee83ff1e55503620083fb1e5128ee0528a3b214d5006323864b02c6065263dcc7b19b14ffe21383a708854fee00e8394a7f30d3c22493b6a7ef012c1bf5221808a191c3249220a6b30fec85385c30f224b241f3528f809203ba910c33526b1429e1fd90a6a11b05149104d598c8a192c16e82c51ab1411645988bf019e223a81dc0a50782110c979805c9f834a3c21f4f6185ba366274fc04526a93a6e36d841d1d23004c1c34e899d12418484e81af1db93a2674481bd03623a7a744d03d038e3ad20e1c1c3208a073c74d41c38386071475f4e6b9d123a4473581b71cd13a460de81cd1ec13a267b88e891ce52cce0d98aff1665324e649890a90eb21d47488e989cfb3dbc4834d77836206f475744e9889635dc2744e7b9cfa39ec74381b51f8d3ace063811c9cf73f040db8e7a9d274234759903b1d254fce34e88ae96af0bfc5ab53f197222f2417c8c0097972f2c5cc82f918113ace84681c1038e06c475953ef92be4fae34e8936a7d30ae445d44f387560e7c77a440b881613cc930513991721a744674f079e0e0ec489c4f91889213142384e339c663e429f3c4db0a614f961b4883ea7c7136c980524587be491427453dd87860ef47ea4fc1837a07347e052bb83d2079c7d950038bae45ba7d1c6350c7e16327c9c3b125753d067a08f929e973d2c801812d1f4540ee0de81cd038e40ea9ecc2e305ee0c8a9e8cb9d0dae07ba7a6c12d1e991b6631a86d8a78f13fc27e4e939d263a6a758ceb10b863b029e2c48106f94f0692383889afb174c6be53b98c6a09d29d9cdc9083d4ec6011802104bd4e8e2e98562a5af17445ac4d8d8a1a0dbc96b8d8c831717541ba818aa743021c10552938a82060c6c64159a52605629c0c6470c964e029cdcd212736394259ac69d13652ca65948b34a6ef0eac1db9376a73f23b448880cf11294dde9bb8e3ea7370eac71f5399815e053407b4b29869e2ca29c4c0a50146380a9c3c69914e14e060ff81908fa7187c13146b78d6e1f4a9bec69d12914dee481869b120d4dde718804b26a94dbe3638832a6b3103c1bf4007814a001a9aac6470c92278a9a9c90502fa2672662c69d19894d163458530a67323e445080cf12e5479e05591e6a66f19ac159532d84920764174532b8cbe4ee2993c21f26dd34463248d10a62305ec15c824723d94bde25288229aa703c46a952d985ee0b8a5b1c01b16c54b2e020808ca567094c13a52818baa0624954525d8baa15925bbcb77004948de0cd824d05152ace2d18ab2a11b42349408eaca11b42340da81af20b1423682281bf21192d065a082dca3970dfc26d837a8e0f1a141038c5882ff028c0af802d03ca06fc11a870702fd2b2e56581bf2579472632486810a021a3a8d9c0af027e4dea82ec50f20b9469601c8088a29f2ff419a8064a26b451c28384cf2167012424250aba34a11248d9500d8602093417150098ba615aa7d5c50f091520fe229883e9e7b04bc0948f3c96e7307c5dd830116e53ea60a080a9261138ae32f819b1c5521960d988649f4b14342464f9f8696) (ReplayFast.packedGroup 6 0x3e4170801f042e08741088f1d1e463c7c19380fc85c303d47938435045d08e60628f13028a01c40568d3881fb0314789807100a20b8469a8f1681f3031407a810b043e32c47d1858d0c7a032a07ac0c51e2651c407e8f1b018a3c4c07a82851e4603e42b682f50a32398410982191e3e3c74a0d81b5259903f628c8e6105ea03e407a80c51e2601442c48211042e3ccc7988f1f1e3a08742fe941b039a3c8c0a580fd1c5e0be439c82388a3303e42b680f5018a3c4c78b813f0d2e3c8c1428f1b0cf20e3c28c4697818a3c4c78b813f05ea3cac798945f0442084c10e8f331e3e45dc78d4679803201a217ac67905ea3c8a33cc09501f215b407a80c51e260a1478d8589289214662f88f2a85eb088417a449b9e5610a479743e19e6207340de82871e3d03e679580c51e2651c4010839b018a0f84730945f072a0e742478f13015a03dc07c918b0d7e1a5c030945d1e350f86010839b07c23cbc2528f2d072a0e7424780c51e2602b41e68f171e623c9409f8c3b01ee3ccc37782150f2e3c7ca32946c87c3517c0108395018a3c4c289814d085203e473083cf0a5d03e60108395073a0e6c24780c51e2602b407b86db2316000424d40f59e5603d41f08f2f1a12398428c802101ea0e4c1f08f2f094a3cb407c918b07821afc37643e1a8be008407a83950ada0e4c22f848f018a3c4c0568d291a4e0534214927d00e24a0c78a8f1b018e161a07ac39d01ea462c35f86791cc20f8478f86eda83627c234bc42b045d19e607a86ef0f2e0e741e683cf1e2e3cac7928f2d28da485428cc3e11e3d03d60628f1328e203d221ccbcd1e6503e60628f13015a123c07c40f5818a3c4c05680f487c3031478980ad042a0844109820f1e663c6c7918f1d1e6215c498191fb0dda348a08ad20b260503f608a8f1f01fa0a1e1088f1a81fb0314789828502c2045478f814b00e60144056802101fa1c7c3af924b03be0c1c2f58149842a3cca08ac0c51e26052c0568021022a3c6c14280fd0ebe19e208acd271a52045478a80c70192161c0a48f2900e610e4218822f843e3cca0a4c1151e2a03240638021003e34a469381491e36161c1cd848f064e031478980ad045e1bb434b86788293045478a80c51e26052c0398051015a00840b0828501fa1c7c3af924b0f620c0c1838227199a246c797870f0a32462c11740fda4524a2c07e8a7d260504560628f13029602b40a4811509ca20ac05680c51e26052c0a4811500e613941438f1b050a058401086f50736123c93e925507c233fa37ac56d26061c3c95c86799a763c5a143c073018a3c4c0a58051050e38bc3de821f1e6610e42b6919b1e623ca42fe85c30bdd10e60628f13029602b4010801f0736123c93e832784fe06a2143c21f1e6610c44154149818a3c4c0a5807300a21bdc14381491e36087c17ad3411e65052637c86970e421bd49458161050a20240ce822713b10316056802101823c54038941705ea3ccc10a82210436087c78f8f231e3a3c6ca0d82e100a603141938f2724923cbc6eb8f29029210bc21c432785ea3ccc10f8f1b064e086c78e81610032085478f8581285e067a2c0c1b528a90c9e17a8f33043e3c6c02980c11e2a0884791821b1e3a0b8410a8f1f2836505c03880ad00421c2c945921328ea492a062c2f51e66087c78d821b1e3a058410a8f1f2836088479180c11e2a03140618d291a4e15b42bf8f271e6206dca3b8679033d0bd61938f1f041e084478e8f1b0b021c2c17a856d24ae1f8ca2e8e6085eb0c9c78f82111e36030478a82131e46083c78e82e101860bd451c8f270aee24b251cc3271e3e084478d80c11e2a084c791820f1e3a0b8406182f500420e6c8cf8f2f1e621a542b88bda8b03030478a83271e3e084c791820f1e3a0b841088f1b02c2505c056802124b2484c0ef81150b8651ca193c0c50186008400f8d291a4e4a8478d83271e4e161c1cd80ff03510c9e0608f1525423c6c10e8f23042e3c74170941b142a3984061947905ea08942c08f21062a0c9c51c458181823c5406180c5003e0a742c081a8a8f3073479852a1a83e4a82a23c73b1e554a869a080532836505c0608f1500e24a8439c94791e463c5ca238844a8f3506c8bb8f30a82f0304a0b4bcd979a3cc2a3bc147015a008417092cd28eb0454216947389ca0fdc7944dd79bae0e6a924c4b7073520ae8cd8f288b17517c79545878b06162c32145819a4e34a42c08f33086a15b40388f31076220ac92445818b02161aa38c13f1e2d51be0da8f48a7833c94793832d084e01541ce945f042a3ccc78b8211041e084c78d8f1d1e4615dc0a093c128614856a2f94651e4e015421393ff0c063ccc10d82211e3a3c8c0398141062e4852a32c39d28be3cc43039464a8db517c7948fdd28d7109421e54698142017220ec41d070d34267988d0906760ccc7928f2b08363f741da894c9a133c5c1ca8393091e129425b8f2d1e26342478d85891e663cc47958c3b885604fc028945f0bf60efc61d84429a133cc4a368f2b1e2e51a41ca856d0726123c25b8f13027e51ac791945f1a1151b67958f17072612dc789813f091e0e542b6842b1e663cc4a34946b04423c8aa35c28525de0682a34c1b110263c62a33c3c31e615196222946387f249ba3ffc6a30ffd51863cb843ca8bf02a478b545d837a3cc2a2dc39f1971)) (q (ReplayFast.packedGroup 6 0x398407a81491e3606d41108438802b00340028f270296053c170400d9e5603e407a81491e36031473081b5283600540d08f1d022a3c9401783b702d6406435c800d243a067413f821901f904560d08f1d1e5603e40028f2701ea052478d80c51cc206d4a0d804f0666045492580751e520864791821b1e66077c2b6851f10da0e7441141df82923c6ca1c881a822b068478e8f2b000a3c9c07a8115072a08641c98f230436147a0d0cf2b01f2001479380f502923c6c0628e61036a506c0278073259a492c2b6927b02d63c941998395022b031473080f502923c6c1ce811482d700bc1db942881f33cac07a81491e36506c0628e61036a05ac07c8f230856512a0b5c0051e4e005408184b70935001679580f502923c6c0628e61036a506c1d58427285e00120a4c149043e3ccc07a8f2b0c0608940628e611e62184c0e683c314b9052610f8f3301ea3cac301842b042e3c74039821d1e46506c0628e61002a0e740a48f1902c605ac39d8f271e62077c79781a10ada0e3c0d381091e26052c2f841df818a39840278015029e515c3c180270f1e08da0b5c0c507c239820a4c073009e00b40df81e502be017c35c86c10d561ce46fe87b103be08d417d85e10f0503d678f80f51e6103f67918285288503d614380f50ae2052207ac0fd042a3ccc0628e6102d6084478d8591041e3c7407a821300e6495c791928b243a1ae403080c51cc20ef41e28f251e5a210c9a0886b1e5d05ae14382151e660314730820f1e3a03d492b921d0d7208bc793843502d508be0628e6128a203140308e6082d70ec400240fd818a39840de8286818b08bc0628f33060603f478d8f31036e05ac7938573018a3ccc78b821b04423c74791925723222112181cf310606511478f4303818a052217ac03f00c508be062822e85c351047894237804a0ccc19d8f251e520ed4853416b818a3ccc10a8f1f1e623c5c10f821b04423c6c78e8f23036e05840b5856d033e4a2c39a9445108905ae78b80c51e660884791814104363c7403982151e3e3cc410f8f1b036e014ca0d8f2b0c0e211439a873125161e0c48d842508520a147948f2f1e260cec92440c59e620054062856d0ae215bc78d8f27042e3c74795945f085617ec11b8f19007a058c012832b06660cec0b58f251e520e749ac42379e6203142b6856f1e4e3cac2fd842b28be15c478d82171e3a05ac1ce84430f2a1ce41088f1f0382077e0f2823682d74fec03340c59e5601ac0b58f2d018a3c9c79885c11e3e0f449e0416b82d6206c0628f271e620ea42fd945f086a01549ff87930f2e491c1c4838b066212547948f1305ea4c220b5c0c51e4e3cc42e08f1f0bb608442c840c59e6200546948d27018a077c78f81b70382072c78d8f191e4200f40b1802506660cf419f91b704da161c32181a90cda05aa0efc0c504221f8c78d40c5818a3c6c17080c51e363c5c10e8f2302820c5c795842b1e6217f411285db1e56184c41c883723cd03167988f17018a3cbc0a183031e460c1c78f941b0bfa077c4224307818a3cbc78b8143086e083c1f18f1c860710dc7988f17283a084c78f40c59e623c5c0628095028204f47918f15282a1c4a062cf311e2e031478f941b0bfa077c4228f23268245da0efc053002a1cd4398928b1aae067c9348f2902b63c6419d803d004903161078f1d0426495c791870f25721eec0ef8285018a3c4a0efd2570e1e4ae438592c9002a0c0c0ef851d071a0c1a0efd2570e1649640b082fd03be17ac1f1c58b25990c0e00a83e306060e3678a82df024a139427b8f290862508c1f54327802a040a17acf17028604f47978f7d1e29068e213839f13f9068610881a11e5a0f046948d271e3e068c1cd848f096e12c478986ed0d7248040d4827f043a03ec0a58f228347068479683c128be0cac199833b1e4a3ca42128217043e3c74799860326b106864219467094a3c948b6802f1e523cc41088f1f039a181c51d4115836a506c93d806081f33c4c0a587be81eb516473040c5802a040c080848f096e09fc797869524b6148428e82df09ca049478a401581ea3c9ca0c8015022a3c6c07a8f27018a3c4c2c580f91e6615dc0d18f2304260bd207cc015022a3c6c0628f13015a088410d8f231e3a052c1428dbc802b162c0628f1328e2045478d80f51e4e005479182130432088478f8f1d1e6601cc0b08577283e202a00ac0c51e26123c08a8f1b050a005479780f91e2a068403a8f29047313dc29241a184723c7c08a8f1b018a3c4c028801924964a2c0d08f3304363c742c0891a834303d47938577283e068211cc1151e3603d479380c51e26014410a820f1e663c742bb807323ea4c0a08ac2111e3e506c0628f13043a3c8c0a58e0a802b005478d821d1e46005478d82111e3e506c0628f13029a382a00ac0151e3e03d479382391e6615dc07a8f27018a3c4c056820f04263c747918285022a2cea11cc01501fb085478f4015818a3c4c0a680f51e4e125c056941b002a3ccc36d807304363c7200ad41b018a3c4c0a680f51e4e125c2bb941f0ef600541c640f981f208e40a440f99e3e506c11c8f3301f23c6c0628f1301ea3c9c110821b1e463c74142941901f908e607a8f2705ea03e478d80c51e26084c79182850b1608e217ad4471e3d08e607a8f27086a08e207cc0f928360b861088f1e81f3) (q (ReplayFast.packedGroup 6 0x317c7c78a9e9ee34bd497d85b114bd3db680090391f1211347f04e9b80f200125b7c37d06f2174c954441d96de033c72b400f9d36003c20e4231844e08c457a464f8ca6193a7b5c07300de01d47b54f3389b6141c2464c85a43e1a146ff4c83a2c2122a5bbcc8516ed118e34c869f19051186340864308c611840124f318bae45fa116ca9f143608b4527460b982e182c6134f2f843e3e8a5ecc42b17b136a627f8da888cb11f42324415882a352a796c48101d53cae7958145027e052c8034f2b9e5604f40a38fe69e573f947f1482d905a14b2759c4c512f90bae1758eb2947b192451e4d73a63635ca794d12d218e170c8914f27828605347f4405380a2014c7f74f259afa28ac791c17902f62ab2790c8ab019e240a78fca070d36281278ec911123e13144894b3ba5760012592cb3b1649107e284841e8b03089c0bc858089370d3c96d849a9e37473401093309e3318d431f858e883f107c97584189c8b05ec722859f26e13c5e0678449069e46523bfd36d0e590f1e26191a70efe0f1a78ace890a6a47f2744c59d0a6a3e7a733c45901cd39161618e669c573a247228e2a978b2d5c5e24f1384263e1a77cc0ff01953bde1ca92a689d7043422582e589d60b92777c4af0cda4844a064ec188a6376a6c5c2f71b153a9e4bf88ad019e2412744c2f905c9398675991b102390f8e12483e285230a441884e579cae09a2084c5230a59030e06181089733047427e40c7818e048a327c6550c9e2e625dec13d177932a609e8ca89c9702a49ff44f3875213ca715c2bd1c551bae21586ea8227152408940338a9200ca723c4db05d9348e3148d228b8314242e04e2f884e516a714c5d72055382e28694068de347843784d0d8b9e34326fec0991f35375e12090e48a8719a42a14dbd89223faa61bc5d1186d35ce2808d729b57114c89a4b558c5e18dc2fa85930d02466c5aa4d99a39a00841098bfc97f3093c5fc4b1fa3462c7a607c5d1181d31ce2e88c729afb098499d482d89fe4d5a114c0530451045e41681169aef09649b545b38b6648e26b3c333067a122a69dc823083d2ef604d8bbc9a6b039c07580491b9d04460a28110829307fc0a44d29808a0cd4207837a9a4f13dc1fb4327864e503c1d783a707423bc2193c3271a4e0eec1d98ef69a4f44741e08eec864f0c9c88f4d238c6218fc31b85ea9a13038406d89cc9007134c14a880299ff17446884cf98bae4d3a67bc65f246d21762e8824110ba30da41fc50f107d33d63318c9f043e49c2679c3db15020f62674c53d22c649c25edcbdb18b5337e2eb8d1099af03349ef4ccd90461b42658c5d72479326e29a932a98770d3c5ed929697df19246ef4bdb9c8e1e7a5e6c65921552ec62848530864f0c9c89b4b6f819e11da59dcb3b19d2179c6774b3b8bbe178c6724b2599da33d42ee8cf2955f0d94952482d955e131c4164aaf929e13144a84aa18a1a1212542c049278929f629e936094cb12f405c8ad28b4b16949dd4a3ba4220ab251cc2d120f527f616882750c6a19ea4f8c4dd22f5276629a849a852b114c6ca848500920dec0108339066a0ccc25e91f702020a5403288609237093c5f747ef849a1fba441c03506a246f403e486d82fa1f0c39f87d38fa6154a0cec19d0b1d21ae287813a90bb06440ca85d12561070e0d781c7215106b60e181ac908b0af447848398d322a8241bc69b154520ae08d8524901724dc404c6a312b51f8e09f81528f7f12a408347bb86b64a923d8d36d0a8e46ac00d80e68f570924557477b86ca402237ccef107fa3bba0b8c6f902e229923afc04921420df239dc90d057a24da39ccd0f07251cc600d801f01d11c8609f88828e3f007c0118f771afa0df20b8c1710df20d2452c471381be03644e6470f80922f4a37ccc9b02e11bde4538979019e23fa37ac0cf1afd132e211850307ee106a048c4cb0f561eb48ef8701070e025404881528ddb0be41808bec8db746bc9018ae88daf0d3c9db46c1817e412a35bd2370d6e4caa35ac5c71c960b8a34bc5d123911a566ba818905c119e605d811e8be3010404345eb9a1e0e5a2f0c189060f1a341838dab04f516e632591bf04da190a2d3c64b16722ff4321458d965a2dba0e1ce890376070a062c0c50b7216342d985a719ad16362dc858d19bd06b674481c3037206b475645c18c4a18bc8be458d8a9216e454243eb82f60fac135458b803e00640c94581a792154a2bbcd750acd155628693ce8a43173c8b5451f8a3e42e483e81af1e21147e6bb8ec1038e411a28ec5d11d4d146633085b5098a3e4416086b489d32ce413d44b18ace18fc13d449b869e15421b8c37125cd125629e93948873451481b443781be09ea21ac24f04ea36640c380ff00490fae8c1855487c705ec8f643e1866a0fda07cc0f91ee23d7c0f28f6c871b033c274438b8c8e4a1a193d40f076e3be2183c36106ea120c59e430383da1b5c13142fb86c63e92170c5d50ad10a1e85b82851ffd08de0ec900c845f042c6b341df83b243320d0c18701ca09ea0cec63f0c620aaa0a4c043011245bc60a411597622c9417f8301124503f601d8cf881f303e485e81e920b103e60f581e7209903d60548cf6818b38a442e92f118bd000e0508002801b094413d4005801a0014a388f12800b0014193401586660e4a002c0151e4603e40028f27018a) (ReplayFast.packedGroup 6 0x347c937845aa82b0fc4950540f80920dfaa06c34d06962582a05c64313c211f467e53cfa79e2102a03c4c913014ffe34c920a898f131c4c653fb8c96114c8a38dab01ba502a9f1c3470ab12b4e7ff8ad31ae14d9e0b9827326ce1562705ce0b27bf094c901837116714f3e1b58359240645849f153578a1634dc05d81369fd7143c7f54f9381c63ffc7d5818d1f25116e291845aa687247416088caa5c307fc0445005867a45927a6c36926ae4b826eac365274614242e986371c81368e26d8dcf1baa368c1ac83f099a7063424a4cc39986113c6694eb39d66262269ac0bb1a693cf612393949b2f13446cb4b7386c6108a5b0cb6116e52abe29d8e4c897f12ec1e584be95272a4c79e8f4d2009132e2e6877b06ca2abc4258c150a7e132a5cac23f0c2519463288b948f7718fc12982550f753fae07193fc9b07008c010801d03263faa569c36b06b22ce227dcd831165116e22d84fb26851176010845d15a54f26320825515a54f1613a827d01be2ce29e0cb6504f54eee5b28b3904ed4ede1608920974f09d413b858b174d44d61299134972b194c32a8b94a1a7434c20353b18a462eca9cac0cf1cb14b563418beea2c7204c3b04f93830a458222cc50f01c631947fd848708b245c26d1d2a11b4528f62eb8a3c875b0eb47714eed8c92458a431cf9310c64b547764b7d96fa3b6c1d890f68de31bc41924a65a28e3b041c88a64a057174c8155391809203a29b8c2471cad4dae27f8b98a6c3138c3f2441d849210729abc185031a458442052bb8c8e157c95d534f86be4e8a96dc21725b52c1e58380e8a683010c023813aa67714f4938833326e94c6e22f8cd4a6130dbc9d152eb8ce2329293ec35b0acd40460ec810d2021293693e92eb0b76293297ec8cf25f71a6c46552f18d32233a674d2a90d1a4e3c2988ce90a594bae93e88398d3e20e2970c567096214fc2a09202a5b708441034ce9908633a27a2c6a126c63d12966c4d5272149f65c5927ca4b7496c03252418736490266ac66d19a94aee23c8642a57319b4229925e9def204c036856a96bb14fc77b4a978d322a5c5ae52b185ba0aba91fc5cd1e25107e90a85cf247e107a88fc683223d4a9e452896700f223824bcd209234a0f6a262c4c512f1448e3419122898b13144c2523f8bb648fa8d5d1ab165d2c661ac8b1894b313fc34745b3804600740c945a98b6629642d985a8a54311542809287973202ec27e527d8d3249f2941c2210c2549f646785b5133d497e32486430d0e121a92dcf010de1495618782aaa49347e410546158d121852649c27723ce324a920c3d924be018a91cc6990d42294291bc24f0532040c05c8276a40703949014d338b2234cc2c7519f840e467c10452158b9e1832760cdab1d8142ce8598486a42736ac2678ec186f63b02905c98d098a2602305d1fb0b5a1a8430552058176048a901c0dd004947f61848322833b19ac10982150339305e34f86a1182d47ee34f9204a3eb069464851e781720aba72bc449019e395c23851bd88ba502a8dbc0bb01d146be9208aa69767141c5d94bc5899e3b025d9c4cf0a552dfe2e7902a96d30ca4109832296af020c288813690d7173c747448d891a020c4354ad78a1242da376ce2715ad0be617c86ed16d11c8601687208ddb0be43768bb285f32f1417c8b5716fd1dfe3bf83f0a31f09340ec918ea33f010c0ca4da184c61d0c3ee8da11ad1464629b87550eae1f1436a87dd0aae18041ff85ca989717445f745a98b52312a8c7c3df089e04348c784eea2fb012c8b051778d4224da8b7c7c10fae4f328b1c453281545761368e049ce3122c7d1845908ae061c0c08024862f3b4418b8e989cdf09249df46f98df239c41fd84011cdd12362878487091a115c1bd8045027534761368d1ca28b4ec439c513ba3e634da89bc19b1f8d447688e889aa26b1cc413d411f823e19e42c5800c9e9705e471c82270f961c647a551338bb64caa896c7d90f9d448e3258520a23f4bb4019511d819e23ca85ec34f129942de2eb8e40a14f32c40895083849a47f282cc299020d1fbe29b87ee9b43176c2e24ac79b422b1a826c5d716b1412e26085308b7f16fc7f84a5b8bae020c10545bf8b7e1f2a52cc5b50b36296a2d4c5a914b12a861ae8aa0897312e4335839a96cb037c5b250478172040a37cc6f91cd92ace29d8ab2a07306242ea8b70a067174c80cc5091c81401e2e78a3ca003091c1334fa39f4609ea7ffc0e31ae219047d54ffb81c635c43208486835706ac6824fef8b9e39027f5c0e904f53fa67b481cf1cd13f9e27091c497b70d3429a8bda83ef01e40fb4fe58b3e4a8a6cfc5011b3d3f8e7cc84dd0c664c027f0c875025e39aa1c3c427070d3e8e320848a9f3f17546884f9b8106175c1064f918286054a7c7c0e31f56190413b4f898ba2390275ec1bf1d79336628393e698af3e247c78cd90b6e315a7c7c5ab0b3e313a7c4ca5f151a167454a44f389e63c24970913a9efb420c0dc8ec49e5f18fc31a8f2f0b2534760258d1c89e74bf42798efc9ee30d949d14f4b8b3e45727a0d1b50c62159a79dc54102c61592001cc311e064524899903300063fea626cc4d1e811b4669792510a121b4262fd02d202a04a47ec4c4d9e9604bc0948f3a889b40d47c2844d1fbd16fe39781ee8a53317c29492fb189a16fc5454c5f9ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465e5b481df22320b44242845721824dfa88cc50703bd313631c845700963096803837a96fb4984032931523c119e612886790fe92a465be8a9097e3316418f806496fb17342a085689567148468688231dbd2a7633987fd0f862a72548c5cd0ad218fc29f8c24850f44641438bf095170b449bf4a899aa23cba543cc4d035e2a4a53ac8010fa21ff43e18a752546396c5484a75950e2a2c53a8ab315111af65398b7c83871af40e19072a2b73ff41db8ff4a2b3419c85181af1dd1453674682851d7d2a7634c8a8f153a2afc5344c25a40609ea5becb69056a2df461242a9a30e0aa282bd0571d6944a61c984f2a24b0d848b850fb873213ca864d0c903c143d64c589950a2e26ca845c23b0651318634d88ce98a7208c27947cf8d3e4d0a2b9cc6118a515c659c87ce8adf15bc2b8857321f515be849856f213d20de41b8a9ea0af424c63ac3ab212d19ee41c88cc883713cc9bf41df80d619ec0ef8ebd181e31d40ef8a39083531d60ef8a3909c6045c3be867b0b9a15ac623863f0a7e09ec8198cfc8837045c271937f18ea1f9400a87e51046410c0b8841b289e0212821d129224a0f0c7794c7598ea16dc526899c9d9f29344664ebd842208741924eab9d7a3b3c75581b520ad3af68458ebd20852c1e0248b069b0709bc0248d8306f943ce97888cca1ab01241be50c187261f9280acadf123d38ce31a8ba683bf19ec0ef82d109c650f411f867a912b22a444a88971122227472f88a283bf405433d929f06520c8c6228277182a08641758635237e138c08b8e33115a22a444b8891149a077a80ac67b04e609c494f8b8b174d2f3e81690151efe2f3c77a4c2f9d524302530ca610d32297a0f4d03d1ec607a483f4999833630ba33dc67b133248946c84999a8a2138a4c8c97b133226449d7896aa1734e0c1be50b184220874190467b80d619ea74ed43b0ac9170e2e191588cf719ec33884e31c4e3a7433d867109c6293408b91291e1a389c1db9150a02f008400e80e899e30b842ea868f082a33c27c2ce33125e226c44f8349113919ee33d8eb1856a2da2754cea91d613ae675c87589d633c0c0dd8eb09d730cd40c2837c9d53073c0dc8f7d2172170c8584ea59d4a3aa41cf8ea298c3465c6304eb19d623ae2431c0a102ad13ce43184f284fb0124025827c9e073c0c76285c31e213a7600a87e496fb19ec5be94348d7b0edc74e8f8520f242d480b812b0d79359e1398d670725433e8ad90cf0b8645327f9c3ab22a9016e74c805b1ce53e9e91a881300da3e8a76fc7770ec60e7c3b94df1a4f237c41e183b51dad37c676e83b721e532d6240835d288930ce320848896fb137491249fd96fa3b7488083ab21f11f3e90182768cf71f3c26081171be227f416890d50cf618d43318aed04ee17d402380e900420e5c91a8cb51f4e3fcc61990fa996b322487a8ede9913177c64c85e7098632d23e7c7cf15aa3222903ca6707be2a0a54ac5bd0b462a52644c9af0f9f0b4494687cf240e478c8df85f5232e18d4882827504ee011c0748021072e43ec40993051dbe322484f52078f9e0b448f1917b237e17d4317863504ea09dc409804701d200841cb920706f240cc5425207a40e17742ef89a6a36f1a6c4cf51818d362632881c69b13011f3e4ad8989251a1f3c4be4cc98cb24cd23e7c44905a226c448e88cb220648c48c0899b0f9e33243a991b711ce08dc49851038b56440a8c0c659266a440e8f189a298c33e9c63050f587760ebc87a815d21f526a613a8277008e46024d0cd9105a22684260917a93430b448f184e1135217d488189a10bc626b2a2ad0fb213e15cc88253ad869a4eb462d4c25984a51446c8541d96fa507293cd1011db60ef48784cc9a4f20624664827c98a7314c62e545185a22da2a25c43b06920f1a949c2d123c53f2e3408fca9b1b35d42578860990736341b7850d0ba6108c0218c8325260212a24c45505ae0cd427e4b459c0227345a24c73810e31ca18ac31503dd511e1b78f928c3b187423a46cd8312175c13d94470c7e1b32a23c18904f613a431f8d9aa65714ec2f3932aa26714ec8994fcb8baa191c7e54c6598ca3e8c1ba8b3c8d2b060427445e18bc2062434a8d9d18ca0dd459c5445a14e09da16bc45505ad11a62348e5aa88719c4611533382f64ccaa20c2630c3619ca7c7cf8f06c2282aa1cc8bf158e22f2a17d1f3246a04ea8dbc251104a31143fa818d236d50a61b08b389d9b3b3449d54238d0213fc7c44f219e4225f29efc69917ed29963348453099e29929cec5d50aca18fc9ce51b3815246ca9ced39d16d94d3e32592dc8d2b486434a82e10c7e06825fcc63917f1429e32093de96bb14f45ae419d8422067262bc511214d16a62d48c5697b302ac5ec4acb873a2b2a5dac0a917692c7658e8f929ff7143c7fd4465866e11925f4c02117d1310e3438c42854714fc9a740c38546030aa0fc68504170834107820aa6ef1a1c01c803b0275490e18592428d6f197c35b5359884a4d62401c66510050566050815897f318f45fc471f80361c7a07ac14301e92b2e1e19376898b13144d240a381462b2a5dac14302a92ace32e8ab294172ed49e2442194b6282c210541da1e643e41cf91009993012466450d5a1aa041412a8276a837174c2b25419810201242115417a2223ba41d2910a9c1719041378e0a88b7) (ReplayFast.packedGroup 6 0x2f3a2f0c23f0145150e90c854301ca0132114c2d103be192c11485d90cf609b40c6818502fe285c2f0467b84520b2c0ef943b15121592114c2d103be19ec114914706ed19ee16885d906ee2d8c90183330bc31f949bf45d985a208a613e937e83ef29844f781f7157225720fbc7fd10021c9c38b81d10bb207dc11445d99592066c55845c9950e3992092d2071535028e16880a304e6049437986e1149a1d3490786e90e1a0c94094821d138e06dc3954345809642e2092c12520660d121dcd035075640c21a2c125014609b416881df0c96142456b937f0b162ec429684a5094e2dec70284f284fb178413e83c507720efc778430ba2b63a32092c0a3024a06240c6808d05a209cc192821d07020c2a114c99916f104960518325043a09cc0ef914704da0b443258377024a060428e85290dda1b841a284f304fa12ac25684a1096a49bc2528d0f0a8e36442b6857f04323ca478190cf076e3c9c85a91552292432c11490e28617488c144867a824b028c13981df228e0ddc192821d04da05cc168858b226208648fb86f10616130423d85290bb21bb472084f309fe149c937882d024a08841bb8991219e3ca479381711cf639ac43a8ab5254e21e444f93af11450c2e19280a30b1644c410e827303be451c13682d1062636a4185811f0fe90c2e1bb937f024a3e147a38e6507760f1462f42899fc239ea0bfc53d18c646f401240f99fba38747e940a3814603e481985d3205618dc2b483e100ca086438340f981460b440ef864b02fe451c13d800d096244d431d863f19e248240f08ebd1d2622c476780f882ff028c16581df02fe133c89a8dad0ad64e3c34681a91d26077c2678dad05121294296428985a213cc530417f83be028c19292af16ba3a72051c2d103be05fc29486e10146406456b8289099e44d4185800d26fe07842848ebd1d2622c407c841714d614b2185c1df0512133c89a82d102fe14a437080a315ae0c9475e8e9311620c2c0f091dd01f10a265d880a385a205fc29481df0146133c144827b04aa0ddc1928ebd23ee0bac74981711dea41cc7fa902d18be1c82144c1df0146133c26082d102fe14a41bb82b5064a3af49578e9302e23bd486f8ff5215240b43f588c5119a0a24a1c40a385a205fc29481df014609ec9bf914706ee0c941a2892e81470b440bf85c90145178613e8345868a0eec1d98f08868b3bd41e0912681470ddc1898ebd1d2605c41a280a3119a132445f45c984de0b440bf85290dc20b2c0ef92191b562f147768a5e82ff212c532913505a209842e4800d02fd1726532913505a2077c13085c902ff303c0f0837706263af474981711d9e05fa2e4c26f0fea172433c8523017620b20bfcef520e6437c0bf90c6814717840518041247529960ef84cf1762077c5e2914705964ec41688a6516c616a40d4851d1d26482433c81e115212a2631f8b5d0d5e09ea53ac02106f90c1e1838c64925f0ddc18982eb043a24bc755817094d7129427945438cd2150c4e685a694bf2d8c1bd81a906663a4c3f2834481473bcc05190dc8bc33bcc86e8a6b0147028c83843459c4e297a0efc06b28a22da41a2805b09c61784a23805b068a138c2f08e0b1ae2038c6f5850f026a34dc0ef864b0a521b8496e841725ce359c29684f309ea389c0898c4e8bc3016c1a284e301c634dc2878a750bc231940c6808894eb016c1a284e301c6143c69b82cb03be192c29486e125ba2acc0228def1d7a29d4406940494eb138c1a38529056a13046b8937f1d262a24466864f14ea19ca559c0e30a1e3ffc738934101111be654e837716c6038c7fd917d090d1af62b384b10a8214fc5b2457781be09cc2bb427da08609f41da83b71e1909f678283bd22a1077e02d86f903be1af4168827d0b9a46fc3178b0c84fb1be402d81df0d7a0b4413e8ab306ee0df419493db066a3c02559ca9d05a2038c59b8cb504ee501431d92d68d7b016c27180e31a6e2e2c02286bd01c6143c09a900706ba37ac93a819316791af6071850f026a2e2c3258f9d0d7a50148e692ec8d7b038c69b80451ae218ec35e8bee83bf48940ef4a9d8a1e14441bb41df8df2016c0ef8b8b153a038c7fd8c4d090d2a765c586f9022e0ddc3be8fee8df30d140ef86f905a23e2a37cc05b09c6038c7ff8fab1a6e18e49a090071c821af66f7847ba5060c921a2c2ed00b5077e285805b83be016c2838fa680b72da40ef86bd068a016c139826d08f611fc23c86f90b9a0dbc892919323924984907806520b2032a37cc34500b61af428e942d280911ee1a2805b00962da413986bd03be4464243863908ae401c8c9837a80b70d1435e8b6905a20b2c0ef92190a0e1be4260848104f6003463282531c16303c9bf8a89035216a490482b5023a016c23d8a87257d2a4607c91d68df339d40ef434596d20b440ef834504e6141c245845722524dfa23dc8cd0ca22a721a2cb6905a2077c1a284c11bb6115c9bf84c121810d165b482d126fe1af423d851d068911ee34081df22323e8c8cb847b16d209bc35e864b09e643ec2bf8b94868b44a45b486bd0c9644640ef919718a62acc87d92190c963e8c0118679024607845f880e5011a11ec13782cb020a2a4416882b5139a38341a2864d0afe161c309831f0df229344ce85b711991be60e18a9d1199070e79591590386453437c8f031705)) (q (ReplayFast.packedGroup 6 0x2c942fa883712662ce45c681d923a12ce6842904f035e3b1a3fad017019a193c52684ff0fea111c54bc699194a482c71e867285e31a043258a96859309ec965866f0c960b2459b80e9202e00ec17883f524b52cde5a78a7999b2000a164cb4f000609d415a82c9226a0d6c9c58307800629e44d0830715110b265a78f4d000508c646282c9128108b6118822c965b27845644b1d948a1a8c52e4b1199b248d2545c64b16bd299e4ca83df12dd0afe15f8c6c938f271c5338079143508c61188c2704622a2a580c17918312bd68b78ff085e70d241c28f7a823f094408f82f29593059c68946958d2a009255cc04325c12ad6723800288b32c747c784591f2609b495d4ab38cbe066c2cf8e4f1c712a46a0793f704f51d2e3a587c31fc92a2e1158ac48b4b485c89685a4950706a498292b28ae3068413a81810ae119863308b970cba2e92330c65f0cc232da2a5c2b50a9529e63e7854a946b05e45488e3918f524be50d8a831536271c53c8a351482463c533465195162672183c8ad134a24cc48f8995060e23a22a5c54b0d3e24ba2a5ca4d0ca219cc3fe828d0d3e2acc2a5899307be25b2532c96f115a24cc48f899514ca23a2559c97d132624c481188aa9563039477649cd939a3832178d0170e620bc2183c24d021a0c1a2bcc3850af11cb63968f9d26d52abe956834b154d2a5ea0a834125412a4e7a18b0100092a2e48f8933049a2a2a548c5571c4214d46724a8b923e25bc4d2898b12fe197c29a844923b12a266778c81175a330457a8a0519a2463c5f04a87868e2102535c26f2815299603c8a648d83009436080b9097529960868f3494c32cec7d84a5f808203a252cc0bf09fe1fd2178c5471ecd0aa615482f0942f07644d549efa5863a1a4f2c5071bb642cc4f249eb81060d5c79849998c6a0e3c9e4492f9d6626ba40ec481103922a6774910b076e445a43ac875282d09e63258e0504f121d643a8ee10762441a43ac3bd07463b8a416c94f217a255240ed01721a91fd61f892868fd70dd4a1447bf877a0f0c88447278b5e4ea2390d11b22260ec477545798a6a15e46f285528df31be464c8c968b1b2f2c2c68301165a2eda37ccca71c5a328a2f1cc89192e130c65985e319751bc637883a707823bfa378cf0b075e44f2376cf0707864a2477d46d99dd2445c1d591108cf727ac34e8ac500f22fd233cd3f116220bf417f8b5a8bb316644d745c38a42388a2bbc68114b1150e88a8ee70756443a275cb35129112ae03c8f72894f1a6c4b644a3915a43d44ca891f12fe13ac49942a5964a0a9224fc34f12fd000e035800288b7204c91a827a88370c3419143a5a78a06040c393ba860f17745574229899e2f141998ec08007000c5b441f7899e39d20efd1431fe63c420e4c573220901661d290748007077c24782cb000601648ba81c3063e019437283dd10e248ac3bb81db0f7e3c6c213870904221ba497c872a83871c340b48325032f1d3411086a682d304f409f86e9032e1c22051c5290dc1016602c90332032000c0ef8d5d0c96028c20b816924564ba4253826f0e1d028e16880590006077c05181698a2214c2090c1892739016600182cb03be192c02c81210a164b742b081c302d204d20e1c64b03be357428580df04de341c29884a72455048602c80030596077c32581210a164b7409a816904da1574176922b093e129c3214169801a09ec31a845b1c0d0486001805901b215da02cc00303be016409086f880b3000c02c82d103be028e285852d094a106a02cc2ed00070b44051831f00060194340919b26fe0f8476f4003800640cc0018ad703ee192c05180030386072418f82d103be123c114826d04e63054108804b0b16064c4ea90b91dda05a45bd8f6b200e16a425a84a326fe2e0461890f300b2488a114c1f70c96000c0e182d103be14242909019099e14b420b8d83094a127c253827b001a3af436c8e610bea43cc2e4851f114e22a42f388ae83ef2ec400141c383be176400182d108361294820417f93360d344be404da296170c8664003845201340e185e1000604266ce81890c7e4972001c2290386178402684c101460c7c11282d105960ad40ef848f0c964824084817304da08440c681850ac2157c0bf868f096a128c23f8db50a4e000c0918a9712b9048e54b88cd0b562692001c1f7170230c4001807521e64afc02cc12325860ee402c812f1ef23da46f98f3882473a1c74c812f1ce504260e192090452178402682d103be12ac183827b001a468c31f8ebd0aca1a3408481230a8517862408dac8957311c8c9863f0a7e11fc67e827a8387013411481df0c96070c136818d030a05fc2f084ab1a1e0e522f0c4f31515070e02680a305a2159c9c5938f0a7e08441ca84f314c215cc10a851e809b077c114804d0243133c1bb404d814608ec05182cb009a084460a827303be0c7c11482d10b162a2c27984ad047e14a41859223041e207480a811d15260a1471a404d814608ec0ef80a3063e08a416882cb0c96178429486ed09e612ac2568211011601346e48d1f042a0e546878251041e04840e190f28a8743cc2e49222809b022c16881df0bc21bb427983910a8609ec0268b388a870b2c16880a303be0c7c11485e10dda13cc32584a10422022c2a184a50a5a13fc8ce84ad0a520c4c137857f0cf2083c90281c302e2) (q (ReplayFast.packedGroup 6 0x28d60c882410d2e17445f7863916fa1fdca2645b580b605cc2da8b9114e24c446514a3180b60644338851d19b528b62f8820a944b145c7ea42f18d320bc223ac34f08e90b1e086924c858305e40fa405b80b62b3215dc2c1058e0aec5184a218bb635a2509c17d00f23d6202dc05b060e40dc610482d92ce25dc1a489548f9f503441642c18582288202dc30700b61f3a4f9c17d125d016e02d8307056a4a7a02dc307056a1314338882500b5121e24390b324d61212138c2710321277e2cf8c9a93a31404a2442d78a020b5a4e5c2b9266526666ea80028e5b008498d41fd88ae2a8201ec06326ee47e401e801b283e18ec01d827b0d0e18e401f848b1a9e491434181e11b6e36fc340801d0d0a108c1fa8dc31a620ffc0fe8d81025a27cc0ec89de84e309c468e4715865e4d62330c17d2321186e91b81068b5f16bc5ed4149a70205222ffc6991cf9080e3468203249d16ee1238249145916d6130834f0ab21f2c3a389988947141c22a8da309461cb43304307860e152e28e8a7289f735a42ed8e1689d3008406c84e8860f1a6438a854b1afa13ec81b8307149a16d4475886d0ffa16ec3e5874704c6186c04b8672898f336426345b589f640dc38a8699060e141c2a58d7d149a23ac43687fd13961f2c3a3826304d6186c06686730982121c4e885ff1a4a4c5c2da49d1a28e131a4e5ca4d0b77154c30b8673098239d22a5c69909f640dc483430792e216ec4838d7d149a23ac43687fd0a961f2c3a382630c3619cc1838a77241516ee4838971149a35f42dd89990e861f1c2a5c5590a960d3c53849999cfa09aa2a5d1e92102152a2ddcae113a20d3c06792c689f7293427d45ad8b7616b456045bb942616ec57747ef82f62aa227dc4fb25e11fae8c18d3c89f71fbc27d47158d3202344cf44fb811a1a6438a84fb133e23ac0bc800314ee193c90586730ffa1f0c7f891e918fe152e1a78ca289f71c5404686990ce213ec791854a89f72d245d184fb15e11c5604686990ce21fac02d8715001a4b2c4cf88eb02f225c4839834f13ea24be03c8f5e8fd71a64046867105b203ac4cf8f230fd520161a7834b187d1fd61a785588fdf29e404686990ce20b644cf8f2320c11fae73e8fb48fb71a7c7904715811a19c402d8251001a405c548469181fe28ea33dc44f1d910dd61ba83611b19131e263895e8cdf4c0485991c285530c246f68217055119862518d9e8c33114c6ca90b30c31194661e80648c334db466a80e68b6b233c4838b9d126913ee04b84fa8a970b648304519819e186480e86728a0b175495444fb8caa20149a842c185822bf2264c5d518220e2a262c4fb05820b1c47644a3a6da505224fc671139511762c682f9070a2d821f6c66d0c8612f414c806487ab141429243d38006388a1c7c63f0a7e15049e0435b842e4e5a183d40712bd0bc65f5894a85931324972405b8d32125402d808d0d320b244b88acd25e21acc00186991242135489a869905e219a41c789990f3a117454842f18352269c45788eb033614d40bc807915661c547aa838300ae48241ea42c994f22b32046cb8b14e5016e02d8245060e0f4c04682c912660bc4582899d12fe262c22483ed0f320d6a1f6c6ad0a6e26aa1adc96f09464a5c27f904a85e32c14180899d172e2e1c5c78f1d08920d3c8d4853717510b2602d82530c820b249e78002859302341e9830700b6094c32082f10cf61a741f68c19279e2aba046c3070592016c12a82530c7e023418882db162e0d6c58787bb09c6045c87542c9860e016c31f87eb0ad21734164835a87db0c445878f57241241921e9c9b3060f0c1c1e984990d321acc327920b093e16d41f68980893f482c3278a7114d2293456344998d3212569db88ce87db2b1c4b843d380b62b34001864104a64f3a183c05b159a0b2631f825504a6023693e800280b7016c16483d304f6033424a800304ea02341f68933136648b424c408d856a02e405d8019011a008400f8307271a48b40d48a59125e3a4c18f8a64860f26cc05f80bb060e4aa4346913f0d362a22183c02114b20c1a24acb1705b60c4458789b30032023433d8f7487a70b2402d802104f6033405d80bf169e09d415a83d3056a03343278a4d092a4e34954868d227e2a5c34c869f1985125652682b50006033432784950b9a4e2c1a3849f0ce61ff4400879b0fa211dc5268699193a29c45c88ca32266183224fc4c12481125615a87f50a950b2690c805b859209ec59b84c5019a03a401d804900b624cc4d98495000612661eb88cd0706127c4bf899d093231bc5728a2519791266582844908e21e7c3cc87dd0f4a126434889ab279a0764474449f89820f6a24ac31105b62c3c58b934b21d2127c4b7405ba71a125402d835a898b2cdc13d82c9019a03a45a7800304ea334c15a83d38d32193c90588cf130213145c483d3174513164cf85b50a322b1c63843d38b6a2b1a1adc31105b6090c1168b0f162e4342178c2f10d3a293c5808ac485e3338c1e98af88593192c33782c90d0209ec06682f106b609d489a9017056a151c32184470fde2334328899d0cc213143ed8f1d0a6a24cc8418a348fdf1a64526864f241619cc3fe879b08e22f2464a8ca30fde2e424d0c69d15450d6e33782c904f60bc45a7800304ea44d407482b506b600ec9c5913503c206a400187f51342) (ReplayFast.packedGroup 6 0x15a20c5c63d03164582376c6810a06413236bc66d154116ce35091771e8a30241c28f828b2f106c15a8dd90589132e12d870488370ad420d443591d225bc0758ea701163a6c456437393f6132a1afc6ed1701080e691815d0ac5072e93a93a6838b1fb4388418786be0dcc257403d838a093c2a482b5007a19ac0e58187238e1c4c10183a50722069c155831b8442165a101d1c70e26037c67d866b049e0c6c15582210e81061e0e581c5049e0ad410191c719f6061c0fb89a9202e3bba101c1cb038a093c2a482b503ee2e9a0e5c03d038a093c15a91c70367069c4fa403d838a093c55d864b14620ad40d981cb0406418c67d91c701b2037c0b980cd086a16cc5558e2325da00f437045b395461a6c54f85d1264e1ca221ac66d038a093c55d864b1462152415a85b306360aac4d08aab135625fc21a822104264a6221ac54916be148422386d712dd080e15a81c50366093c2a48203086a2e9a2d9c5a11481080e0fb81b2839719b412780032162135415782ed1cea26a20d9cabb038a192c51882b5040606cc83191c714a2033431781cb1c4614844d5896f17fe4fe453841b384062aec5188a1b03962aec51881c5019a093c32582b503662acc3178e230ba2508c2908bef17ce26ac4b786d717fd06ce55d8a31038a093c3258549056a290467d8ba7008e162c2d98b11063627545fd862f0a4226844d581b3042a0fc46174a41845a090c5144a1b838a285e12782b504ed1ca678982b08397072c5558728934326845274203838a093c3258abb1462152415a9037000641248ff90b102e60c8c184861b055e18bc5588ae50652080c96e8225041e16cc1cd83d71522285c2e785a0942f286c7be8a1711d1286e50d8a9b0b7e2902572c2b5038a093c55d8a310a922e9c570c51d28692ac681b800323fe136c6794aab8b3e269251ac0dd156128a62fa8a2893eb19ac4fa4a29964a439a428d29f22ad1ca634e8a4e83972a8c2cf8cec838b2aec51882b5058a2b1c4288a29146a4a7c2db81c503962aac59091fd12022d34584853703de1ca439287c50fae38842e5834707ba33646868b28946b2aec1628ac7056a4a7c55d8851058a0ad48fe8a31157628a45558179058a0ad45848a35120121465638abb058a28c415a8ae1253e23340bd859f039623a44d2866b10a226ac49981d903de0924392927727b12b865638abb058a0ad494f8abb058a28c415a8ae102f623a48fe89ab126628d651a832895c328c455d88cc942f285c4994adf80d63ab2563ca31157650d2562c69d11e1130e261890095832c543794a51849e2acc8e34a278d361a8c5284a198bbe2bd23f7ca270fde2862513c17902fa289a156cbfb043a040c1564abb8cce4c72559cab3043a479c5fd4ab3a08e0ab2557c005167607ac7e44aad917a0d3c45f4a2b945622c40bd88d095532f9434d8be09543096c65f434186820fd2327c4d10c9e2a5e070836b1f552a2626e91c48af305f42ce857889871124261923094e3331460345ed814a17b2534d06b20de0eac7524a65900a4f5a52cc16f274128d611285be94633ac41784a2b82fa4f0a50ec5171a0527d699780b917f5276e1c290768cc30764330932c93af14844c8c8130dc11e9e00182f08e9f39f434d8f208e0b117c77c42038a160ca44e482031c8207fc696813686cf02041b38f30886b19b412782750302471c80b89a9242210d2327cb1920b9152e3a78e6705f512660ed8acc888b020c2888deb0f4e04da0edc499149a152c001811f024e29cc2858ab514ee193c82586730ffa2da43e18155060e05cc9a082731fe234dc04494231321055600185f7073a192c18983f90b9e2dfc2908d4723f21ddc38681db02d2055438284449393142c32586810aee20341008c2d24d926462a489908fe7020c6218ad68fdb30143a647a7817630aa211cc2b084519563178ec28a9719c416c8b688a33008c84444fb901a322a24ac191060d047e34c8495023d11a656b8ba6823f2b34526854b023d0d8e1b184fa823f11a408f851914e516d628493e68a33192c2e78b7f0a42351c92886e088d3047c234850d0c921e9c34c86710a32175c6ef8cb10aee1fcc2da824714b219548f681730c92175c6ef850d0a6e090424f92991bae1d0c3f685db03ae41541a3922e8b6b19242eb8ddf241e15dc2868cb116ce276c2da8b9e8fe7483c33889d716162d1c2dac10d05b2362228cc51908d21e9c34c811f0d3e16d49b48baf0fe62bda2dac5b5157639bc5b34519823e11a43d386990ce22ab466d85cf26d22c2c0ec8a2b1e4616fc9ae8af488d311a45eb87a70d322e449888a7088d32f5c3d3869908d227244ed44698d32248412386550a6e42ec28c87430e7a1f1c23486ac93934c444e445b5848e4c449df8a1c89f718ac420449f8bae0b2612084fa823f152408f42bb869a0b2208fc11f0d3225c208fcacd149a1a6424a811f14f20aea08fc54b00b60aec2d993f70d322b7c32a800302e623ac24f8ca313ea3fc403c87cb0f8e1cbc40081f50ce6075c0ec84c124162f246d4811e893f1954563920b0f3a0d3c02d9305226223ac46789a7115e01e40cd8f648577293424f82bb0b6a127c02d81731462091c34c91ed18fd28c634c8b888b6b127c34c8b2a893f29345668699093e1a64518805b0b6a28d452cc69f0ce220e45d793111b21)))) (q (q (ReplayFast.packedGroup 6 0x4dac06381050c7e32341708823286e000c00683110c9614848dc85890116048415681711525116e33184b12676087c6a88c9e85e30ddc421904085c3192c290944f18e509be06f827a81cb084c10340df80060b6c084826f04e6039491a80df01c6192c33187130c8640145b782e10e7213ca142c1c1039a3a82072c27304de000c16d81090cc6078414282f1243203944e642f1903a0b8480b923522510a1613982f1271d078600182db106a042600181090c76116c341831100ca0f74372845d10e1042600182db021213742a14109850a000c16d81e10212192c2e485e30aaa13aca0245e38a420dda2e4c2851026000c13e93ee8b2f0f0c1d48ee2850b150c00182db0b2e48d403684dd0509165e00182db0a8613742cb45b391be23641ef88e48a8701ac17081e10212192c29085428b2f0b842c6c3990fc9150e1bb90fa89d7141c7c4448998a2201461a42e180064fba0f0c1e102120b8400182db04ba01b40ae8489153a192c3478a9d1fc60ddc20b813a8913192c13780e30a861c3a170c00305b6192c244881304da0b8412e4489800601ac12e84eb001a1222275c00305b601ac12e864b04de0b8613e86750bd613ca0f0c10900060b6c32581e100da057412e82e1009609b42758bd30a8719d43f244eb85c2042437f84ea85c3042412e81e100da000c17084eb06ee1c7c0d485431d262b5c1214573803229d22a1c8bf1182231c46285af119513ae0018fe305b50b860ae806d03cb20743f241e180060b6c32581e10cea079413685eb04ba204c27941e580d60784170825d03ca0034001848987321166188811510e9079600182db0cea192c13792350e6217ac0d484f303c90b8600182db09ba07860f082e1102609f4255438fa6261222170c00305120b6a142cc3304f5078613981e1246a405c1cb83270e6206a491a81e5800617d42b9851f1639078600182db1bb606363198f9882430c442e4889482132e2c170815d00da000c16d8109031a19d409092b708b2090c7bb91a303520414154838f1d2617d4232800d062207840f285430e422d842c68a2f070a28dc85782851ff111963258a6a831b063408482e100060b6c144856116190a2652a827a831b04241708273009250ec5b6410985c20a24178810905c20a2400182db05e219d432584dd08ca0634136841b1a0d119600182430bea0574036800d0e3e0c440f081a91d2607942a181150e41079618882430bea15cc17c8a0d20d243140f290da85e3192c20d85e085130b841788289031217543668d4b04150a2617882e102ba01b42329305031a000c12187e50511119600182db05c20bc47f1824302ba01b400684eb08c9150e5138a9889d70c4427581150a8513ae2fa86f10bc62bb2232c3110bea15cc17c906921b63bac0df88ba85e30b84139800305b60bc46d685d31b610bc6241853085c3000c16d864b05c2119433a82f10d7a09b42f584f327dd119617682e188ca000c16d82e10cea0bc4258826d1716192c2f584f30957000c40542e180060b6c1708da725490b86255881304fa000c23282e1048612ac0c693050513204c44d88bb010a0a22255c4b108cb09cc35e8273246a09bc00182db0c96119433a856b0ace40249c585eb0baa18f412190131d2617d496584f30ae6235c4de8a5d0956294a232c27300063d0416d441b8ba645aa170cd9d031218fc17042f1a46a204c03684b0855b27144dd89c1136a26fc72f89b88553192c8ae423192be269c1c2898c8367096c8d8418ba6a623a20b2c4ff09f100f601e8b8b158d03662d086e0807b106c06c866d007a0ad48df823081b303640c5816525a206cc91f914e8367036433581650a7a165c127864b03164e34968804b030a118415a8dff08ca09da0b2c03d0b2e05949ea82308317059415a80d90cd646fc71141658b2e412406c824f056a06ca06cc5970316186c5c5859702ca0ad412791c701b20ab43338e2303170ad40b28597049e471c06c90b1061a0ac20b2c16505e2059452685970e52062c15a869121620c8c15491ff04321a6449a88cf11d626b40ec8f7c82cb2aec0b284ea85e7192c2bb416582ca2e2c0c5416595760bcc15a859703161a44394818502ca42c42fa90c923fe0f5c8b685b28e0b2c942fa91d31e3e2aa46c89011158505964d082b50b2e062c3488abb0e52192c2b082a90bea05942bb90b123fe49842d9c8371d523642154c24f05510bce15a859703161a4439489a12262000c3d38705149a16cc34c86a107320bca2d9d13102ba1a6435085b28e0b062c2cb8729056a1a4455d870513421e9c8989017022e138c47483970fda25ba3d3c59703161c1455d87a7056a093c559862f00061a444d485cd17dd26a6121822d135e28a454a8b029343062c3828597056a093c559862f20651fb64ae898b134a22b41c280791f011ca62cb82b519f516ce2d98c1e85e7300460f8c0913da2fb49b182f317ed1c1650b85968d23062467d418b8b2e062c30dc03d056a11a4118c231133911a63338a508317165c8248003087240dc127803d056a3f9c858832323fe186c157862f03162e9c80b846906fe4a7c1eb85f5043245b48fd8a8d1d5226aa0c5cab10b2d060e0c1818b108117fe257802516ee483c26545418a7e15022b4c5ff1d4d150633684af0d220092226c44d1ff9060e2ea85410306) (ReplayFast.packedGroup 6 0x3f4214842521364bdc84a4029806a48b475a88071ec600a404c871b073a0f2c02e9097213a4244361927b13721e5c0f3843f0409201e01a85f10a12477438d880709b6133c2408ccc900f00d42f8850923ba374c85b80ea8f1f37446e9880c8e3748b475a90930e36425c82b8427014a03f484884810f1e0fe421e81ad0f251e3e07e9091014a00d46a58cfd1ec60cd46fe90950d860ff4a30471ba126425c1ce922d1d6a109c05280fd212242740d687930887110ca1385fb040b421c10a909e81fb00d44dc800725e6201a01ac127006a3d8c0208133203e403c09e80fd2122425c05481530e0249ec00380631d6903f628580fd1d6a225429840fd806a3d8c80f8133201e04f409390970152054c380927b1ba2374c07e871b207a081496e46cb87f2103c3c740fd80ae1b2a01ac127006a424407e8eb5203e425c365807b813237f403d86bf21361c0c7c846cb8a1614c4915884320ad03ce84b8eb50782415c256909881af051401483c3137a37f41fc83fd0d72425407980d709ca498207ec035212222541764035806a026c80f4035824e00d484c89b51fda1b2c07e9235212e424c1ce842711511b2e0938eb5203e1b2c3f149b5806a426409380b9256a426c9168eb5203e050c0a986cb936a1c0201ac0351352403c1dd8dfd0d7e1c0c04acbbd203d00d6093809521260e8401a8401212d00d601a89bd1351025680f89bf1fda00d4093809507f201f4365870302a6050c84d84b7208d025680f8035024e271403e86c50d961d9c3818153012a050c0a0909b211e1c8c10c8221212a47bca2949bf806a049c4e087790d9626fc03e909307f227161ff926f2129270609387030fc6407a4dfcfd7212d26f66fe8099199d26ee1fe8f6280f702a40148dfd0d761afc363870300fa38445de83f900f500060548000835b3ad46e9927b1bfa01847b18b33029306b4102814893730fe420085f11ec526d693d92c52139166e4b3896f0b3625a24d4d22d1d6917662cd85d893432ccc46647e987864272375c09f1f8201f20f3c4010d921e4c3f486eb03ce202484f48838802220a4adca15204e42448078fc3256a426c03583cf212e424c081839d0252123c7178779248e1c0c3c987ff176924de9f6807c825704ac80f48a988024fb4429489587a248d2061c141027e423c0618fec90eb409c84c4845891e38ba03dd00f00f6425221fc42b087d1e3ea3590948003013c3c9878f24f603d4000805c90170f1484e4809843641fa3f6c7f30fd920166b08d5f0d1d1fb604185d70a122dcc2228f308b7f09240be8ff103b216fc8f687c1044a0ad493b92d9064108be1688655237d04e609c81d7045d19a60318760883b198c33484e2877f0d9413743819f7e3a1c0d78fc686cb18dc6cd87a7241e1a0434185d505464974984856302e606241a383650fda305493191f307021d343bb86e10c0e256c1d483bf0ee61df442187e7191e2f444fc841d16851fb6033868107ee496a3dfc1690e191e9e32380831886400a398c50f01c639c2394c5570c3b1e8430e472185964a7a38fc50b186e4d0442e46f1807a244c46086bd057a000c49e44fb814220a20e5d30b268213ec0e5819489f713ec0c846cda23a253a35ec8c1057223e235ac48118551a4634d890288f311e41be461b955e29821dcc3b90c360ec41d48e968c3740bc1e18e94887f17ec21f45eba682063a092c307024916e62dc800311e617269f4803d121916e6404803d0e7629122c8c537019e09a439e86ad0892386c4a845558a7a198c9ba821f0726327a2a1c2cd001913ae18086b488bb092422e8cd71c9911760ec8c692535089e113845c89571ff40b990c2891319ac9e9445d82ee4f4222dc8ed08b3211445942d385a6199c16e43b987723a62219c1bb039e3ada20dced5211e06f4876431593660c0449942f98362271a15fc03d057e2c5a178c13b026e02ec8c242e18c7609ea16dcadb14de2cc2144c17d19950a168a2839284df191c20d426d82fa09240ec8e2123421f043e592770e5e0c54171417189b60bea090c8e903b224ca084c59f0a6a15f2082c42507f6201a06fd20123be125c2198e9125bd031e4c6869b1311003600182db0212198c00686830c6e0c4403288231f8a087c2c9400d80060b6c08480df001a14f40b8845b0511003600182db021200340638171020a18f4331850b0c964bb49a08b5e801b037c084827b1e5e005409080030212037c006806b04f60a44137828504da0ab645487bf1dca0ed47704285822a0782137c211042a3c62136ca2f16450486001810901be003413d82910006003417c827b00d622ec090821103c3078483390d9037e3ba20f0c2851d96071c82941219e32085474940c780060b6c06f8109018e05c429e8fe3024105c613686630c9616e439c91648243031c136800305b60424331864b1c3e031c136800305b60424331864b0e72042400182db0cc60784063826d024205c4a08859127ea4ca20b8c171095504868b28121282217cc2c841218c9614843218173000605c409084ff20be508c2c5811c82e3204c00184588243130449b869d18a2317461f848914fe3122063c0c700060b6c06f8fe2818f01ac00182db0212037c0f0845b04de3cbc17880df04de0784084800305b6116c33180c7020b000c4a340c7801a09543208f2f1046)) (q (ReplayFast.packedGroup 6 0xcd46e9850b0716472a005c09100fa3d8c0148fc32132103c848846d006e425c1d983f90016403c0588031207a029457486e30ee242742a78354814b00a47e18129203d00c6048807d1ec600c4208878e806300a47e1807d1ec602442079091212e3e941fc800b201e02c40528031010902960148fc3213211b401b83b30072010c75a903d000e1aec3b586dd06aa035404fc17d141d02460148fc326f24244005900f00fa3d8c84c8091003a00e41f78eb509ca0eec654901e81234de4848807d1ec6021c018c127203e00a47e190990016403c058813d0db6425a005c00b213600c409392e30042349a018d097213201f47b1800b213613dc931909100523f0c236803700623fb48d9901e8063002c84d84f7018247ac0808257061e0ac2005d09700fa3d8c84c8031203e02440059091081e0fc2005c0a90286054c38086df0dfa00a47e18ae90012002c07a403180fa3d8c84b80310072426421480291f86049c69783f9081e424401b846d0766027c21e8793248e48a43b687ad1b7a124c1a88355099a424c7f6832b023e34ac25c84af24a9027e84b80a9203d00c675a80a5006102460148fc306560cd419d9091212611b41d08491012101f60148fc300f7004c80f403f80523f0c009c12f002500c675a9099212e0f040148fc30056017436187970852110c84e4013813e00a47e18031015e3fb4009803f013e01ec75a403f873a415c07980148063004c84b80291f8600c401f909900fa0cd405e809f1d6a26f46fe87f907f21aec36e80d308ce035c068804b07b20de206bc0291f8600c484b8013007e426403e80bd013e3ad4a3189bc81a301dc073820f03d1027e009942100fa004c19a809f07f20fc204fd0972126109c009803f213201f405e809f00523f0c0188936817b0e9c05e909280fb00fc84c8013212e00a47e18031212a0ff40688eb500fa0e74036407d80523f0c0189097212a0ff404f807d0d9e1e5ca3540d1878226f201fd09700523f0c018803f1d6a034484a83fd0fd226f2068c03f1d6a004c06b80f120ae01ee80f909700f6004a01fd0270027425c0148fc30062424442388531d6a1b2492386df00260e7c1d99093213200fc08280d308ce00d2009d0972122214c36486df248e211c75a80291f8600c407e90990026119c235810501a203dc849803f006903de42986c90eda491c362840100de015407b832d1c5e068c1a986a50cba05d42cc824b1bc104160148fc3015e02c47f6900f105e461c42290928027214c36486df013e00c4441801301a503f642986c90dbe027c2368ae90026220a07bc42701ed00fe04f80291f8600c41e784a5095a426c7f680ef015e1b9c36386dd10a601f4069909107f2119c01f8b7481ef10041cf86ea81e30f2c41140ef80523f0c24784ad27323fb2073ceb5207a421c43287d481af035c1ce83d11d6a039c84b40d7891e00a47e180d7017a4bdc256909b1fda053461c918b0d7e37f48138eb481af425c09580d701cf407c0148fc3025e01ea06bd093074e21d482b40bd873a035c05e812a81af426c937839d1046123c1fc840f1ec6035c7f6806d01e5035e0148fc3029a30e437386c71066407a05ec39d25ee202c84c40a7814e1aa204ac48f092e461c7f64035806a508401a8333012a0e4a04cc3f907fa0de40228f62812b425c75a80a500523f0c015839d0796017484e917b0d861e5c221842b1502427c2f98a4d042a42748438b330c0e2a7a01ac0352122425c0148fc3203e02a404a8eb5000e011c35f90950e06208c8b684e1213a02640838fed0fc604bc0948f63201e08e4426852c8133067452689a0812b00a41e78823012a3fb4417895a812b424484b909507f6109403a80a900523f0c028813f10f23d8c36881271051011e00392f3020900d60148fc32122425c84c80351fda02bc80f813f0db604bc0948f63201e2134298403585da407c848909900523f0c23680291f86461c44f8129201d00a601a8029013242440238fed0172425c4dc8e7516963ad404a8a5f1ec5011e84b922d1d6a011c05d900f017a424c04c90911ba2374c07e800708561ae484f92010b0a123c0884047813242440149099008e0e741dd92351d69011e023900f1352407c04c9091005200d401786bf0e062ef47b1804123ba17c407480e703fa429c2b84047808e00a42974047813200a401a8d2501e2376c07580e9008e2092017c02f28d102f684b80992122109c07e89a8813300a407b80bd2126035c04c9095081614ba06bc0bd212600a484c83a7212d02f607b850909061a340248035066602f41bf928f01ae2dc204cc9a9085a00d407b84151ec637f436187970132425a06bd17101dd026605280d7137610f204ac02921320f046fe86c30f2e1afc3818099006a10f42148425213642549718095201d03de0148530817b0ccc01a80ad017202ec7f6900f028a02f47b185f1212e01841f480f70dde1e5c06b812b80da3ad206bc035212e17c40149099014a0f0436540619ba60e741e68eb5213a0294365879324f601840a48afe817b02e47f680bb201e0ccc05e83cd1d6a427484b812b01ad02f605c8fed0176403c0a280ad07d203dc9148701012900a601a8dd11ba61c6c403802903ce4244024848106664e444f18cfd017a14242e98d3b276614f463141e7a12e00a438d922d1d6a) (q (ReplayFast.packedGroup 6 0x17d40054011800e0854108851e8017002c0088f11037e41f2008c1cd03823aba005d0e71da6071c82d400785ea001c8ff8677001648b45a0400ba3fe15ac34693e50ef649cc8d28677011a4e3c2b3853f0c7a001c0058063245a006425882d902763a9c008820f24860fc408e8b990e09004619282190612186c08e85f5164a3e844e74007a3fe19dc00382f50ace18fc13a8b690589001e00591ff011a19dc0088013271e49cc10f8211043a0c840034013802247fc1b683d1287615949548f3b0a8206a2008d1f923fe1dec04686770002018c17a856b24e61a349f2803b096234dc75380051f6a0be47e8400ba3fe4e2c1b680628013000480d9454800f2c9411690d68003407c0038143212e00fc0548f630022424400983f91a96049c0a987010016425c01f8f630022424400983f91a9601140448009000242546e9833301323e7c1bd4013807e3d8c0048013009e00d2009c007212e02a40009095085e050c03a80f508821bf4141400b801200fc7b19093001647cc82b400b80024254198927b248e425c05480291f860e1c0058bab1d690046004803f1ec6425c0009095008e00d2004c007212e02a40009095085e00a47e1839d0026424c0049091006e0cbc1fd8047087a3ad43c983cf0eda3cdc84c40098026424c1ce803f1ec6001c84b814300523f0c1e68eb5001201840084013873a00fc7b18007212e02a40a18001212a0cc40189091005e426424883870ef2491c38180128063000484a8331000e425c054842f07f6011c21e8eb50f26002c9238386805f0e7401f8f63000e425c054814307a206b438080138f2600e40a94011824e352a005c0070052124404a8497014a4262004c02b28d24a144334007800242540038425212d001e00390990012202c75a803f00263d8a004c00b211e0504000909500ea00a47e1807b006200440039099000242540148fc300a2002402a8fed2126425c01f8f63005e424423683fb00b90046008909f0016423c0a08001212a01d43c186fd042a1d948434011802200fc7b14011800e4264008880b00263ad2008c00b211e0504000909500ea00a47e1801100f73ad4027802b01424794a34401180224244005908f005e424c02a90970282000484a807501523ea441487970073049c3658d4a805f0f348f940118016423c0a080072132000484a807500523f0c236802f1d6a004402880091fda00e47b1801300ba0fec84b405d8002425419780291f8600dc1a887690ede1d9c2f483e501a6139409381292042403a01cc3ff177d0046000909500ea001c84c800b211e05040178eb500523f0c00880131ec6026c1ff936f2555004600390990016423c00880318152425a008c001212a01d40a0802f1d6a0cbc0148fc308da00dc92592ab1aae1b7c3b692590dfa0d441fc83ff1ec600e469791a5024e078c0538ae9210e00440fd81dd20fd00be02783bb01424794017400b800e4264000909500523f0c84b803f01523d8c110909f00163ad40158047078251a481d90910d721b0c30180450d561e5c84386cb011207ec55c81e320fe40f40af81dc8017001c84c9097007e3d8c110909f002602a4005909300024254198909d0bf637ec92387931c95002e110909f000242540058219042641fc8438bd90c061e5438a87bd212217bc19983cd17b9004e1ce91f280170004110821923dd001e005909b000e424c009807b2121004e84d800b000e424c8138c751d69002e0148fc3213601f475a802b0142017435c8001212a001c849842d00aa01d40058fed027e1e0a005d09b006200fc7b180450016004c4a880072126000484a842d066200a47e1807d1d6a00ac050805d0d72477c1c4865d00aa130403a8dd11ba6024409e80c30282403c84780c11bee0884153909f13c215d4012815b0d4a02cc05a87a908a102460009095085a015403a878280fb00c4005806c806b47cc75a4031a122002c0009095000e424c21680291f86425c05483fb008e10f475a87910d8e20cc8f98f628027001c8498001212a00a47e1848f09523eb403e8fec801700a47e1800b212200dc1ce8001212a001c8498331085a138484b80a907f610f43c992470eda42740d183530ada15242ec8d0d0b35002e1ce8001212a001c8498331085a01540148fc307a2425c75a909d015200ac02e81ad0d72477c1c4856f0442423c0a094311011001e00090951086424484b8007079e011c75a4007805212944218393067a513401a400180523f0c80f800100263d8a000c001082610446e88dd30d1d000684b901f0062424400580291f860004003848f094a12a48498fed084e0e7c65c807da31a1fc2003c001212e407c00580291f8602440039093233a208c39184e5079e403c6548eb4800f00040058029000e3ad46978527026a13dc1f94007a12e109c02a8001203e00a47e180070472403a003c071027a04a427d4001a03e425c05480312122426c0a1800702a6055c0938d2f1d6a0edc00087fe800f00c4848800b0e021bf493d807d000e3ad40579093079e208a057c6fd00fa024401890910e0249ec0038eb5248e426c80f800b005238bc04a80df014b256c7f64091806242441ce839f1046424a03ec48f0062424400591df240238bc84984a501de426a03dc3a3213900c60148fc3006201ec7b1403180160114207808714c6) (ReplayFast.packedGroup 6 0xb3423441578586089a0a9c33708f105261b48182828f15148fa414583860ca20a1c29306b504fe0258eb8827b0b3460681399c360032097c555054647542ea8caf005d04b620d84331dd206e4851412b9716255208ec453228e133c6d58ad9233212ea088c5b7275904162cf8e391bca4caa080c4530c9d02760be85370492076494a8e7723421d0c39e80370daa1f7493b860103de171c2e58bb9013a04b41ff8431028e494a07ec24902fa4a543a1873d0fba49dc7cb869318a903de7ef83b71fb103d68828009264503ce2eb8f9b14be0832078c95502f2235a077c66709bd039e22a850109fa10344e840df9b96137469a40d585ba4842069d2cf08e503461358269007a030e123891e808b4dec48380c317ae241402288ed251a2b12061c0d511ee241c47a8c0b171623f406988ff01a223e406180df11e6138428e82ed116600a40c888d112f2224c2cf892e81bf316c8128e8881ab037c47a8cd901a9037e5eb890501af13745d840d591e6241c1fc8b8b0a0e23f40698bd711fe241432b85351d12167440187c111f2030c3e68385151215f4476819b1165034e5eb8905106a034c26e88f681a723f45eb8905106a198c26b932511f223cc45985b70985034647e8bd7120a19dc4798e890f821f342ce84d711661a7447891c511da4cac48040c3958a241a060c509196102f636686f7070a4ce205ac95312b20f7c4a640b392761a744c040b1919e22f44618a25119102be5d9898a814f299c4d540a580062b3204dc09b078a0ebc888409b875a3ba204cc96f244e22b204ad0e1215a3fdc818911125a63bf2048c64714f9022e5528a1f141205f4519407d9e4a2a3c5788177169100a6515802880f71a3c31682ee80c31a744cf405d85ba0aaa023c6590892465201fc0030a0e136c8e78e40800b00f415a8a31000a247c70d867f22f627c48df86631242244c48684c1122218c43268919070a112401f90ab234e1a6c28d879f0f3224743c087d10f4a12745c589170b3a14d41e383c90bda15f201fc347069a0d2448b93a3121d00160238005007e22bc34d942d115500fe0238005056a28c4456867f113646fc33188a71c3622841c2864d0c6218cc4f8889f22f61304457889d27260d243cf869b21561f1c45585130a2e3a24451805d1149001615a800500c2386c33f917b13e246fc33184c10c6618c4326803f129a25a44b8896312c201ec03e8347254a129a03ec94d070a258434d90ab12da144c28b85cd12ca36d40b2407b92ce16745ed403f80c20ad48df862f0a12413403082b5237e18c48bd84c113e2386c03d803f048e01f4a1688e712fa262472b817302fa506c4cd407d80c201ec023803f056a27c407591bf22f61304331867f1c36460403e869b134d01f688185f70b720e142d18247019e16bc72b8fdb02e6057434d9009133d00fe483803f0d2101ee03082b50cfe000ca16894680c300145188047056a0afc4b7850900a2000c4cc807b00c216d45d3863b0d363fbc4d74061a53e50ca002c00500c228c415a82bf253e26bc34d807a80c300141fc82b50cfe27c4030837700fa4a7c9f78e1b056a46fc331867f073201ac279407d800a018415a91bf0cc627c433f8e1b07f216e4063837700fa268c4cd817f070a1c9c1cc912080fb0fe421d91b7281a1c9c8934061856a46fc318862f0cc645ec33f8e1b207249742ea803500f6204c35e8b5904064a7c27f85270b720d7c28b88fb0572230a002c3f914620ad400288e91c3619fc8bd89f1237e198c47588dd11ae130446d86330c6219344719393070a0d243cf90ab0d361f1c289851711ce3a2446f88e100bb13fc2e68db509f1001603c83f914620ad403d869b0d3a001402e88cd1172386c33f917b13e2230400184c1117e4dc4459405d80f61a7434d83f91462011c15c807d057e24144d7800300c2190412987bb00ba4f3c4ce897f069e022c0488f7f04e23d7a048c1bb039e3d548ff8e6880c3011c15a827504ee44c48ff90b100c2398c1408fe880fb0fe4023803d056a386c33f89f1237e198c37880910006250c39d807d127502461fc88ff11ee23cc03ec385069216ac0458f8302ba3dfa002ca31008e0ad40b98005057205e403e91bf0c624ee447e8c47120500160b988cd119622e44f891bf011628e431888b301d628ac6238fb9000901f651882b5057e24140018275133a18fc129825524f901ee51888cf057a0ae44d982b50cfe241c001894a80c300f4357405d856a42c202ac3b51d01011e7588047057d00d601e803480a300f42628ae31209013e8f982f0808f0ad401e804723e20ad48df86351c36142ca019436808f142c15a91bf0c6a386c0239409286d011e15a8323008e46fc8bd867f13e2107470d8399007a0454027873b1175013e36c8597221a0ec47724047856a19fc91a82b50cfe44ea022c90704fe212c02286830c5e23bc99291bf060201ac3a886e4808b1914290403f807a23b430884588077093c13d40398a22020c09c8a5a806b0adc22d4031984a4d22017d21f255233d40258b748027487c1e58cf4801714ec2f3800a8023004434f80128053238447e81771189004e0088c1705ba0b1400987ef03224182009c60b0023090c116819103160b14633400b83b209342754007971619dc04688370016001c966400b811a19dc59280070022))))) (q (q (q (ReplayFast.packedGroup 6 0x1d143e38728801f066c123865f0a6a05ec42787c10f961d243e6871905160a3c2bd810903a2052c2f28233001d063681b8b3e83071a6426393fe82eb09944804139859a4c9409c41659d2601e2095c04b16bd04164808a4d1fe103f60ed86b281e3420403c40df81e2037c491869d1269037e03c80fd125624d434d8931020a24b406f84e1148e19dc28e8cf31212001446980572779037e07e892b020a24b42cf80b50006011406f817b124e379c9d687cb12521d1c8ed89cb059e2422082c0fd12564a4c606804501be02d470d817b124e16dc9d6892881bf037c49580fd971624c434d893481bf037c078c9330d3224d206fc045126a1a7449184dd151220d4484892d00f214d44e5817b0b3e462206bca83000100d601a80df11ca14dc05a85cf11b20d2c06b854904c201e40c88a2b0b6e154c3e487a101e249bc07e88dd1006347c1bb85b320d903f646c80b5091e4e4c46d84dd13ca20d419e839681e300d406f88e50a6e02d403c85b704c228ac2a987c90f4215240c885cf11b2386c46e939311b6137441a89db11c5037e05a80351c36237406f88e3073216741c280790a9209840bd819120ed037e01a80050c8a098405a8663106a3e6426088db069a01e451585b724661eac9228bc111a5035e13085090a16141c27f940d11b2224492288db11be32843cf87c71d12238c41a8e1b098223ac2d988dd0a2e0e3201ac26101ae0ad494f803481af19142a4826101e2141c26e80d701be4bb42468639090a4d9403680790a3205ec38840df8a0e152406b84dd04c2037a078c6450a92098407892ed0a1603f404188310ebe04ea07ec549016a50341bb942f0ec503c603c8549016a03c41bb940d04c205ec2db806b1c3641cc28c912881e301e42db86450a1232c40bd80f1049247b44bd817b069a1eaa078c927112e0d34077c0cf01cf05ec13583eb0c3a1d1205ac95904ba02d42ed80e70ba21832073c12b11ae02d403c937f0a9205e44af85e712ae198c8f182b527de000c9468045121a091c8d093210eaa08dc492868301cd02d64af93eb01de17445c5895f12aa01e49bf8645000601140bd80b5124a1a0c9468bc117de243444d894f048e196c2c840b5a6fe191407785d10aee2e2c4aa8079000601140bd85c9049236848d083dd016a0d1c68640ef9716255429b895f00f24dfc46b80f127de000c02285c918d62494341928d121a091c08291a112ae198c073c6450a423e643e740e19f7a0e743e740df831a121a03cd0f301be22fc03c84c1033a22f4005804502ea23148da864d0cc6199433388c7118222d429a82471e2e0bb444740dfa5fa43cc03c84c1033a22f4005804502ea231441a88c701c219dc26f80ef118245ec319862f116a037c15a9413152e091c67f80db24ce00a41a391a1119103860ba88c500f2130441a88c7033a22f445d859d1d121f043e680e11182232466488ce81c305d403c84c1033a199471d8507052901e6879816501c205d4462819d117a01e445f84492756232203cd0f300f203347f140df801605d446280e701bd038646790f300f2033400580e11fc64112070c0e11182196497e90f30c8a01e4066819d117a002c0228175118a00147f1911f117e22dc94b844904921e643d186ad0e8e153494a40e19c3643ca03cd0f3000a06740ba88c500f22ab445f84770f461d1c005804522ce22d4946913880f301e47f190f280f3002c03c82b500a203840c18175118a002c03c8051056a03848f188c70a6a13644608045007a22d4123819d117e2ab402388ce81c3002c03c8051056a06748f188bb0016011401e88b5048e014445e8175118a231c29a8e890b3a126c3e588bf0e8e318426e8269119600a417680e680f34bc4466819d117a002c07080eb00f2137497e800b02ea23140738835118d01e600580eb02ea1fdc44788bd008a23144588029259601e47ae84db090222ec1a58a1281c34bc44668645001601140ba88c501c222c4467869b1196447c07e88b681c344e497888cd033a002c0228175118a038445f8aad1cb2091c0dd40e18a1e03840d692d725f906b603184dd0ef9067689c88cf25e223340ce869b119606e40d688b083774a3445a41b98c8a173c284923d116e223c37685c12582230c992920f021a01ac37441ada5e22334322869b1196173c284923d116e002c0228175118a001407ec0fd119106760ba88c5033a044c45b800b1162232429b8511008a16fc002845d0bb617e490a88ca833b05d400580830e3e4bf2005c00b25f902c601e886b059610e4334400ba1e606740ba88c50a16232429b81ad0c5e18d433186650caa4f6c46388c1119e002c2f388b7280602c20d6d325237e068e70d8542827b04f48f1419da1e64bf40ce817522720b448df929f1c6506760ce8003227106760ce92f1119a0b4489c419da1e6060e26d917a82ff142c1c54175919e2e2c97d41659c362302073c0e71ea62302073c5d102ca233a06fc0df119e039c0b2c3f90cba01142a486450d3a22e426e85071512336491e85bb1176121c2238f1481cf152401488b107f2011445f8aad208a4c1c14440df87f2233c022888f0cba14d42a485d1119222c401485e7267a15e405888bf1176037c27080e71b9d002e46485d11162002c02288cf02bf001407e400b8ba222c4464848f02be22d400588ce82bf) (ReplayFast.packedGroup 6 0x188412287af281221dc50884f081bb0c94112806f00e610143ab86d501ba07cc42440dd880a1d5c3ee8073111a01d46b688891b0e221206cc0210ae2162a06aca4d007a19cca2086172311010685a90a5077a3aea004c4530cda041c0d980090082331c2688bc506b2035431b868124be0fd4032866d043a036415782ed0dfd0366025803d01fe018c0e140d58012192408381b300822f14336845302ce1344596822301fe3812020c64908a619b408381b3001201040a580c5165a2f12062c5a913210106283810700821924336800908a6059c0d9935f032a031451a848a818b0104324866d0012114c0b381b326be06540838e01216e0dea020c03d0012010408381b3018a204c3b080231a8a451a062c4530d0e4d7c31b803d0c924cc426783ed035901061c88bc508a60024343935f03660dec2678bb08013002406a883f06b2114c54b80d901b63fac07a814b0cda00f432480250082085c0b682dd0d0a49243b0404188a6002406a8a97107e0d6406c80db004a3fac07a814b020e19b401e8649008212fc06e816f00ba084c18e82068083002406a8feb01ea052c083866d2562002406a883f08a62a5c1ac80d901b600940208feb01ea06cc0a581070cda00f432484b701ba05bc336803d05ba017410982f521ca21942d080c481bb48b40e140d58012036407a84d1198e041c2298507090a42cc1ac80f901aa037207cc685145903760a58cc70366041c33684530c92218406e818681b3134466381b3020e19b4229864927fa03646cb92b928261a34343836b000e3bb40c340f58012134466381b3020e19b42298649008203d443080f927fa0364a09868d030d03e607a80410366041c4308009206e1ec426882ec81eb00242688cc708a61a04343848524c20c3403240418012134466381070cda00f4229822301fe010431b868124be0fcc91681ba808300242688453044603fc66381070c9238046bb804102022d14859868d145901066cb836b004900268a381b3020e19b4229864900821a14430800902da03d42a389e11789002600480f58082175c0d98453020e1a143248e01242503162fa80f4801306cc08380410d0a19b40a585d70ba20724062803d276219241a0923500120c1c16e89fd01f100262fa89a5164a00247ca851f024a0b72062c0c501c6000c91a85f500b62c940ef8aa6839306cc02085d7045101060e480410415073e8959153076e3c3a0e4c1c9178a06cc3368453090212f41998bb106f50356229864910c22d1468480d48393041c336803d08a6192407f8bc50902012403381c313c22d141ca87e50169070e34083e103771d848fb806480b329a475283b700b106e628694188367141c1c584cf22e906b60338760830f151c564801b14b1052e269866d2369041e5e28dab04b2096c012835906ba18ec1ba824f08a6133c28382ed090d03e606285f5039103762e88e2281b30d646cb400789aa4d1407f845f04460354265920f2356001c06a80210032007c323855f0bfd035607f825b0cda03540a58107206d035606e80ff0cda03e48288e1b08be0f3400f822304b6008406a864b2406041c0038a91030e088490a80d90365061e70d80d50c9600845fe85c281ab03fc12d866d01aa3d82083c273147503e626a80dd8032007c01e80dd020e207424085e101f203ac1399162820f0374396866d003203fc8289355020e052e0fb80ea820f09cc409814a81bb03fc0108019003e19b408390d51f3a2a1482886c1269a037407f866d04b61924828845f0a1a18642c382b3003201a40a58165063e4cfc16e414b88be096c01e86d70ec2161a083c01901fe00847778647003203fc12d8021003e19b408380eb1e5a0dbc82886c116ba4d34a054107859a2e2c1e940f98c8e061c2af8b7680af3494337400f906a015c007848f0732015c007848f01f201b42c680b481f3015c05a806b064d015e298868d037636c48e2800f091e45ec0dc810723f2015c16885070a1603ac27f8c0d176201e415a82f500c600741cd83ef035a03ac022814b02f63ef407c41bba3fe06e6007848f181a33ca0d8c1b1228106b67c6939f0dee3ef40cd81ba83531eac06f40c781d6021e8fc82f0801f003c03c40858fd64ed2007c83522f60b4402281b922f6031c16881a903220bb43fb8085035a021c1ce82b5238a228400780cf10ba25cc1b5838e837306e48e2917b056a0b440d680c7035205cc4898087073a064480087430fa2260c0078a2113bd06e60d689848353031c0d48085035a021c176917b05a20ad48e281b88377167c0e941b9873a0114450898512c6260c007859f186e27cc46e40c7971606b406341a99386021a042c08705da47140dd81b9042e06a49828211003602120ddd1b50c623dc44bc931524b906e617681b9182a4c548bd81ad238a021c1ce82d1056a212c007c9851306167c00741b9a2f6021c17682d1037206ec17d80410a9506ee0d682ed22f60b448e280eb008a244c4508985130625cc0cd817b019e3eba0dcc2ed1a9647e41ed8086801f011448989851306003c4c441ad8cee021a0cec17b02ee2b3a0a5c04502f6259a043cf4f0295021604286d3010d052e8bd82b505a201148e289130296459c3a187d1130a25442d5898d2656261a0a5d17b05da228406682d1008a033c7f18972821305ec1a782670e86)) (q (ReplayFast.packedGroup 6 0x16604e89b3008e115428580670176002c09b82d713a24f1c19d8841016a47cc02c869b03161a5c4d7409d808e142c033896f132a029c04e813700ee101c3c389ff0f5e262c87a915e813b019c0538995008e026c4ce8b35129225bc05d89ab0016042c099809d0f661ed43e287890fba388472d84030b8a062c2fd8c37135d027603380a7132a25bc4d5916909da113c28980ae808f026c066899d0a16019c4b789ab12fe0d3c04e8077026e042c0238995194246ec85f40478a16027403b8137133a019c4b7897f069e002c04d80cd135614dc022811b1366037c124804701fe262a04ec09b00ce002c850940f133a25bc4bf834f019a2cd409380bb008a02745f493a5230a03b47a88e6d1eb2009c0bd8158813b25bc4ca80a721a6328204dc9ab133a14dc285806712de34dc09a80770216026c06880dd12fe0d3c0788995014e0272078c0df136603c407fc523245503c64bf800b008a0924285898b0892196482591a881bb142c09a810b1a6e01dc033896f13fe02c44c580dd0d2e50d206ec9ab12de2654053844f080e35ac8b440d18a1604d40858d3700ee019c4b789ab0d0640a44ca80a7013a25fc67f9434813b0d3c6d290be8137142c09a810b13562674033896f0016011447486610226037a033c03f01762cd44a489ab0016011440f8067013623a407a899d01a2044c04e40d18016011459a89490176019c04d88e9135626740c5811301a2037c09087430e7a092436a927703de44bc171409b8a123e6c2eb87a701061fb46f5824100d64d5c0518cdf0845019e28480bb0016011404d806701be1a0c137899d01ba32c451e80eb01fd03764d5806701be1a0c137899d0a6e026c0058045017623a40c580d10e861f1c3ee80f1083e26bc29485b501d618147dd406780ce23a44d980dd133a2e2ca1940dd9356002c0af804480cf026c28480bb001601142eb806701d6037434085770716041a06ec8ad0176002c0228995021a03741c5868f020f267407fc0951a9903769078d4880cf175c04d88ad06c628f48e4920f132a04346a486e90372019a04dc8ad1356002c022881f019a3a9c6418171133a037406f809b11d2175c3158a3d23920dc44ca8067058d03760058ea726d250d205dc0f901ea002c0c840b1868e0d2c799895c813700fc04d409d81be026e002809c812b05ec46640938b3e4a7201cc0cd0071002e4d9937d0136002c049896f01ea267457088e9012a02ec0bc897f013226ac47481212796402a049c9b32866000c04d80df13662dfc4ca8373133a03fc04980dd12fe112c4d580b10a6e048448f865b1bf2403207fc00306e62dfc4ca88ad01fe331c083891f020240da083ccc712fe112c04d80df021a0c54172851309aa4d1a080c24f059619b44288c9281ff2dfc4ca809b01be22b408689b30c96262c87a91ad0f721d6c8b9891f206e47fc9268520813750d489180f5133a002c07c88e902f202544bf896f069e26cc34e8949017602644d585372016486c3e483dd014e1e8468f84ff013503e6a1a89b30d3a14744a440f5971650d206ec0830c96310c29040bb8006002c474896f02f226ac04a850b12fe402c3e487a114ee026e4c5904b252d02564d9869d14f22522049c9b3156a4df203ac287012a02d404d83af062e3612039c62f0c6e1b845aa8a4d0b1e2c94407406f882e394c09d80bb0d6900fe01f86a1007e03d403a803f149a01bc0398699110d01be07a803f00de024c0b9806f007e1a6481b80dd10ae05ec01f8699107903d65c580f481bb03d45c580dc81eb00fc34c869f1115037603a803e8127076c03ac69910fd01ce7f88dc11ac901be01f869910bd00fe037803f102901c65c5894680df1a74410403f807e003c27084dd000601c4285804f00ea01bc340878d0eea0c648e64071807e003c270800300e2011400784e10006130432280930aee20446bc881880e300fc00784dd102d01be0498b0c807f037443e864700de01c403a857710ee01cc3db80f509de13b4437844f0a26141c01f88730caa0472039c0dd10fa2e2c444888500ea01cc3ef80fe81bb01bc4428d650fc21f7c3ad80f91092037407a885b25aa21ba07ccd650fc21cbc080883a80df1a34342888500ea01bc039883b111a03e443e838b171621244448d8704564c3207cc88d107622146b287e10e5e040442485d101f1040603780730581037606e807100de01cc16f840505ce0ba442a82f7049a192c42c8577059633ec8249205064230540fc8f3e81eb0374413807100ea01bc37d87b70262356c42a82f310ed037607a80dd111a1a6c44485d104823e1a07ac88d01f22214424883b01ea2154325888d156a21bc08087c1024e2e2c43e817920160554434410180e201d403987af0fae356c6c38d6510ee222443e85cd0aed03d6037807302ee03d439281f481eb03d443e8b8b111201d403987d701ff361c44640f580de01cc6b740dd864a089406e8849110a223441d80f510fa2e2c07cc69b111103d6037807302f235946c981f081bb0c8c06e88550596216455a886f111a20ec03a806f00e635b43f9888910d222146c385a50fbe206c3c59281080e0d3c43e40dd8a1601cc44680dd10b61a0c07a8d6d0716222441d887d0b6205ec50c888481eb037442d8323056a0c94112807100ea01bc0398849107605dc0f683030e4a) (q (ReplayFast.packedGroup 6 0x2e2c00b803d003e135400a86110929007e01e801700622e2c336803705da384c5d8805b003e10e40808453151500de5c5803d05962ec424a4031898208fca1e401f807a125200bc183003e00f452680170d3219cc3298721167e03540bd8a7a803f00f4526801717161a640c186730c9a194c573801f031a2cfc12782cb22ae162c5fd401f82fa035200bcb8b0d65005600a800327aa46ba00ac01f002e0054279401f803e0b3400180f4803f005c01e8015283a204c67d4017802e005403680370cd6007c018829d24e100c629e866b049e00f43b08dff238e093c32589e108fa282c583401f806e19ac0368015049e192c01e814700621d8413a801f04f2036470f4031807e00dc2448015028e19ac00b824f053a324431b8339007600c4020403b806e005400b829d19220ce401d8a850c6e18f4335824f0c9604ac13d403f806e12241e94037806e4f541e94037806e01b432593d5171616a4370803f01c6178a01fc06d002a2e2c0f2403797164f540368017049e192c2d486e1238e0a844f08037269209ea01bc017228e50b47ce81028063012c018401f8c96278401b4017803e01b400a824f0c9600fc3358147002e1b844f0827b0092480c5b740418c9627840019281168200de901870e802f005401f801f002e0b340368003006e4a045a081e5059a000c5a080492502051c335824f0c9635c4274871317a60ddc6208c9100ca38640794037807e19ac00f8017059a01b400a824f0006192c01b8d71086e2d045b78713066a278464880651c32071201bca4d007e19ac00f8017059a01b40018037008214a4121822d255214f43a685d308c9010600a803f003e01b49c681e4807f007c127803b007e120413d403f8076007c00b82cd00da093c09186e104f60b34271866d049e192c387826f163d00ee03680150fc900de01d801f802e0b3400a8003003e18bc336866b006e388c2d4864b007e138c4eb8c4b280900fe03687e4806f06242b08017059a007c335829f053619b403680031716090c01b8017059a007c33684e308fe195201bc0150006034403a401f802e0b34036824f0c96007c2af8561007e0a5c01b8643044201cc109860e806f007c0368017059a00dc00a8bf926c100fe0368017059a007c01b8561030a157c025824f0c960acc0a18217043e11848a783430c860aa448d80c909c6045c29280d1009900de0c2855f00960d8401b91610b4d00de0c282cd049e192c14b91610c862e2c039401f8c96007c00b82cd018a012c0368015006e2d7c0a987e4806f192c12780c51c3e012c4f08036803f012c00b82cd00da093c325801f007e15cc1bb834517a604fc2eb806524b6028c0ff8f86807f00fc00f801704e60b3400a806d049e192c13f846700a6078c0c0805900821d646948335015a3e7406583f91a4e01a45fe85210a523db41dc844d13de3c9c5df8429015234e479c40698bae0864109820880a7012c0a381928083005c00f827300da093c325818100823e74702868724b6473409a9314808300540208297147a18dc18d404180ca28f200fc55f002a069c648401780da005401e89fc802b007c00b806d06664bfc127864b008200547028025009209ea00ac015066601b4020864b165e093c1ca853d27f615ca020c03d01861d8200fc0170666007c2a28394803f007c036833325fe093c325803d0082005425981c30c85010619992ff049e0e540d282af0186007c00d833325fe093c1ca8393034a3bb4157837d059a02340054037947a0dea00bc04100460084127833d003a192c19d801700ca2d1419f8b770731005e020801d007a01a46f8803f06760cac010824f0c960a6c14b82991a1e043c3b187090e56473478082190dd21d3439b8707016e058413986f3006e1c34906801702524232020c06b01f202ec0788299052e0b34127864b04fe0e541c9856d091e12842528053018615fc0488041043202ac0838ffd077a3a2a083c109077a041c0a681ce82133c2429482130c25041e1de90cb25de4c0a055c0d1224d014e07c80f10726129425083950ada02ec14c8297059a093c325827f01fe32142bf821900a6084c01f86130a520c2c0e790c721be3bd4854814d08520584055938480a70edc1da830b1d7e3c3c029814d08523b14981928b286202ac1098ed081ff1d8c1da86e081e30e4c07c839517fa03c207cc0bb059a000c13e80f5902648d45a040f1849e192c25684b50b064cda06ec4b7095a14aa026c04d16d62d445ef40d1949a002a061c38310e22ff4440874d04421efc35340bb80d600f46f840b1869e05ec00281090c3e18842ab902508e902be98292da814f17541b28650813b076c8fd409b82f6044204cc247261d0256270800e80cf137400740598342458202bca051402177c503400b8016019c02380f9086a03d40058067008e015c283805901f20264053896f017626ac4ce818b0a6e486c7ad92cb016101661fa80230042007422b86b080af002c0228ad5135e2e2c4ce809515aa26bc5c5899d09fe002c0228047115a019c4b78b35129226ac99e897f08aa128c6b9877f278e08fc02b84db016a0ca4192834b056a0c2406191a0808f03d4033896f133a011c02c834b19b2257202cc09b019a267459a894900ce25bc4d5800b008a027402c810b0236037c33088e90476422c19282b51b15) (ReplayFast.packedGroup 6 0x384010402389e6135c1ce8392804303ac02a8fbd208a14645368044803b135c26e839d000a37c427985430cea37d497b8393067a4284011801d00aa01140108071013a02ec1ea8e7d273e01f415682ff1d9a0c9411d80c280fb0baca1f407181fe1dda010c39d09ae00146f8854309ba13cc1c98045003a008c19f833d25ee37d41c186750a261304946807d00f2037c01080a1055a01940388981018a14644cf817b0b6e0d3483940c599d205fc0c7407185fa24f449d8bcd069a01c44a040a1852202842924021873a13cc1c98021067a4dac29240c38186063c9c740c3832203ac02a8fbd208a00a42db90791d5a0edc839405581864f7402a8e84818703dc74340c189c202d400e912880734a5494d81730071004600881ca8177004414240b780220d02056c011235502ae00892dc8153004488f40a380224bb2050c01108c1027e0088cf8813b004439c409180221482043c0112005020e0088bc080ff00449b9407d802249fa03dc0110d1d01d6008864280e71a8c4d8406f802248f2034c24f059627d202fc09f05b50176338922d23fe0c1c5a040598a060062029ca650169014607e8acc809b004403792dc805b004428585d71bd6400c0418b57283249d40ca820a804f001487c81bd1db10066013802d0032003c26b8afa8097198c09e8a568093168c05a403f8022315a006c0150019006600c8026806f0d3405a4019803200b2015c011018100669468019001600ac02293e1001e135c26e8095016a130401b8b9313ee321c6568247000a2e2c9ca834d195500de9f0800f012a130401b88a3122a264c1238b8b1cae263c0be8034806f003c26e8974805700dc016802b0cee13846799291248100de0168c0d005500b600c800a8057000c013c037132d006634c8996802300448ff8019019a00ac32286490c963a9c00891f91a6d0066008868b0c92192c06386890032009c106802b0c8e1914325806880571924325802b0d3200b473e402b8d161a24016802b149a2012016c64900221a2c3258086804f47e4008c027002100ae324864b01d5009e00c8614802300fc00c86470c8a01242b6804b009a232c0088d0b1bd237349c49257243a1ae401392f51c11009e00c86470c92192c68d805f1b72009c015930b01da3552008c645009a232c02580490ada00fc00c86470d12192c00881912616078c8cf801b02b600b49c480531bba067c945921d0e6a1ae411a831300a24bd4728405380324e2432586890c8e06448cf801b03c64c2c465868b0c92181c565805306264af402f802b01da2012029cacb0c8a192c34480190c8e06448cf815b00364c2c2b682c500a21ae490e819f05ba0002028c6490c96017c01580ed1ab100b6026802d1195013601f805300a20132029c019007e373402c8e0880a307340da8de2809b341402c8d20802300fc02688cb002200b668c86071a41004601f804d119600446ee86071bc500460248645007e01344658051005a15b432392690e16487436386b928de0e7497a939b1ca200440b58e9f1c6101466e286071b8d013602680511a0206d46d94051837e06aa026c0191a1636e40d78dcc8097012401f86290c4a086c2c74049807e006432386450b4234847048e511bc606d430488ca807f006432386450d12192c01f85a1042e348470480491b8e081c0df88390315012600c86470d12192c0b1804c807f0144025803f0c8e192c0c880488097017402885891a42394472e8603119606fc0298dc6807f014469080511c7e0174028856d00321a24728939b016a0f5c025820d1b8e4884016803f1c921c7498f405d80a2006470440518032191c344864b00a201cc00c805d1a1636e40e388ca80e7006402e86051c0501762b6805d00e617f43038e550b1238dc1d880b507ae01d4025c04b280101d60e680192712191c32286890c9637140168d411c86488469f820d03d616b40c5407380ba0734465405d9a32181c00c86470d12192c46581c100a2340201fc1bf1e9100466e380191c12191c32286890c9608346a18011031600fc1fc807e80b300640de81b71a15014e00c86470d12192c028c163042e01368cf819080330134322864b00a200645268e1480330134322864b0c4a18b416e82d9063e29346d7801904220aca00cc6450c960b6413f80530c8e0a740818de300324c2c0318dc71a420284399405380ea01cc312805300b21a2c31480dd0b25014e039805300ba0164312862d055e0c7c99b407380a6066413f805d0626123c112864500e60c7c14e807b1c4a36bc6bd8141001601e407d801724522004380871710c6075203dc64501a101ce32280d11c29014e02e80530c8e027402640538c8a192c16c86470c9608f40c8864500a50176109805d00b2192c32282c505aa383c34586290c4e1a245668b0f00f6085c10d874080bb189431686450c96084c108805c80b3016432386450b4201cc02c86450bea2c9472e40758c8a192c028407380b229342fa8e5d19d6191c32580730bce17746708b530932005c3fe87c30126232a039c6451b2101a60c58d4c80b31914005823d0c96191c0c88a4d1b8e08f4323864b0061014e6dd803103150136322800a809300a46e34041877e3f2c0bf83251572029a01fcc21092900ee10a8b1a806f1a7449f40318d3201f200fc6991791005e5668a730a3a)))) (q (q (ReplayFast.packedGroup 6 0xe8c05a4051877a02d2027c3a1016901362de80b480331a0400c4047800a0f8a020c00519ed00f600286b6807315243e7403194922c4c6098bbb07c63072015ce79037a3eba012c1190031001e00380568017001c005401f836e43b200bc00501be4a540224007811a001c359400999ba2bc45ea8c1b02ae2d22003c007007a1262003c01f0932293400b87fd0f86001c004805b02e63fc4a21401f8932007c01584570c8200c401282cb0ae1009624c8a4d002e1ff43e180070012016c0b980248013126400b87fd0f862934004801f006200e42ac834706961cc405a81050b2a033479940398056190400f81731ae218e4319800708aa02dc5268019001219c401c804107be0b7487e4041806201042e88a22808300ac31c8d11003d00e6003830680571264015801f149a005c3fe87c3014a00e4003805b02e62a1c2ac40398a1e2b4c9b390628057005c3fe873f0f86293400f8007009a016c02880cd005649941a38e5b00721542015c04f008e00ac00f8007009a016c02880db0d6a005c3fe87c30012240455f804080a3011c00f8007009a016c02780170ffa1f0c5268fab068e396c480817b0d42292a026c0170ffa1f0c526804d0011011e0048a4d002e1ff43e18046809f002452680170ffa1f0c0038307009b05cc023c559068e007c1a58041908202d201cc61f02e9009639f804080131a7c00f803100121a0c0038025023e293402d8173002e1ff43e18ff1189631f2012c0310d42001c01240098d42001c0188009004b00449ef4009800e047c02d8a4d002e05cc3fe87c31fe231f408f8007003e00c435093df0d2e1c840048699178d002600c811f002e1ff4146801f00620024003802516562c9c50e89d2804b001c08f805b0956005a00fc499004a005c3fe87c3149a001c0188039003e1fd40b9801100b5007e00f800708c500e600f8c28804b4bac00fc01f0ce22ffc52680170ffa1f0c0128173003e1fd4350800727bd00960188007149a009467d805b0ba24d3c02e86e0804b00c4003805b003e19c405182dd0ec24ddc031401f800e0c1c00b87fd0f8629340b98ff1263205cc0038a4d002e1ff468b834f0f863fc44b5400780aa001c28180310bae1a0403d4007800e126400b87fd051a1d4c39f87fb04fe0fe40188019003e00e40128047089e14dc29c86990d42280c08691ad22f213bc28a814f060a0f9c964875c804b009434c8499006200244c640258932005c3fe873f000e007c94a817b0f36009405a801905764e1a00fc01f019a126400380170ffa16540bd86991485007e24c8a4d002e1ff400387c3009e05ec026801f25ce18ac018404f8932293400b87fd0f863fc434c8bde809b0d1c72d8a3e803f126400b87fd0f36009405a80190576007a015c17b247100960188025000e126400b87fd0ea61cfc01c86990d42027c0088bc2804b001c24c80170ffa1cfc0188025009a4a6c34f869900562f8a026c5b5004a001c13087da804b001c1308499002e200452680310ce20d9c01282dd00c61d84048402586ce16d40758023093e018c56040078932005c3fe87d90f8629340188671009a029412785b5000e0d5c01289eb202e412461140258a6e3fc40b9827b0842405a003c499009a02942da824f0062005c3fe87d90f361f0c52685d70a92001c29b8e5b1fe20d1c0b9842104f644d406680550416020401280bf017201a40288d530032013c0eb821704324f3499b80650df202b40c191c0809f093c13d80b90bae1b4c072821100ca4cdc056839b009d0146127827b0172175c2a483dd1ac6075c36980e504222ff499b80ad00a101a602684990062293400b87fd0f86001c72d83471a1a38a41fb4055805600c2003c6710062013400394231b21001e02680a50a1200c42da86710932015403480810bae001c1fb8418800f006405280170ffa1e6c0188347000e060c972931880d300c424c85d7041645fc0b980170ffa1f0c52693e280ab0e941658c22800f001c074869480a345b4027c3d723f23cc2026c499002e200452680310bae24045cd82c91b1d00c634c803115e600c456681db002e1ff43e18a4d0a9201340529037209205cc8ab8de70ab20d1c673879d00d1013656681db0062293401e80170ffa21b44804031959a076c00b87fd0f8629342a48ff102e640dc01840478ca619ea020c7d30209007600780b50d1a1a14033804d009e0072016c3490169004628580110baa0e2c7e5806f005a21ec02091f30e1a05a402381ff032e0ca2023c50b09920042016c0111f96142c1c58b8b0baa025401692a9011a0a94053402d80220524285838b0312322c8fc81ff0289004602383252456004404a8329056a00b453b8525061a0b644e48054808f00b4023868107e60542023c0110a1601ec1008095005a001402a4011802201c40288067008d01c611d8c02802300b4285942f016a0ddc008801d001d00460168003000a142c0088055860e011a016c7f30059008e2eb850900f500860108023171626c2011c4e1016a135c4cf807901362632010c4e1016a00841a489708043001427080b509ae1374260807912e226342de843b2726512c3cf82310f12102403b8021019a34dc73e402181ce35fc4cf817302ee1414475401d803a14b4284868d2456135c26e839d000a37c4279854301d60154011833f0ac6) (ReplayFast.packedGroup 6 0x1e00380308017509400540a1827a002a01ac0350015027600382d28137001c7664099800e045204ac0070cf10246003894681174c94005408589c2002a03dd1b5001501d6332800a80e3198c005406f800e279a036c0071279019e003893a80c7001c5f9405f800e24e202bc00712810156003889880a3001c4a2404f800e252a025c00713d101260038942805f001c485402b800e2922014c00711a9009600389dc8047001c55e4021801619dc679401d981a002a00dc6770015004e002800b0cfe004c87f801b21ee01c40278edb00da43c200dc00b0036004c71d83988037002c33e80138122004c9158df521ee006c036807480370244009922b1bea43dc87880552201004e005809123b6006c878801900263f3c00080bd02ba43da00dc01900263f3c000874f0016476c00c80131f9e00045c591e3003602f48208df521ed004e00c800b000242848f1800b0026476c1cb401989ba002a009d0f7246a01d2008c8350015002600380091296011447580df04da26b2007c0b3000f002c04a8007001e147402f400f800e14740038019077e002c5b48019001e001c2ea8ef7003a012c033801100423c840758079059e0ad403d84c1002602bc01581730dea00b45c28c79009244da00cc00b003a00845b482b500f6003c26080190046091c9ca802d006e31da011c00b0096019c008802116d23c8403c82cf013601ea00cc0070032008a00ec011004222aa003c0110042001c5c5801d00be22ac005807900422da416782b500f6003c26093950dea091c0bb8ab6803b012c03380110042001c5c58f2101d6007403780511fbd0076005804b00ce0044010800717163c8400e80eb1c3601ac0318e8723aa04bc02a83971d0500761a38007171601e4010807b00ce05cc0bb900915ba00b4568400780f2008403d8025000e05ec0178177005a2bbc308819c800f0094025819100ce00440758079000e007402b8fba800f012c0c88067002203ac0038fbe804b002c0258b690322019c00880eb059e003c15a807b0052022c81380251f7e4e7c7de808524890096031804b00ce00440758079003a00940e682111f65022e0258067002203ac03c8fb7003a41ca031c04b00ce004407580791cf200747564029801600445b482cf056a01ec00784c10096022c0178f3d136d004600580070132004404a800f16d2386c03c8021059e0ad403d84c10052247447389b11312091c8b381770cb611243a380d30c460d1c01680370a6625b49d1899a8053002c2858095285e00440038e1b00f20064025806717164f6c1bb81910052006c7db90731d46428403181bd07263af481f4099801600445b48019012a001c167807b00ce017c5c593db003624444bb897b0132236a02fc02100ce25f2010c02100ce440a017c07b0096019c02f40218016003c00c807b00961a6c0108023000e1a6c475800b16d201e434d800f056a01ec260817704d61d143d084710892386c4c640138016019c017800b0026003a04dcb8501622e8203dc04b0089019673f807b1f9901368ed800a80570e04012c1b100550076026805b1e422e2c7de40198016003c270800b0d0e1a14117806b003a006404d401d80ce03ac01286f317160072012c067004a1bca00cc00b0d0a4a34343822f0c5e46fc00c942f01390066005838300321a1c007806d108621c43c283dd09ce1f9c032924d24ea1d4400885eb18b101a603a815d00d10276370876300ae1dda04dc0a10dc101a676c807521f201a487b4003800600541884091a3c6002a000c00b0cfe0004044c04b003e005408a40018002012ea28800a8003002c00f8001062219fc00a4001803e0224000821123fe04b403c401fa7aa002a000c08900f2002c00290d100964c1400f8000811341ec00540279c36002a00ac079001602443328543188a48d40058005002a024433285430cc6035c0448075004d02460058091013604e4622409b801609cc8df40918016068c41240898016068c00591db00160944044866307310226341809c810345ec005407d9f32002a020c74b008101d603a806300fa3b6a03ac09b1db9010e0218ed700f643ba021c08100de3b6201dd1ff04f500e6002826a803700e44164007808600ec28e803b1716006c033800701220ddc0018191005241147de805b007241ca01dc0670006006c3a740078036019c01d800700d60072003c0950076006c03380cd0ad20b848ff8006807700ec021c095001500ee5c5801b00ce01ac012c003208a3ef402d86e0800f006c90786e9012a1c3409480070076203a00ec0031e42411402686e08037142c29680cd0036002c5b480950006142ca1780111a6e0c7c0a280ab003a08740b2401d8322010c2e980888037033405280a70a1604d40088d3706460c946cc8211042a02ac8fc800b059e19d404a84d7285634cc4158d151bea13d40128079003601d400e8049009a268a03ac55d0321007626b801d005235d42ad80c0803b2b7c83c807b20ed006e04a80ab019a34dc03a825f003600746f740a7801e002a052c23f08f5019e033800a81431dcc03e87768093012402e88ca813f1a744d3409b80f64402046c4e3083a46fa040c39f016901f61d480b480f70eac05a4071875e02d2037c3b7016901a61e180b480c70ec405a405d8b5602d202dc5b70169015e1da80b480ab)) (q (ReplayFast.packedGroup 5 0x28400340018002027c0488079000e005400f809917161a744cf85cf000e000c00a806b003e1b9474780df115e24847a58e2b11d6043402c8f888013003401e4001813e00240398b8b00f2001c00a801f005a1a740128029003600040204009813e02440038015003e02645c5802b000e000c03c805d001200dc885400980ba001c001806b003e00240cd80128013001c00f8916800f0064003800903c6002c0484009800a1a7401180110982003c0198027006e002403c402780e6008c007804500221304018802500f2009c02d80470152006a011c023000900c634e800480030004029402d80020252015c00106ed00a60008b90804f000465140258002325200dc0011791003e0008007008a001400d800f019e00dc048802300221304026817d0069008e00b809e80374fcc002400b806a0112003c061000b0004022806700ae009c03c817b000e01c4048807b09820014005803700b601940258537008e388453f80250f8201643eb807f083d002e0008067003601b404d844908e200e43d14005800e0074000802700ae00fc022807902f6019c01b805b0016018c00280228017000402b807900b6009c0438445011e00b2003c057004e00a400b805700f2009c01f800b00b6001a014c029010a2ec2013c027002e00740244027802e009c26080110091009e0138056805300040338037002e0114015806f00b60192013c05f004e14dc02840278002019c013806d1876016c03c4017802e00a40488b8b133d00a634e801900ae005e0348017008a01d403c80cd1ede00a4475804f1c8a00c406f85d1010500a6027859f0a6a160403b8d36802f011403c8055002e00fc34e817b01261f2c3a380430c421f243d0805f069e025c237401780fa011403c817b002e1a743a1935b005101f602a8075019a37ac022807902f6167c03e80170d3a1d0c02f87c713b101f602a86830146024202ac04500ea033c34e805480eb011403c8093008a01e40bd87cb00731d1c01c403d8b3e14d401e407380022baa016c00100ce01ac3708ef5010e00b2034c00f000301f466c80008027428c108930503c1003634e85e700a100160028012800300340004007800a001a032c00501dd018e00287aa809b00146bf4043800a098a001c01f000500665c58090802700fc0be81a880030204042804d0032023400280810032000402180131cfa011434e809a80270204042806b0002020400c804301d60134042839900ca004a021c50b01020214a1780050086020400c804d010a02340344043802602040028019009a0214021808d1bea48aa006c075001a0272018c073009d00b601b802d00c5) (q (ReplayFast.packedGroup 1 0x18d4001922d0075000e0008085000200440104001800202440038015003e2e2c001800b00f2015c02480df009e0024017400b8112001a000c0010007) (ReplayFast.packedGroup 0 0xc000801900090006000801d013e005c001c0010116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34191 : (runProg 6 (evenMask 217) (s34191,get4 s34191 0) p34191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h87 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s34191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7290 u116 116),(R u1 Z4 1)⟩,⟨Z1115,(R Z5052 u117 117),Z1115,Z1115⟩,⟨Z1937,(R Z5616 u127 127),Z1937,Z1937⟩,⟨(R u64 Z2887 64),Z6512,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z292,(R Z4707 u127 127),Z7572,Z292⟩,⟨Z1349,(R Z5169 u84 84),Z1349,Z1349⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6740,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4795 u12 12) u76 76) u117 117),(R (R Z7761 u104 104) u116 116),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1566,Z5321,Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z6869 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z895,(R (R (R Z4867 u12 12) u76 76) u127 127),Z895,Z895⟩,⟨Z1764,Z5454,Z1764,Z1764⟩,⟨Z2652,Z6240,Z2652,Z2652⟩,⟨Z3656,Z7018,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7417 u80 80),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5077 u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z1975,(R Z5647 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4742 u12 12) u76 76),Z7599,(R u7 Z339 7)⟩,⟨Z1377,(R (R Z5191 u84 84) u127 127),Z1377,Z1377⟩,⟨Z2217,(R Z5784 u117 117),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6797,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z7801 u116 116),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5361,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2427,(R Z6022 u116 116),Z2427,Z2427⟩,⟨Z3524,Z6891,Z3524,Z3524⟩⟩,⟨⟨(R Z942 u23 23),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1820,Z5496,Z1820,Z1820⟩,⟨Z2671,(R Z6304 u80 80),Z2671,Z2671⟩,⟨Z3713,Z7067,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,Z7495,(R u65 Z66 65)⟩,⟨Z1223,(R Z5113 u84 84),Z1223,Z1223⟩,⟨(R Z2054 u48 48),(R Z5679 u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7650 u116 116),(R u65 Z424 65)⟩,⟨Z1403,Z5239,Z1403,Z1403⟩,⟨Z2242,Z5814,Z2242,Z2242⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4832 u12 12) u76 76),(R Z7830 u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5393 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6923,Z3566,Z3566⟩⟩,⟨⟨Z983,(R Z4913 u84 84),Z983,Z983⟩,⟨Z1836,Z5519,Z1836,Z1836⟩,⟨Z2691,Z6376,Z2691,Z2691⟩,⟨Z3775,Z7096,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4503,(R Z7529 u116 116),(R Z166 u12 12)⟩,⟨Z1288,(R (R Z5137 u84 84) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5706 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6713,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,(R (R Z4778 u12 12) u76 76),(R Z7716 u116 116),Z484⟩,⟨Z1461,(R Z5276 u127 127),Z1461,Z1461⟩,⟨(R u112 Z2285 112),(R Z5861 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,Z6848,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4849 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5426,Z1746,Z1746⟩,⟨Z2605,(R Z6164 u116 116),Z2605,Z2605⟩,⟨Z3610,Z6960,Z3610,Z3610⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z4971,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1885,Z5584,Z1885,Z1885⟩,⟨Z2828,Z6440,Z2828,Z2828⟩,⟨Z3809,(R Z7170 u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R Z7299 u80 80),(R u1 Z9 1)⟩,⟨(R Z1126 u94 94),(R Z5058 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5624 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),(R Z6526 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4723,Z7582,(R (R Z296 u69 69) u72 72)⟩,⟨Z1361,(R (R Z5179 u84 84) u117 117),Z1361,Z1361⟩,⟨Z2186,Z5759,Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z6748,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4799 u12 12) u76 76),(R Z7771 u104 104),(R (R Z545 u67 67) u79 79)⟩,⟨Z1580,Z5338,Z1580,Z1580⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5984,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3498,(R (R Z6876 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z908,(R (R Z4873 u12 12) u76 76),Z908,Z908⟩,⟨Z1788,(R Z5463 u127 127),Z1788,Z1788⟩,⟨Z2658,Z6256,Z2658,Z2658⟩,⟨Z3675,(R Z7034 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u84 84),(R (R Z7463 u80 80) u104 104),(R u1 Z36 1)⟩,⟨Z1194,(R Z5086 u84 84),Z1194,Z1194⟩,⟨(R u7 Z1986 7),(R Z5651 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6600,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7610 u116 116),(R u7 Z343 7)⟩,⟨Z1388,Z5205,Z1388,Z1388⟩,⟨Z2222,(R Z5788 u127 127),Z2222,Z2222⟩,⟨Z3319,(R Z6801 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4817 u12 12) u76 76),(R Z7813 u116 116),Z653⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5371,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6032,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3530,Z6895,Z3530,Z3530⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4898 u12 12) u76 76) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1824,(R Z5504 u117 117),Z1824,Z1824⟩,⟨Z2675,(R Z6328 u80 80),Z2675,Z2675⟩,⟨Z3722,(R Z7074 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4247,Z7502,(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R Z5122 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5686 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7676 u116 116),(R u65 Z431 65)⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2256,Z5829,Z2256,Z2256⟩,⟨Z3375,Z6829,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4836 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R u7 Z720 7)⟩,⟨Z1723,(R Z5407 u127 127),Z1723,Z1723⟩,⟨Z2560,Z6108,Z2560,Z2560⟩,⟨Z3572,Z6931,Z3572,Z3572⟩⟩,⟨⟨Z987,(R (R Z4920 u84 84) u127 127),Z987,Z987⟩,⟨Z1842,(R Z5550 u127 127),Z1842,Z1842⟩,⟨(R (R Z2743 u54 54) u61 61),Z6400,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,Z7107,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4547,Z7538,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5147 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2138,Z5715,Z2138,Z2138⟩,⟨(R u121 Z3058 121),Z6718,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4782 u12 12) u76 76),Z7733,(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5287,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5866,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R Z6854 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4854 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨Z2611,Z6180,Z2611,Z2611⟩,⟨Z3632,(R Z6969 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1082,(R Z4987 u117 117),Z1082,Z1082⟩,⟨Z1895,Z5595,Z1895,Z1895⟩,⟨Z2837,Z6450,Z2837,Z2837⟩,⟨Z3825,(R (R Z7200 u80 80) u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3975 u12 12) u76 76),Z7342,(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5065 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z1959,(R Z5631 u127 127),Z1959,Z1959⟩,⟨(R (R Z2928 u104 104) u128 128),Z6536,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4734 u12 12) u76 76),Z7589,(R u7 Z306 7)⟩,⟨Z1368,(R (R Z5183 u84 84) u117 117),Z1368,Z1368⟩,⟨Z2194,Z5766,Z2194,Z2194⟩,⟨(R u64 Z3219 64),(R Z6780 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z621,(R (R Z4803 u12 12) u76 76),(R Z7780 u116 116),Z621⟩,⟨(R (R Z1602 u79 79) u127 127),Z5344,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2394 126),Z5996,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R Z6883 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,(R Z5472 u127 127),Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z6272,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,(R Z7048 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4147 u84 84),(R (R Z7472 u80 80) u116 116),(R u1 Z40 1)⟩,⟨Z1200,(R Z5091 u84 84),Z1200,Z1200⟩,⟨(R u7 Z1993 7),(R Z5659 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6622 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7621 u116 116),(R u1 Z392 1)⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨Z2226,(R Z5795 u127 127),Z2226,Z2226⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4823 u12 12) u76 76),Z7820,(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6048,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3545,(R Z6899 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z974,(R (R (R Z4902 u12 12) u76 76) u127 127),Z974,Z974⟩,⟨Z1828,(R Z5508 u127 127),Z1828,Z1828⟩,⟨Z2679,(R Z6348 u80 80),Z2679,Z2679⟩,⟨Z3735,Z7083,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4299 u117 117),Z7512,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5126 u84 84) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),(R Z5697 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4768 u12 12) u76 76),Z7688,(R Z461 u12 12)⟩,⟨Z1433,Z5265,Z1433,Z1433⟩,⟨Z2270,Z5835,Z2270,Z2270⟩,⟨Z3382,(R Z6837 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4840 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R Z779 u12 12)⟩,⟨Z1734,Z5415,Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),Z6120,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3589,(R Z6938 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z992,(R Z4936 u127 127),Z992,Z992⟩,⟨Z1859,Z5563,Z1859,Z1859⟩,⟨(R u126 Z2813 126),Z6410,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,(R Z7135 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4603,Z7542,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,(R (R Z5156 u84 84) u127 127),Z1322,Z1322⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5724 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,(R Z6726 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4786 u12 12) u76 76),(R Z7743 u104 104),(R Z492 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5302 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2321 u61 61),(R (R Z5870 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,(R Z6858 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5435,Z1756,Z1756⟩,⟨Z2620,Z6200,Z2620,Z2620⟩,⟨Z3641,(R Z6990 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z1099 u54 54),(R Z5001 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5600,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2850 u23 23),Z6468,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3837,Z7232,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4019 u12 12) u76 76),(R Z7393 u116 116),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5070 u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z1971 u104 104),Z5641,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),Z6568,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4738 u12 12) u76 76),Z7593,(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5187 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2210,Z5780,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z6791 u80 80) u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z632,(R (R Z4808 u12 12) u76 76),(R Z7792 u116 116),Z632⟩,⟨(R u64 Z1615 64),(R Z5351 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2418,(R Z6010 u104 104),Z2418,Z2418⟩,⟨Z3515,Z6887,Z3515,Z3515⟩⟩,⟨⟨Z917,(R (R (R Z4890 u12 12) u76 76) u117 117),Z917,Z917⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5480 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2667,(R Z6288 u116 116),Z2667,Z2667⟩,⟨Z3707,Z7060,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4179 u84 84),(R (R Z7486 u80 80) u116 116),(R u65 Z62 65)⟩,⟨(R Z1207 u23 23),(R Z5102 u84 84),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2036,Z5664,Z2036,Z2036⟩,⟨(R u121 Z2959 121),(R Z6636 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7632 u116 116),(R u65 Z415 65)⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2235,(R Z5810 u127 127),Z2235,Z2235⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4827 u12 12) u76 76),(R Z7824 u104 104),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5382,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z6068,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R Z6915 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z978,(R Z4906 u84 84),Z978,Z978⟩,⟨Z1832,Z5513,Z1832,Z1832⟩,⟨Z2683,Z6358,Z2683,Z2683⟩,⟨Z3741,Z7088,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z160,Z4363,(R Z7520 u116 116),Z160⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5701 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6700,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,(R (R Z4773 u12 12) u76 76),(R Z7703 u116 116),Z472⟩,⟨(R (R Z1444 u76 76) u84 84),Z5269,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨Z3388,Z6841,Z3388,Z3388⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z7851 u116 116),(R (R Z784 u12 12) u48 48)⟩,⟨Z1740,Z5420,Z1740,Z1740⟩,⟨(R (R Z2586 u54 54) u58 58),Z6130,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3595,Z6951,Z3595,Z3595⟩⟩,⟨⟨Z1032,Z4955,Z1032,Z1032⟩,⟨(R (R Z1869 u104 104) u116 116),Z5578,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2821 u117 117),Z6424,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3803,(R Z7150 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z267,(R Z4679 u117 117),(R (R Z7559 u104 104) u116 116),Z267⟩,⟨Z1338,(R Z5163 u84 84),Z1338,Z1338⟩,⟨Z2164,Z5744,Z2164,Z2164⟩,⟨(R (R Z3119 u116 116) u128 128),Z6734,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4790 u12 12) u76 76),(R Z7752 u116 116),(R Z517 u12 12)⟩,⟨Z1554,(R Z5312 u127 127),Z1554,Z1554⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨Z3447,Z6865,Z3447,Z3447⟩⟩,⟨⟨Z877,(R (R Z4863 u12 12) u76 76),Z877,Z877⟩,⟨Z1760,Z5443,Z1760,Z1760⟩,⟨Z2634,Z6224,Z2634,Z2634⟩,⟨Z3647,(R Z7007 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z1103,Z5033,Z1103,Z1103⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R u64 Z2883 64),(R Z6488 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z3854,Z7277,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7293 u80 80),(R u1 Z5 1)⟩,⟨Z1118,(R (R Z5053 u117 117) u127 127),Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),Z5617,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z6514 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z293,(R Z4711 u117 117),(R Z7576 u116 116),Z293⟩,⟨Z1352,(R Z5170 u84 84),Z1352,Z1352⟩,⟨Z2180,(R Z5751 u127 127),Z2180,Z2180⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6741,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4796 u12 12) u76 76),Z7765,(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1574 u23 23),Z5324,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R Z6872 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z897,(R (R Z4870 u12 12) u76 76),Z897,Z897⟩,⟨Z1765,(R Z5460 u117 117),Z1765,Z1765⟩,⟨Z2655,Z6244,Z2655,Z2655⟩,⟨Z3661,(R Z7020 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4069,(R (R Z7421 u80 80) u116 116),(R u65 Z33 65)⟩,⟨(R u87 Z1177 87),(R Z5078 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1976 u104 104),(R Z5648 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4743 u12 12) u76 76),(R Z7603 u116 116),(R u7 Z340 7)⟩,⟨Z1379,(R (R Z5192 u84 84) u127 127),Z1379,Z1379⟩,⟨Z2219,(R (R Z5785 u117 117) u127 127),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6798,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4813 u12 12) u76 76),(R Z7806 u116 116),(R Z650 u69 69)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5362 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u112 Z2428 112),(R Z6024 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3525,Z6892,Z3525,Z3525⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4895 u12 12) u76 76),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1821,(R Z5498 u127 127),Z1821,Z1821⟩,⟨Z2672,(R Z6308 u80 80),Z2672,Z2672⟩,⟨Z3715,(R Z7068 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,Z7497,(R u65 Z67 65)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5114 u84 84) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2055 u48 48),(R Z5683 u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2964 121),(R Z6654 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4760 u12 12) u76 76) u84 84),Z7654,(R u65 Z427 65)⟩,⟨Z1405,Z5244,Z1405,Z1405⟩,⟨Z2244,(R Z5815 u127 127),Z2244,Z2244⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4833 u12 12) u76 76),(R Z7832 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5394,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6094 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6924,Z3568,Z3568⟩⟩,⟨⟨Z984,(R Z4915 u84 84),Z984,Z984⟩,⟨Z1837,(R Z5520 u127 127),Z1837,Z1837⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,⟨Z3776,Z7097,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4531,Z7530,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5138 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5707 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,(R (R Z4779 u12 12) u76 76),(R (R Z7725 u104 104) u116 116),Z485⟩,⟨(R (R Z1469 u30 30) u61 61),Z5277,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),(R Z5862 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3420,Z6849,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4850 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R Z5427 u117 117),Z1749,Z1749⟩,⟨(R Z2607 u116 116),Z6168,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z6961,Z3611,Z3611⟩⟩,⟨⟨Z1076,(R Z4975 u117 117),Z1076,Z1076⟩,⟨Z1888,(R Z5585 u127 127),Z1888,Z1888⟩,⟨Z2830,(R Z6442 u116 116),Z2830,Z2830⟩,⟨Z3822,(R Z7173 u80 80),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7303 u80 80),(R u1 Z12 1)⟩,⟨(R Z1127 u94 94),(R Z5060 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1955,(R Z5628 u117 117),Z1955,Z1955⟩,⟨Z2908,(R Z6528 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4727 u127 127),Z7584,(R (R Z297 u69 69) u72 72)⟩,⟨Z1363,(R Z5180 u84 84),Z1363,Z1363⟩,⟨Z2187,(R Z5760 u127 127),Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6759 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,(R (R Z4800 u12 12) u76 76),(R Z7774 u116 116),Z599⟩,⟨(R u87 Z1581 87),(R Z5339 u127 127),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5986,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3500,(R Z6877 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z909,(R (R Z4874 u12 12) u76 76),Z909,Z909⟩,⟨Z1790,Z5464,Z1790,Z1790⟩,⟨Z2659,Z6260,Z2659,Z2659⟩,⟨Z3677,(R Z7036 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4123 u84 84),(R Z7464 u80 80),(R u1 Z37 1)⟩,⟨Z1195,(R (R Z5087 u84 84) u127 127),Z1195,Z1195⟩,⟨(R u7 Z1987 7),(R Z5652 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6604,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4748 u12 12) u76 76),Z7612,(R u7 Z344 7)⟩,⟨Z1389,Z5206,Z1389,Z1389⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨Z3322,Z6802,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4820 u12 12) u76 76),(R Z7815 u116 116),Z654⟩,⟨Z1659,(R Z5372 u127 127),Z1659,Z1659⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6036,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3531,(R Z6896 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z971,(R (R (R Z4899 u12 12) u76 76) u117 117),Z971,Z971⟩,⟨Z1825,(R (R Z5505 u117 117) u127 127),Z1825,Z1825⟩,⟨Z2676,(R (R Z6332 u80 80) u104 104),Z2676,Z2676⟩,⟨Z3725,(R Z7078 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u127 127),Z7506,(R u65 Z71 65)⟩,⟨(R u57 Z1244 57),(R (R Z5123 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4765 u12 12) u76 76) u84 84),(R (R Z7680 u104 104) u116 116),Z436⟩,⟨Z1421,Z5256,Z1421,Z1421⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5831 u127 127),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3376,Z6830,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z7838 u116 116),(R u7 Z722 7)⟩,⟨Z1724,(R Z5408 u117 117),Z1724,Z1724⟩,⟨Z2563,(R Z6112 u80 80),Z2563,Z2563⟩,⟨Z3574,(R Z6932 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z988,Z4921,Z988,Z988⟩,⟨Z1846,(R Z5558 u127 127),Z1846,Z1846⟩,⟨(R (R Z2744 u54 54) u61 61),Z6404,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R Z7126 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4551 u127 127),Z7539,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5148 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2145,(R Z5716 u127 127),Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4783 u12 12) u76 76) u127 127),Z7737,(R Z489 u76 76)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5867 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z6855,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5432,Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6184,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3633,Z6976,Z3633,Z3633⟩⟩,⟨⟨Z1088,Z4989,Z1088,Z1088⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨Z2839,Z6452,Z2839,Z2839⟩,⟨Z3830,Z7205,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7373,(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5067 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z1960,Z5638,Z1960,Z1960⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6556,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4735 u12 12) u76 76),Z7590,(R u7 Z308 7)⟩,⟨Z1369,(R Z5184 u84 84),Z1369,Z1369⟩,⟨Z2196,(R Z5767 u127 127),Z2196,Z2196⟩,⟨(R u64 Z3220 64),(R Z6782 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z623,(R (R Z4804 u12 12) u76 76),Z7781,Z623⟩,⟨Z1606,Z5347,Z1606,Z1606⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3506,Z6884,Z3506,Z3506⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4880 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5473,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2663 u116 116),(R Z6276 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,Z7054,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u84 84),(R (R Z7477 u80 80) u116 116),(R u1 Z41 1)⟩,⟨Z1201,(R Z5096 u84 84),Z1201,Z1201⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4752 u12 12) u76 76) u84 84),Z7622,(R u1 Z395 1)⟩,⟨Z1393,Z5212,Z1393,Z1393⟩,⟨Z2230,(R Z5807 u117 117),Z2230,Z2230⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩,⟨⟨Z683,(R (R Z4824 u12 12) u76 76),(R Z7821 u116 116),Z683⟩,⟨(R u65 Z1689 65),Z5379,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6052,Z2507,Z2507⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩,⟨⟨Z975,(R (R (R Z4903 u12 12) u76 76) u127 127),Z975,Z975⟩,⟨Z1829,Z5509,Z1829,Z1829⟩,⟨Z2680,Z6350,Z2680,Z2680⟩,⟨Z3737,Z7084,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5127 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R Z5698 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R (R Z6684 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4770 u12 12) u76 76),Z7691,(R Z462 u12 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5266,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2271,(R Z5836 u127 127),Z2271,Z2271⟩,⟨Z3384,Z6838,Z3384,Z3384⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4841 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),(R (R Z780 u12 12) u48 48)⟩,⟨Z1735,(R Z5416 u127 127),Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),Z6124,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3591,(R Z6942 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z994,Z4941,Z994,Z994⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5565 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z6412,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3792,Z7146,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4615,(R Z7544 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1328,(R Z5157 u84 84),Z1328,Z1328⟩,⟨(R Z2160 u58 58),Z5730,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3095 u58 58),(R Z6729 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z493,(R (R Z4787 u12 12) u76 76),(R Z7746 u116 116),Z493⟩,⟨(R Z1498 u94 94),(R (R Z5309 u117 117) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2323,(R (R Z5871 u117 117) u127 127),Z2323,Z2323⟩,⟨Z3443,Z6859,Z3443,Z3443⟩⟩,⟨⟨Z864,(R (R Z4859 u12 12) u76 76),Z864,Z864⟩,⟨Z1757,Z5438,Z1757,Z1757⟩,⟨Z2623,Z6208,Z2623,Z2623⟩,⟨Z3642,Z6991,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5008 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5602,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u87 Z2858 87),Z6472,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z3839,Z7256,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4031 u12 12) u76 76),(R Z7401 u80 80),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5071 u84 84),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z1972 u104 104),(R Z5642 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4739 u12 12) u76 76),Z7594,(R u7 Z336 7)⟩,⟨Z1374,(R (R Z5188 u84 84) u117 117),Z1374,Z1374⟩,⟨Z2212,Z5781,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6793,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z635,(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z7796 u116 116),Z635⟩,⟨Z1623,Z5353,Z1623,Z1623⟩,⟨Z2420,(R Z6012 u104 104),Z2420,Z2420⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩,⟨⟨Z926,(R (R Z4891 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5484 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3708,Z7061,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4183 u84 84),Z7490,(R u65 Z63 65)⟩,⟨(R u87 Z1210 87),(R Z5107 u84 84),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2042,Z5667,Z2042,Z2042⟩,⟨(R u121 Z2960 121),Z6640,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4756 u12 12) u76 76) u84 84),Z7637,(R u65 Z418 65)⟩,⟨Z1398,(R Z5221 u127 127),Z1398,Z1398⟩,⟨Z2238,(R Z5811 u117 117),Z2238,Z2238⟩,⟨Z3352,(R Z6813 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4828 u12 12) u76 76),(R (R Z7825 u104 104) u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5386 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z6918,Z3551,Z3551⟩⟩,⟨⟨Z979,(R Z4907 u84 84),Z979,Z979⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨Z2684,Z6362,Z2684,Z2684⟩,⟨Z3754,(R Z7090 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4415,Z7521,(R Z162 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z5702 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z6708,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R (R Z4774 u12 12) u76 76),Z7704,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),Z5271,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2279 112),(R Z5858 u117 117),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3390,(R Z6843 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4846 u12 12) u76 76),(R Z7852 u116 116),Z811⟩,⟨Z1741,Z5421,Z1741,Z1741⟩,⟨Z2592,Z6136,Z2592,Z2592⟩,⟨Z3596,Z6953,Z3596,Z3596⟩⟩,⟨⟨(R Z1044 u23 23),(R Z4965 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5580 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2825,Z6428,Z2825,Z2825⟩,⟨Z3805,(R Z7156 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z268,Z4683,(R Z7562 u116 116),Z268⟩,⟨(R Z1339 u94 94),(R (R Z5164 u84 84) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2166,Z5745,Z2166,Z2166⟩,⟨(R Z3120 u128 128),Z6735,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4791 u12 12) u76 76),Z7753,(R Z518 u12 12)⟩,⟨Z1556,Z5314,Z1556,Z1556⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩,⟨⟨Z879,(R (R (R Z4864 u12 12) u76 76) u117 117),Z879,Z879⟩,⟨Z1761,Z5444,Z1761,Z1761⟩,⟨Z2635,(R Z6226 u116 116),Z2635,Z2635⟩,⟨Z3649,Z7009,Z3649,Z3649⟩⟩,⟨⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨Z1925,Z5609,Z1925,Z1925⟩,⟨Z2884,Z6492,Z2884,Z2884⟩,⟨Z3858,(R Z7281 u116 116),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7294 u80 80),(R u1 Z6 1)⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5621 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2895 64),(R Z6516 u104 104),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4715 u117 117),Z7577,(R (R Z294 u69 69) u72 72)⟩,⟨Z1358,(R (R Z5171 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2183,(R Z5752 u127 127),Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z6743 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4797 u12 12) u76 76),(R Z7768 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1578 u23 23),Z5325,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u126 Z2384 126),Z5978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3475,(R Z6874 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z899,(R (R Z4871 u12 12) u76 76),Z899,Z899⟩,⟨Z1773,Z5461,Z1773,Z1773⟩,⟨Z2656,Z6248,Z2656,Z2656⟩,⟨Z3663,(R (R Z7029 u104 104) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4105 u117 117),(R Z7428 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,(R Z5080 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6594 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4745 u12 12) u76 76),(R Z7607 u104 104),(R u7 Z341 7)⟩,⟨Z1384,Z5193,Z1384,Z1384⟩,⟨Z2220,Z5786,Z2220,Z2220⟩,⟨Z3317,Z6799,Z3317,Z3317⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4814 u12 12) u76 76),(R Z7808 u104 104),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5363,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6028,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3527,Z6893,Z3527,Z3527⟩⟩,⟨⟨Z958,(R (R Z4896 u12 12) u76 76),Z958,Z958⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨Z2673,(R Z6316 u80 80),Z2673,Z2673⟩,⟨Z3716,(R Z7069 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4239 u117 117),(R Z7499 u116 116),(R u65 Z68 65)⟩,⟨Z1235,(R Z5115 u84 84),Z1235,Z1235⟩,⟨(R Z2056 u48 48),Z5684,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4762 u12 12) u76 76) u84 84),Z7659,(R u65 Z428 65)⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨Z2245,(R Z5816 u127 127),Z2245,Z2245⟩,⟨Z3372,(R Z6827 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7833 u104 104),(R u7 Z716 7)⟩,⟨Z1706,Z5395,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6925,Z3569,Z3569⟩⟩,⟨⟨Z985,(R (R Z4917 u84 84) u117 117),Z985,Z985⟩,⟨Z1838,(R Z5531 u127 127),Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6382 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,Z7101,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4539 u117 117),Z7531,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5142 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,Z5708,Z2131,Z2131⟩,⟨(R u121 Z3047 121),Z6715,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7728 u116 116),Z486⟩,⟨(R (R Z1470 u30 30) u61 61),Z5283,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3422,(R Z6851 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4851 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5429,Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z6172,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z6963,Z3613,Z3613⟩⟩,⟨⟨Z1077,Z4983,Z1077,Z1077⟩,⟨Z1893,(R Z5586 u127 127),Z1893,Z1893⟩,⟨Z2831,(R Z6444 u116 116),Z2831,Z2831⟩,⟨Z3823,Z7179,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R (R Z7305 u80 80) u116 116),(R u1 Z13 1)⟩,⟨(R Z1128 u94 94),(R Z5061 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z5629,Z1956,Z1956⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6532,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4731 u127 127),(R Z7586 u116 116),(R Z298 u69 69)⟩,⟨Z1364,(R Z5181 u84 84),Z1364,Z1364⟩,⟨Z2188,(R Z5764 u117 117),Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z6762 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R (R Z4801 u12 12) u76 76),(R Z7777 u104 104),Z609⟩,⟨(R u87 Z1584 87),Z5340,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z6879 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z910,(R (R (R Z4875 u12 12) u76 76) u127 127),Z910,Z910⟩,⟨Z1791,Z5465,Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6264,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3679,Z7039,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4127 u84 84),(R (R Z7466 u80 80) u116 116),(R u1 Z38 1)⟩,⟨Z1197,(R Z5088 u84 84),Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z5655,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6612 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R Z4749 u12 12) u76 76),(R Z7616 u116 116),Z387⟩,⟨Z1390,(R Z5207 u127 127),Z1390,Z1390⟩,⟨Z2224,Z5793,Z2224,Z2224⟩,⟨Z3323,(R Z6804 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z657,(R (R Z4821 u12 12) u76 76),(R Z7817 u116 116),Z657⟩,⟨(R u1 Z1663 1),Z5373,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6040,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3533,Z6897,Z3533,Z3533⟩⟩,⟨⟨Z972,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z972,Z972⟩,⟨Z1826,Z5506,Z1826,Z1826⟩,⟨Z2677,(R Z6340 u80 80),Z2677,Z2677⟩,⟨Z3727,(R Z7081 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z87,Z4271,(R Z7510 u116 116),Z87⟩,⟨(R u57 Z1248 57),(R Z5124 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z5695,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨Z440,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7683 u116 116),Z440⟩,⟨Z1424,(R Z5257 u127 127),Z1424,Z1424⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5832 u117 117),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3378,Z6833,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4838 u12 12) u76 76),(R Z7840 u116 116),(R u7 Z723 7)⟩,⟨Z1726,(R Z5413 u117 117),Z1726,Z1726⟩,⟨Z2564,Z6114,Z2564,Z2564⟩,⟨Z3575,(R Z6933 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z989,Z4931,Z989,Z989⟩,⟨Z1848,Z5561,Z1848,Z1848⟩,⟨(R u126 Z2809 126),Z6406,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,Z7130,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4579,Z7540,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1316,(R Z5149 u84 84),Z1316,Z1316⟩,⟨Z2151,Z5717,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4784 u12 12) u76 76),(R Z7739 u116 116),(R Z490 u76 76)⟩,⟨Z1487,(R Z5291 u127 127),Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z6856,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4856 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,⟨Z3635,(R Z6980 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z1097 u30 30),(R Z4990 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5597 u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2842,Z6460,Z2842,Z2842⟩,⟨Z3833,Z7217,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3999 u12 12) u76 76),(R Z7375 u116 116),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5068 u84 84),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z1968,(R Z5639 u117 117),Z1968,Z1968⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6562 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4736 u12 12) u76 76),Z7591,(R u7 Z315 7)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨Z2198,(R Z5778 u127 127),Z2198,Z2198⟩,⟨Z3231,(R Z6786 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z625,(R (R Z4805 u12 12) u76 76),(R Z7787 u104 104),Z625⟩,⟨Z1611,(R Z5348 u117 117),Z1611,Z1611⟩,⟨Z2412,Z6004,Z2412,Z2412⟩,⟨Z3509,Z6885,Z3509,Z3509⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4881 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5476,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2664 u116 116),Z6280,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3694,Z7055,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4171 u84 84),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R Z1203 u23 23),(R Z5100 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5662 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7625 u104 104) u116 116),(R u1 Z396 1)⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2232,Z5808,Z2232,Z2232⟩,⟨Z3337,Z6808,Z3337,Z3337⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4825 u12 12) u76 76) u127 127),Z7822,(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5380,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z6901,Z3547,Z3547⟩⟩,⟨⟨Z976,(R Z4904 u84 84),Z976,Z976⟩,⟨Z1830,Z5511,Z1830,Z1830⟩,⟨Z2681,Z6352,Z2681,Z2681⟩,⟨Z3738,Z7085,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,Z7516,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5128 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z5699,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z6686 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4771 u12 12) u76 76),(R Z7695 u116 116),(R Z464 u12 12)⟩,⟨(R Z1442 u84 84),(R Z5267 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 Z2273 112),(R Z5837 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3385,Z6839,Z3385,Z3385⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4843 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),(R Z782 u48 48)⟩,⟨Z1738,(R Z5417 u127 127),Z1738,Z1738⟩,⟨(R Z2584 u58 58),Z6126,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z6946,Z3593,Z3593⟩⟩,⟨⟨Z995,Z4946,Z995,Z995⟩,⟨(R Z1866 u104 104),(R Z5576 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2816 126),Z6416,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3795,(R Z7147 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4639,(R Z7547 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5159 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5731 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3107,Z6732,Z3107,Z3107⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4788 u12 12) u76 76),Z7747,(R Z514 u12 12)⟩,⟨Z1499,Z5310,Z1499,Z1499⟩,⟨Z2334,(R Z5872 u127 127),Z2334,Z2334⟩,⟨Z3445,(R Z6861 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z873,(R (R Z4860 u12 12) u76 76),Z873,Z873⟩,⟨Z1758,(R Z5439 u117 117),Z1758,Z1758⟩,⟨Z2625,Z6212,Z2625,Z2625⟩,⟨Z3644,Z6992,Z3644,Z3644⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5020 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5606,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6476 u104 104),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3840,(R Z7270 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7412 u80 80),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5072 u84 84) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z1973 u104 104),(R Z5643 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4740 u12 12) u76 76),(R Z7595 u116 116),(R u7 Z337 7)⟩,⟨Z1375,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1375,Z1375⟩,⟨Z2213,(R Z5782 u127 127),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6795,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4810 u12 12) u76 76),(R Z7798 u104 104),(R (R Z646 u69 69) u79 79)⟩,⟨(R u64 Z1626 64),Z5355,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2425 u48 48),Z6016,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z4892 u12 12) u76 76),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨Z2669,(R Z6296 u80 80),Z2669,Z2669⟩,⟨Z3710,(R Z7063 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4187 u84 84) u127 127),Z7491,(R u65 Z64 65)⟩,⟨(R u87 Z1212 87),(R Z5110 u84 84),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2052 u48 48),Z5670,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7641 u116 116),(R u65 Z421 65)⟩,⟨Z1399,Z5222,Z1399,Z1399⟩,⟨Z2239,(R Z5812 u117 117),Z2239,Z2239⟩,⟨Z3353,Z6814,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4829 u12 12) u76 76),(R Z7826 u104 104),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5387,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6080,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6919,Z3563,Z3563⟩⟩,⟨⟨Z980,(R Z4909 u84 84),Z980,Z980⟩,⟨Z1834,(R Z5517 u117 117),Z1834,Z1834⟩,⟨Z2685,Z6368,Z2685,Z2685⟩,⟨Z3756,Z7091,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4455 u117 117),Z7522,(R Z163 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5135 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z6710 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R (R Z4775 u12 12) u76 76),Z7708,Z476⟩,⟨(R (R Z1446 u76 76) u84 84),Z5274,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2280 112),(R (R Z5859 u117 117) u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,(R Z6846 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4847 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5422,Z1743,Z1743⟩,⟨Z2593,Z6148,Z2593,Z2593⟩,⟨Z3608,Z6955,Z3608,Z3608⟩⟩,⟨⟨(R Z1046 u23 23),Z4966,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1871,(R Z5581 u117 117),Z1871,Z1871⟩,⟨Z2826,(R Z6430 u104 104),Z2826,Z2826⟩,⟨Z3806,(R Z7158 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z269,Z4687,(R Z7566 u116 116),Z269⟩,⟨(R Z1340 u94 94),(R Z5167 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,(R Z5747 u117 117),Z2171,Z2171⟩,⟨(R Z3121 u116 116),Z6737,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z519,(R (R Z4793 u12 12) u76 76),(R Z7757 u116 116),Z519⟩,⟨Z1557,Z5316,Z1557,Z1557⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨Z3469,(R Z6867 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z882,(R (R Z4865 u12 12) u76 76),Z882,Z882⟩,⟨Z1762,Z5452,Z1762,Z1762⟩,⟨Z2637,Z6232,Z2637,Z2637⟩,⟨Z3651,Z7012,Z3651,Z3651⟩⟩,⟨⟨Z1108,(R Z5047 u117 117),Z1108,Z1108⟩,⟨Z1928,Z5614,Z1928,Z1928⟩,⟨Z2885,Z6500,Z2885,Z2885⟩,⟨Z3859,(R (R Z7285 u104 104) u116 116),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7298 u80 80),(R u1 Z7 1)⟩,⟨(R Z1124 u94 94),(R Z5056 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5623,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,Z6524,Z2897,Z2897⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4719 u117 117) u127 127),Z7578,(R (R Z295 u69 69) u72 72)⟩,⟨Z1359,(R Z5178 u84 84),Z1359,Z1359⟩,⟨Z2185,Z5753,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z6746 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z4798 u12 12) u76 76) u127 127),Z7769,(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1579 u23 23),(R Z5326 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5980,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3489,(R Z6875 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z907,(R (R (R Z4872 u12 12) u76 76) u117 117),Z907,Z907⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨Z2657,Z6252,Z2657,Z2657⟩,⟨Z3671,(R Z7030 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z4115,(R (R Z7442 u80 80) u116 116),Z35⟩,⟨Z1193,(R Z5085 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6596 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4746 u12 12) u76 76),Z7608,(R u7 Z342 7)⟩,⟨Z1386,Z5198,Z1386,Z1386⟩,⟨Z2221,(R Z5787 u127 127),Z2221,Z2221⟩,⟨Z3318,Z6800,Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R Z4816 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),Z652⟩,⟨(R (R Z1657 u80 80) u128 128),Z5364,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u112 Z2481 112),Z6030,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩,⟨⟨(R u87 Z961 87),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1823,(R Z5502 u127 127),Z1823,Z1823⟩,⟨Z2674,(R Z6324 u80 80),Z2674,Z2674⟩,⟨Z3719,(R Z7073 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4243,Z7500,(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6664,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7665 u116 116),(R u65 Z430 65)⟩,⟨Z1409,(R Z5246 u127 127),Z1409,Z1409⟩,⟨Z2250,(R Z5828 u117 117),Z2250,Z2250⟩,⟨Z3373,Z6828,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4835 u12 12) u76 76),(R Z7834 u104 104),(R u7 Z719 7)⟩,⟨Z1712,(R Z5396 u127 127),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6104,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z6928,Z3570,Z3570⟩⟩,⟨⟨Z986,(R Z4919 u84 84),Z986,Z986⟩,⟨Z1839,(R Z5541 u127 127),Z1839,Z1839⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6394 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,(R Z7105 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4543,(R Z7537 u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1312 u58 58),(R Z5146 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z6716 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4781 u12 12) u76 76),(R Z7732 u116 116),(R Z487 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5284 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,(R (R Z5865 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3424,Z6852,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4853 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R Z5430 u127 127),Z1751,Z1751⟩,⟨(R Z2610 u116 116),(R Z6176 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩,⟨⟨Z1079,Z4986,Z1079,Z1079⟩,⟨Z1894,Z5590,Z1894,Z1894⟩,⟨Z2836,Z6448,Z2836,Z2836⟩,⟨Z3824,(R Z7193 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,Z7322,(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5063 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z1957,Z5630,Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),Z6534,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4733 u12 12) u76 76) u84 84),Z7588,(R u7 Z304 7)⟩,⟨Z1365,(R (R Z5182 u84 84) u127 127),Z1365,Z1365⟩,⟨Z2189,Z5765,Z2189,Z2189⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6764 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4802 u12 12) u76 76),Z7778,Z615⟩,⟨(R u87 Z1590 87),Z5341,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u126 Z2393 126),Z5992,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z6881 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4877 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨(R Z2661 u116 116),Z6268,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,Z7046,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4131 u84 84),(R (R Z7469 u80 80) u104 104),(R u1 Z39 1)⟩,⟨Z1198,(R Z5089 u84 84),Z1198,Z1198⟩,⟨(R u7 Z1992 7),Z5658,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6616,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4750 u12 12) u76 76) u127 127),Z7617,(R u1 Z389 1)⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨Z2225,Z5794,Z2225,Z2225⟩,⟨Z3324,Z6805,Z3324,Z3324⟩⟩,⟨⟨Z663,(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z7818 u104 104),Z663⟩,⟨(R u1 Z1666 1),Z5374,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6044 u80 80),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3534,Z6898,Z3534,Z3534⟩⟩,⟨⟨Z973,(R (R Z4901 u12 12) u76 76),Z973,Z973⟩,⟨Z1827,(R Z5507 u127 127),Z1827,Z1827⟩,⟨Z2678,(R (R Z6342 u80 80) u116 116),Z2678,Z2678⟩,⟨Z3733,Z7082,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4291,Z7511,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5125 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5696,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z6680 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z7685 u116 116),Z459⟩,⟨Z1427,Z5262,Z1427,Z1427⟩,⟨(R u112 Z2269 112),(R (R Z5834 u117 117) u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3380,Z6835,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4839 u12 12) u76 76),(R Z7842 u116 116),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5414 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2576,Z6116,Z2576,Z2576⟩,⟨Z3579,(R Z6937 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z990,Z4935,Z990,Z990⟩,⟨Z1853,(R Z5562 u117 117),Z1853,Z1853⟩,⟨(R u126 Z2812 126),Z6408,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3786,(R Z7132 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4583,(R Z7541 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1317,(R Z5151 u84 84),Z1317,Z1317⟩,⟨(R (R Z2157 u46 46) u58 58),Z5723,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6725,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z491,(R (R Z4785 u12 12) u76 76),Z7741,Z491⟩,⟨(R Z1495 u94 94),Z5300,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z6857,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4857 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5434,Z1755,Z1755⟩,⟨Z2619,Z6192,Z2619,Z2619⟩,⟨Z3637,Z6986,Z3637,Z3637⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5000,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5599,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2848 u23 23),Z6464,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3835,(R Z7225 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4011 u12 12) u76 76),(R (R Z7390 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5069 u84 84) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1969,Z5640,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6564 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4737 u12 12) u76 76),(R Z7592 u104 104),(R (R u7 Z317 7) u23 23)⟩,⟨Z1372,(R (R Z5186 u84 84) u127 127),Z1372,Z1372⟩,⟨Z2207,(R Z5779 u117 117),Z2207,Z2207⟩,⟨(R Z3237 u61 61),(R (R Z6788 u80 80) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z631,(R (R Z4807 u12 12) u76 76),(R (R Z7789 u104 104) u116 116),Z631⟩,⟨Z1614,Z5350,Z1614,Z1614⟩,⟨Z2413,Z6008,Z2413,Z2413⟩,⟨Z3512,(R Z6886 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1815 u67 67),Z5479,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2665,Z6284,Z2665,Z2665⟩,⟨Z3696,Z7059,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4177 u84 84),(R (R Z7484 u80 80) u116 116),(R u1 Z44 1)⟩,⟨(R Z1205 u23 23),(R (R Z5101 u84 84) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u7 Z1997 7),Z5663,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6634 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z7628 u116 116),(R u1 Z398 1)⟩,⟨Z1395,Z5219,Z1395,Z1395⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨Z3339,Z6809,Z3339,Z3339⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4826 u12 12) u76 76),(R Z7823 u104 104),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5381 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z6904,Z3548,Z3548⟩⟩,⟨⟨Z977,(R Z4905 u84 84),Z977,Z977⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨Z2682,Z6356,Z2682,Z2682⟩,⟨Z3739,Z7087,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4311 u127 127),Z7518,Z141⟩,⟨(R u121 Z1274 121),(R Z5130 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z6688 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4772 u12 12) u76 76),Z7696,(R Z466 u12 12)⟩,⟨(R Z1443 u76 76),Z5268,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u112 Z2274 112),Z5854,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3386,Z6840,Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4844 u12 12) u76 76),(R Z7849 u116 116),(R (R Z783 u12 12) u48 48)⟩,⟨Z1739,Z5419,Z1739,Z1739⟩,⟨(R (R Z2585 u54 54) u58 58),Z6128,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3594,Z6950,Z3594,Z3594⟩⟩,⟨⟨Z1023,(R Z4951 u127 127),Z1023,Z1023⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5577 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6420,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3801,Z7148,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z247,Z4643,(R Z7550 u116 116),Z247⟩,⟨(R Z1337 u94 94),(R Z5162 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5740,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6733 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4789 u12 12) u76 76),(R Z7749 u104 104),(R Z515 u12 12)⟩,⟨Z1553,(R Z5311 u127 127),Z1553,Z1553⟩,⟨Z2336,Z5956,Z2336,Z2336⟩,⟨Z3446,(R Z6864 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z875,(R (R Z4862 u12 12) u76 76),Z875,Z875⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨Z2632,(R Z6216 u104 104),Z2632,Z2632⟩,⟨Z3645,Z6995,Z3645,Z3645⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5021,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5607 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2878,Z6484,Z2878,Z2878⟩,⟨Z3841,(R Z7276 u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4041 u12 12) u76 76),(R Z7413 u80 80),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5073 u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z1974 u104 104),(R Z5646 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6584 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4741 u12 12) u76 76),Z7596,(R u7 Z338 7)⟩,⟨Z1376,(R Z5190 u84 84),Z1376,Z1376⟩,⟨Z2216,(R Z5783 u117 117),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6796,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4811 u12 12) u76 76),Z7799,(R (R Z647 u69 69) u79 79)⟩,⟨Z1637,Z5360,Z1637,Z1637⟩,⟨(R Z2426 u48 48),Z6020,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3521,Z6890,Z3521,Z3521⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1819,(R Z5487 u127 127),Z1819,Z1819⟩,⟨Z2670,(R Z6300 u80 80),Z2670,Z2670⟩,⟨Z3712,Z7064,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4191,Z7494,(R u65 Z65 65)⟩,⟨(R u87 Z1217 87),(R (R Z5111 u84 84) u117 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2053,(R Z5671 u127 127),Z2053,Z2053⟩,⟨(R u121 Z2962 121),(R Z6646 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4758 u12 12) u76 76) u84 84),Z7646,(R u65 Z422 65)⟩,⟨Z1401,Z5235,Z1401,Z1401⟩,⟨Z2241,(R (R Z5813 u117 117) u127 127),Z2241,Z2241⟩,⟨Z3355,(R Z6816 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4830 u12 12) u76 76),(R Z7828 u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5389 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z6082 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6920,Z3564,Z3564⟩⟩,⟨⟨Z982,(R Z4910 u84 84),Z982,Z982⟩,⟨Z1835,Z5518,Z1835,Z1835⟩,⟨Z2686,Z6372,Z2686,Z2686⟩,⟨Z3763,(R Z7093 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4467 u127 127),Z7525,Z164⟩,⟨Z1282,(R Z5136 u84 84),Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z5705,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z6712 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,(R (R Z4776 u12 12) u76 76),(R Z7710 u116 116),Z483⟩,⟨Z1447,Z5275,Z1447,Z1447⟩,⟨Z2282,Z5860,Z2282,Z2282⟩,⟨Z3415,Z6847,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5423,Z1744,Z1744⟩,⟨Z2596,(R Z6162 u116 116),Z2596,Z2596⟩,⟨Z3609,(R Z6957 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z1049 u23 23),Z4968,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1879,(R (R Z5583 u117 117) u127 127),Z1879,Z1879⟩,⟨Z2827,(R Z6432 u104 104),Z2827,Z2827⟩,⟨Z3808,(R (R Z7165 u104 104) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z270,(R Z4691 u127 127),Z7568,Z270⟩,⟨Z1341,(R (R Z5168 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2173,(R (R Z5749 u117 117) u127 127),Z2173,Z2173⟩,⟨(R (R Z3123 u116 116) u128 128),Z6738,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z535,(R (R Z4794 u12 12) u76 76),(R Z7759 u104 104),Z535⟩,⟨Z1560,Z5319,Z1560,Z1560⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5972 u80 80),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩,⟨⟨Z885,(R (R Z4866 u12 12) u76 76),Z885,Z885⟩,⟨Z1763,(R Z5453 u127 127),Z1763,Z1763⟩,⟨Z2651,(R Z6236 u80 80),Z2651,Z2651⟩,⟨Z3653,(R Z7014 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z1114,Z5048,Z1114,Z1114⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u64 Z2886 64),Z6508,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z3861,(R Z7288 u116 116),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34191 ok34191)
