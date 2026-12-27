import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944576715079738) (lf 972885278631592004) (lf 90117)) (node (lf 100066766635142) (lf 9150566944242804670516) (lf 100066766635142) (lf 100066766635142)) (node (lf 5839167571) (lf 1130494775330652172) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 614411) (lf 119855828156506) (lf 614411) (lf 614411)) (node (lf 99517816152213) (lf 981886979388538938) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 137999849668640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 8043618171436002656284) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 126452293746760) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245099679) (lf 1130525565012131902) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440973) (lf 828746997589868570) (lf 3440973) (lf 3440973))) (node (node (lf 120956816408724) (lf 1117004865827602476) (lf 120956816408724) (lf 120956816408724)) (node (lf 57730333745223) (lf 1117010363788755030) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 828737101985218568) (lf 8121032807) (lf 8121032807)) (node (lf 810733704162213916) (lf 7969885242734605287460) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1335431) (lf 9060728904) (lf 1335431) (lf 1335431)) (node (lf 10920940896786177097736) (lf 837769591081353270) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1531272257522516036) (lf 1130493676355878932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056427) (lf 747674506507845644) (lf 2056427) (lf 2056427))) (node (node (lf 385041) (lf 1035953267681312868) (lf 385041) (lf 385041)) (node (lf 93696104730988573316399126) (lf 8634058113476532584506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930389) (lf 1130504672546062372) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 7231862348601457147924) (lf 3309863) (lf 3309863))) (node (node (lf 14563860617) (lf 8412670146501176623132) (lf 14563860617) (lf 14563860617)) (node (lf 14161584323) (lf 1008918475173527628) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130522267282505802) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 6789167515727921758234) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 1117015860944044076) (lf 12819095707) (lf 12819095707)) (node (lf 58829979607107) (lf 8634103170363527299168) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126029114627145898) (lf 8191102041038283653128) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 1116978477548142603) (lf 7969822193439333613606) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630618117) (lf 981901276328181844) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 918834387998048310) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232775721031) (lf 137998775877654) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 963882476215304264) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 1103490771497566246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 7305793440084505690132) (lf 3522869) (lf 3522869))) (node (node (lf 50029725442067) (lf 1008892086894460956) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926090784102505085681668) (lf 9150566961834990714964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139264581) (lf 6789032397843495747592) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359079) (lf 828753594659684384) (lf 3359079) (lf 3359079))) (node (node (lf 3422871587) (lf 8486322028001467220020) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 1117021358905032810) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 828737105609293832) (lf 2056437) (lf 2056437)) (node (lf 963869282075574283) (lf 999890383721447462) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 188423) (lf 1117010364392734806) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 981884782781349942) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 134700509429786) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 8191210129628363997196) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 85770363043868) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 1053959967663112264) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 6272631657866327261206) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539944263818) (lf 98964502642732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 47834058006599) (lf 8486484176279750525014) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 6789077433839769534472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 8191102056431446442020) (lf 3506547) (lf 3506547))) (node (node (lf 6778429477) (lf 9150503893848021368884) (lf 6778429477) (lf 6778429477)) (node (lf 6375989323) (lf 1130512367248523272) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 909801898499457032) (lf 2007269) (lf 2007269)) (node (lf 1008906381149601846) (lf 882806689014251576) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 155659) (lf 102263910547514) (lf 909835983762571334) (lf 155659)) (node (lf 1035927981061849222) (lf 8634085131775761973300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1130511268005314572) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 5682272791614206427148) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1663115) (lf 1026943867054456843) (lf 1663115) (lf 1663115)) (node (lf 1098977826827436180) (lf 102263037689914) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769429) (lf 138001863180320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 954848888547246108) (lf 12282159251) (lf 12282159251)) (node (lf 12819325087) (lf 8265096220299510841420) (lf 12819325087) (lf 12819325087)) (node (lf 1008928926708908190) (lf 1130512371275055172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375445) (lf 972862187813208090) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 116556688949292) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 9150593986731289870426) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 6789140484234552836104) (lf 7047258185) (lf 7047258185)) (node (lf 954848891969896476) (lf 8191327236412815376420) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597579) (lf 963882476215304203) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 8633913996089433210934) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330785941) (lf 1130504671472320532) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007261) (lf 891789696731185164) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 8634085135074296856634) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570708) (lf 1130512369127571492) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244331) (lf 7453232284685629177876) (lf 3244331) (lf 3244331))) (node (node (lf 14564139157) (lf 8265105201110486532124) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 1026932873683042380) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 134704670769240) (lf 6913024067) (lf 6913024067)) (node (lf 3490139) (lf 7305739400187512029210) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 125352782102572) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 9150621011627589025888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 7010528434717234380808) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771236130844) (lf 7453340380972290916390) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 9463472261) (lf 1035944471856726100) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 9150539923744552026166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232641372183) (lf 1130496975025029142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 128652189614186) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 1117004865827602504) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1103500667102363686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522871) (lf 8191246162823429537812) (lf 3522871) (lf 3522871))) (node (node (lf 85231410240267290920763402) (lf 9150620974244193681436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 8634085149367948017748) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 5682263782215928414216) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359083) (lf 909820588183601184) (lf 3359083) (lf 3359083))) (node (node (lf 12013838499) (lf 8264979113515059462196) (lf 12013838499) (lf 12013838499)) (node (lf 182524098150412) (lf 1130485978969063432) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439)) (node (lf 1035926877187244043) (lf 7453340383171314171946) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 1237127) (lf 1008926172358901850) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1130496975293464602) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 891789699013197836) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 8486313007608072929308) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 1053962166686400584) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1130507972423172152) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 7305658333195195957270) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 100064014286892) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 8412724221582542372950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 7969669054559328321544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 7453250307880231714852) (lf 3408249) (lf 3408249))) (node (node (lf 98967120789636) (lf 8265096207105371308084) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 74774173515784) (lf 8523817079) (lf 8523817079)) (node (lf 1035927979182309430) (lf 891813888671662136) (lf 1035927979182309430) (lf 1035927979182309430))))) (node (node (node (node (lf 548899) (lf 123154362794056) (lf 108859033976902) (lf 548899)) (node (lf 3825524745) (lf 9150611980239078457396) (lf 3825524745) (lf 3825524745)) (node (lf 14295916691) (lf 1103503963892465676) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 6272586616372495335436) (lf 8121032761) (lf 8121032761))) (node (node (lf 80999653353768227677749252) (lf 1053965467436007520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 918836587021303866) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987498068) (lf 138003608223776) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3490077) (lf 747678904554356756) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1026906483658915868) (lf 14429905047) (lf 14429905047)) (node (lf 1564857) (lf 9150548943038434689100) (lf 1564857) (lf 1564857)) (node (lf 6510338137) (lf 138001863524420) (lf 6510338137) (lf 6510338137)) (node (lf 3490133) (lf 7453223280784909303834) (lf 3490133) (lf 3490133))) (node (node (lf 6375612447) (lf 1117010363385823276) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527523827993837576) (lf 1026940570264436826) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1630363545429098570) (lf 738665112659066888) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 981870490002604060) (lf 6789167522324991524902) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 7158066364012550996100) (lf 1035940071326973963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 963870381587365942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 1130512368053829652) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523604031) (lf 6272631652368769122316) (lf 8523604031) (lf 8523604031))) (node (node (lf 113260301992070) (lf 1117019160485757030) (lf 113260301992070) (lf 113260301992070)) (node (lf 135802505322647) (lf 9150611983537613340730) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1130525563267301412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 7969759133148945661972) (lf 3457325) (lf 3457325))) (node (node (lf 118759605059732) (lf 8486484144393913319452) (lf 118759605059732) (lf 118759605059732)) (node (lf 46734143692867) (lf 1053954471447314508) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 138003608305758) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 128651317035052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314784459) (lf 1117015861346893920) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 765686710423339016) (lf 974947) (lf 974947)) (node (lf 136348502523948) (lf 7453376409769309945894) (lf 136348502523948) (lf 136348502523948)))) (node (node (node (lf 10000375941) (lf 116557293273172) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 8634040096878999814198) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038389123694614) (lf 1130511268676403222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 6789167508031340363788) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 810733698323677212) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1026937269984591944) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 134701315325990) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 972858890352525332) (lf 3473723) (lf 3473723))) (node (node (lf 102815008792731) (lf 1116978477951549468) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 1026937271729553492) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370116) (lf 7231790284410349322248) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539307) (lf 101162049536032) (lf 3539307) (lf 3539307))) (node (node (lf 15235080355) (lf 954862082686779444) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 1130493675550572552) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 882780301137838088) (lf 2056419) (lf 2056419)) (node (lf 1116991672963498036) (lf 8191264189316566958122) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 4899020805) (lf 1035947770123173978) (lf 4899020805) (lf 4899020805)) (node (lf 12550824083) (lf 8634112154473037873206) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1103490770692259866) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 8191327223218675843084) (lf 3293455) (lf 3293455))) (node (node (lf 14295474325) (lf 819740898920677404) (lf 14295474325) (lf 14295474325)) (node (lf 1126002723126591642) (lf 1035951066443415624) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451415) (lf 134702523285560) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408201) (lf 7453313350578433622038) (lf 3408201) (lf 3408201))) (node (node (lf 1279039888305635348) (lf 116553870278700) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 963883583311200390) (lf 1008923972731666518) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008761233574) (lf 6125012661583527231496) (lf 127008761233574) (lf 127008761233574)) (node (lf 3539321) (lf 7453313358275015016484) (lf 3539321) (lf 3539321))) (node (node (lf 1026919682161262724) (lf 8265105214304626065460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 6051198665889813790732) (lf 8523800679) (lf 8523800679)) (node (lf 1116992772475125814) (lf 101162452582456) (lf 1116992772475125814) (lf 1116992772475125814))))) (node (node (node (node (lf 1204357) (lf 126453166161992) (lf 118754638626904) (lf 1204357)) (node (lf 7046897701) (lf 1035926878798266420) (lf 7046897701) (lf 7046897701)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437720) (lf 7305604284502109274124) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 918820095354028164) (lf 1117015862219309152) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65425170161703) (lf 8412679170193105797178) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 1130494776941264932) (lf 14564384981) (lf 14564384981)) (node (lf 3244321) (lf 909808493555613716) (lf 3244321) (lf 3244321))) (node (node (lf 10134659209) (lf 8265060165114212745244) (lf 10134659209) (lf 10134659209)) (node (lf 5033730115) (lf 981896877409255500) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1130525565549002822) (lf 15101321437) (lf 15101321437)) (node (lf 3178841) (lf 7231871359099246788634) (lf 3178841) (lf 3178841))) (node (node (lf 4228112407) (lf 1117012562409111596) (lf 4228112407) (lf 4228112407)) (node (lf 50032947060803) (lf 9150639022727563657306) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 7231871349203642138632) (lf 129207851638955) (lf 129207851638955)) (node (lf 1035913685262712860) (lf 7010591501604692099110) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 2483101701) (lf 112159515197516) (lf 2483101701) (lf 2483101701)) (node (lf 102266058326154) (lf 1116992771199664182) (lf 102266058326154) (lf 102266058326154)) (node (lf 9002984002601856041108) (lf 134700107366420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991329) (lf 7453223273088327909388) (lf 991329) (lf 991329))) (node (node (lf 1204243) (lf 126452293746699) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1035930177333149754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1103483074916057126) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 7453313349478921994260) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 8412724189696705167388) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 8634040113371674230868) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 828752495148040224) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 7896026217641687826484) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 1053967665586847844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 7453313342881852227592) (lf 811059) (lf 811059)) (node (lf 8456077323) (lf 891803993067012134) (lf 8456077323) (lf 8456077323)))) (node (node (node (lf 13221666949) (lf 1008923973335646294) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1130525562327777302) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 7453313345080875483148) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465157) (lf 1008892084880769052) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 981902372551442504) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1130507971483648042) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 6051225692985136201750) (lf 3244351) (lf 3244351))) (node (node (lf 120409073901723) (lf 1008905279020367916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026937276495052932) (lf 9150639019429028773972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 8191020976244990836744) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1116991671688036404) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1130507969201946632) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 891787499989942280) (lf 1859763) (lf 1859763)) (node (lf 837769590141796359) (lf 999892582744703018) (lf 837769590141796359) (lf 837769590141796359)))) (node (node (node (lf 1138699) (lf 1053962168901124186) (lf 1138699) (lf 1138699)) (node (lf 1387139475112869908) (lf 1053942376819408950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1777753) (lf 137999044902938) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7453160227091591118868) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626117) (lf 8486322014807327686684) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576148511) (lf 1035953265466703944) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195735) (lf 1130512370872401982) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195211) (lf 891795196571336726) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230805) (lf 126450682888236) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9150621006130030886998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 7453178234893030866952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 7453367401470543560740) (lf 3383707) (lf 3383707))) (node (node (lf 3691372583) (lf 8265123228703135580212) (lf 3691372583) (lf 3691372583)) (node (lf 1843407) (lf 1130488178260787212) (lf 1843407) (lf 1843407)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647)) (node (lf 954865381221548043) (lf 8191246189211708604484) (lf 954865381221548043) (lf 954865381221548043)))))) (node (node (node (node (node (lf 155653) (lf 1116994971229945914) (lf 999906876395864132) (lf 155653)) (node (lf 126455045701766) (lf 981883683269722164) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 1130496974353940492) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 8191020978444014092300) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 119855223881739) (lf 1155211) (lf 1155211)) (node (lf 101716973625493) (lf 1026922976333332538) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 138000118136864) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 6272586620770541846548) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856606773254) (lf 8633913981795782049820) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719070564040734) (lf 1117021358502264904) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1008928926708973774) (lf 138001460822078) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457357) (lf 855768595756744730) (lf 3457357) (lf 3457357))) (node (node (lf 120956816408716) (lf 112158642372652) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166964745) (lf 8412724223781565628506) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 891787497707929608) (lf 7047274569) (lf 7047274569)) (node (lf 819740903416971292) (lf 891802893152731172) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1597575) (lf 8456306699) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8043618185729653817398) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 1103473178103300116) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 765688905285763084) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 1035953267949748324) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 9150566947541339553850) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1130507971080994852) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 7453223277486374420500) (lf 3457321) (lf 3457321))) (node (node (lf 14564139159) (lf 9150539909450900865052) (lf 14564139159) (lf 14564139159)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1130525565817438282) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 7453250302382673575962) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 123153758814252) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 747672311913824264) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116978478823964700) (lf 8191183122324250886182) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483200005) (lf 1008922874092453972) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8043735279319965663286) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 1103472078725873686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 7010510422517748121612) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 128651317035015) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1008918473160097864) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 1130512369261789222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 7969876226739257507860) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 981901275455766612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408231) (lf 891803990382395424) (lf 3408231) (lf 3408231))) (node (node (lf 6644097059) (lf 8633895980591412068404) (lf 6644097059) (lf 6644097059)) (node (lf 182524098199620) (lf 1103458883646619656) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 7453340364479616499720) (lf 2007267) (lf 2007267)) (node (lf 981883684142137396) (lf 91266847932454) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 319495) (lf 1117010364661170262) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 8412724203990356328502) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 137999044313114) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301))) (node (node (lf 12147925139) (lf 7527082315773431414812) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371814629402) (lf 1117010363385823304) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 7453223278585886048278) (lf 3195205) (lf 3195205))) (node (node (lf 8043618171440365453450) (lf 1008906378532012076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687899719) (lf 8634058128869695373398) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 7231799291609604079624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539315) (lf 747687705076613156) (lf 3539315) (lf 3539315))) (node (node (lf 55528894341157) (lf 918833288486420532) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8191327221019652587528) (lf 2007253) (lf 2007253)) (node (lf 1008906378532012043) (lf 7969885253729721565240) (lf 1008906378532012043) (lf 1008906378532012043))))) (node (node (node (node (lf 548875) (lf 112159246352456) (lf 8191327255104513048646) (lf 548875)) (node (lf 3825524773) (lf 9150593965840568942644) (lf 3825524773) (lf 3825524773)) (node (lf 14430150867) (lf 1103490769752735756) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 8043699252721969889338) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865737) (lf 138001997414432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7969687075554907602964) (lf 3375389) (lf 3375389))) (node (node (lf 14429642899) (lf 963856087936204828) (lf 14429642899) (lf 14429642899)) (node (lf 12819292319) (lf 8486457149184428113996) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926440472734) (lf 1103500669115629636) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 6125057707475405668378) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 981902372551442476) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 1008926171754922074) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 7231862342004387381256) (lf 8121032777) (lf 8121032777)) (node (lf 963856091224653852) (lf 972867686445547556) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 9150422830154240180278) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 1103486372243030036) (lf 117112149942421) (lf 117112149942421)) (node (lf 16779215068) (lf 909804095509102604) (lf 16779215068) (lf 16779215068))) (node (node (lf 1302663) (lf 125352782102539) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 9150593969139103825978) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1130514568150859812) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 9150548916650155622428) (lf 14564139145) (lf 14564139145)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 138003205652568) (lf 6913024035) (lf 6913024035)) (node (lf 3539291) (lf 7453313352777456877594) (lf 3539291) (lf 3539291))) (node (node (lf 999903581552459926) (lf 1117019159478976556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 120410416455883) (lf 1035951068054077536) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 7231889363602151653384) (lf 69826438324271) (lf 69826438324271)) (node (lf 119856096297004) (lf 7305793449980110340134) (lf 119856096297004) (lf 119856096297004)))) (node (node (node (lf 10000343173) (lf 1117009264881107028) (lf 10000343173) (lf 10000343173)) (node (lf 164929764360204) (lf 954863185017077814) (lf 164929764360204) (lf 164929764360204)) (node (lf 103367511432038939215151174) (lf 1130504671606538262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 7969741114352389636108) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 136348502573176) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 112158642372680) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 1130522264866586662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359035) (lf 891794097059708948) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 1035913684658733084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 666607513789169672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 855785088431357984) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 8633913994989921583156) (lf 15235063971) (lf 15235063971)) (node (lf 13758980293) (lf 1130488177992351752) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651)) (node (lf 1035926879670681652) (lf 7453367404769078444074) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 1008906380545622070) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 1130504671874973722) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 891789699415851020) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 1117012562409111624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001999) (lf 1130512370469748792) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260743) (lf 7453232285785140805654) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 1053944574500093996) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 8486511197877514797142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 675614717875765256) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424633) (lf 7010591500505180471332) (lf 3424633) (lf 3424633))) (node (node (lf 125356406513826) (lf 9150539922645040398388) (lf 125356406513826) (lf 125356406513826)) (node (lf 1695947) (lf 134699302060040) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495)) (node (lf 1053942377423388726) (lf 909828286778523704) (lf 1053942377423388726) (lf 1053942377423388726))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745351691) (lf 972888577166475338) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 1026919679543509044) (lf 7046897703) (lf 7046897703)) (node (lf 14698602707) (lf 1130525561656688652) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 6789095450437302304780) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81000833945388945089052676) (lf 1117015860944044039) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 8634031091878768312378) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987498056) (lf 16442523680) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522845) (lf 765693303332274196) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145171) (lf 1053928081825792028) (lf 118209782145171) (lf 118209782145171)) (node (lf 1556664) (lf 963882478899740748) (lf 1556664) (lf 1556664)) (node (lf 53332690018337) (lf 1130514570432561222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 8191093043734633545754) (lf 3539285) (lf 3539285))) (node (node (lf 2080595991) (lf 117656200593452) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8634112174264247173210) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 6272640657369000624136) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1008892084880637963) (lf 7305676356389798494246) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1089541) (lf 1117004866834595916) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 981884780365283382) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330671253) (lf 1130514567077117972) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 6789140486433576091660) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1026922978078392378) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 134701181108260) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506477) (lf 765693307493105684) (lf 3506477) (lf 3506477))) (node (node (lf 972878684649324680) (lf 8634058096983858167836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55530236715075) (lf 1117004866230616140) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 138003608354910) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 909811794104107034) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884652048) (lf 136347898544172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314800843) (lf 8634112179761805312100) (lf 129207314800843) (lf 129207314800843)) (node (lf 974931) (lf 765686710825992200) (lf 974931) (lf 974931)) (node (lf 136347495268363) (lf 7969885243834116915238) (lf 136347495268363) (lf 136347495268363)))) (node (node (node (lf 11074117765) (lf 116556688949259) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 9150548930943806783542) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 1103490770423824406) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 819740897712635932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1053958868151468104) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 137999850209318) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 999880488116797460) (lf 3506491) (lf 3506491))) (node (node (lf 120407194837147) (lf 98960878764076) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276964839618) (lf 8634112170965712289876) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 134155788370084) (lf 7305577260705321746440) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260783) (lf 909831583300042784) (lf 3260783) (lf 3260783))) (node (node (lf 12013887651) (lf 963869282075738164) (lf 12013887651) (lf 12013887651)) (node (lf 14832738501) (lf 1130494775062216712) (lf 14832738501) (lf 14832738501)) (node (lf 2056403) (lf 7453376393276635529224) (lf 2056403) (lf 2056403)) (node (lf 98965107228724) (lf 909820590197129258) (lf 98965107228724) (lf 98965107228724)))) (node (node (node (lf 4899086345) (lf 1035947767908483083) (lf 4899086345) (lf 4899086345)) (node (lf 1482805) (lf 9150620988537844842550) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1130512368456482842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178773) (lf 972854492306014220) (lf 3178773) (lf 3178773))) (node (node (lf 12147925125) (lf 7527091322972686172188) (lf 12147925125) (lf 12147925125)) (node (lf 9224227823600260169882) (lf 1053965465221333064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105784551419033653416149022) (lf 138001058168888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457353) (lf 828744801788035094) (lf 3457353) (lf 3457353))) (node (node (lf 1279038238836817932) (lf 117653516124204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035941177349128326) (lf 9150611998930776129622) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108012517094375590) (lf 6272586614173472079880) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3187075) (lf 8191183121224739258404) (lf 3187075) (lf 3187075))) (node (node (lf 125356406513796) (lf 8634040095779488186420) (lf 125356406513796) (lf 125356406513796)) (node (lf 14966972619) (lf 1130484879725854732) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 6124985642184786214924) (lf 8523800663) (lf 8523800663)) (node (lf 100064618856502) (lf 8191237178713918963774) (lf 100064618856502) (lf 100064618856502))))) (node (node (node (node (lf 1335429) (lf 136348502523976) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 9150639001836842729524) (lf 7046733833) (lf 7046733833)) (node (lf 14698569875) (lf 1103466581033435156) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 7453178237092054122508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 112159649513604) (lf 123154363039840) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 9150548933142830039098) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 1103475378200330276) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277089) (lf 972858889278324756) (lf 3277089) (lf 3277089))) (node (node (lf 12416376981) (lf 9150503880653881835548) (lf 12416376981) (lf 12416376981)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 134703462809670) (lf 15101321433) (lf 15101321433)) (node (lf 3227993) (lf 7305658335394219212826) (lf 3227993) (lf 3227993))) (node (node (lf 6375596055) (lf 119855223881772) (lf 6375596055) (lf 6375596055)) (node (lf 58829040083011) (lf 1053962168028708954) (lf 58829040083011) (lf 58829040083011)) (node (lf 137454725906634) (lf 7305658325498614562824) (lf 137454725906634) (lf 137454725906634)) (node (lf 1035913683047514123) (lf 7231952430489609371686) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 4630585349) (lf 963886877550231636) (lf 4630585349) (lf 4630585349)) (node (lf 128654337392778) (lf 100064014434358) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002017000365523092) (lf 137998642249748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 211114689232992) (lf 7969732107153134878732) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 1543675923) (lf 126453166358630) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9150639005135377612858) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1130504672680280102) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 7969822183543728963604) (lf 3424565) (lf 3424565))) (node (node (lf 32437673631771) (lf 8486511165991677591580) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 891802890870751264) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 8043600170231632674868) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 1117018060370149476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 7969822176946659196936) (lf 679987) (lf 679987)) (node (lf 9329164332) (lf 909818391173873702) (lf 9329164332) (lf 9329164332)))) (node (node (node (lf 13221798021) (lf 1008923970718318603) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8486484158687564480566) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 134700241584150) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 8191183108030599725068) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 1026906483658686492) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039993) (lf 1008923970718318664) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 1130511270018580522) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 7453178242589612261398) (lf 3277119) (lf 3277119))) (node (node (lf 120409073868947) (lf 1026919677798285356) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 1053958869493825620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359091) (lf 6789149506826970382372) (lf 3359091) (lf 3359091))) (node (node (lf 6778298403) (lf 98964502806580) (lf 6778298403) (lf 6778298403)) (node (lf 990904631520952460) (lf 1103489669972656136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 891787500392595464) (lf 1728691) (lf 1728691)) (node (lf 837769595577647158) (lf 7305793459875714990136) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 106507) (lf 1117012563415990362) (lf 106507) (lf 106507)) (node (lf 11363446580124630417428) (lf 1116992771602710582) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348821) (lf 137999044952090) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 675621314945531924) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 8633895967397272535068) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1117018059967332424) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 1103492972131467326) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244363) (lf 738675003700281370) (lf 3244363) (lf 3244363))) (node (node (lf 121506572230797) (lf 136347495497772) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 1035945570495938646) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 7969687068957837836296) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178881) (lf 7969876235535350530084) (lf 3178881) (lf 3178881))) (node (node (lf 6912663591) (lf 8412697181293080428596) (lf 6912663591) (lf 6912663591)) (node (lf 1843405) (lf 137998104789004) (lf 1843405) (lf 1843405)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575)) (node (lf 963872580610506763) (lf 891820485338775620) (lf 963872580610506763) (lf 963872580610506763)))))) (node (node (node (node (node (lf 548869) (lf 1116994971498381370) (lf 107759522349124) (lf 548869)) (node (lf 1035927981061849222) (lf 8412724202890844700724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933443) (lf 1130504670935449612) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 666609717644263436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 119856096591962) (lf 1269899) (lf 1269899)) (node (lf 1098979476296319140) (lf 1035930175722291258) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 138001057775648) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 6789095454835348815892) (lf 3195163) (lf 3195163))) (node (node (lf 10256777031044682629126) (lf 9150422815860589019164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96114251522628260181950494) (lf 128651317035080) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8265145767599913156766) (lf 138001460871230) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490125) (lf 891797393312579610) (lf 3490125) (lf 3490125))) (node (node (lf 990878240020267148) (lf 1008922871206674476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 8486511200076538052698) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 909801896485847048) (lf 66527500738633) (lf 66527500738633)) (node (lf 837755301926486044) (lf 8191264186018032074788) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1204363) (lf 9329164360) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 8264979114614571089974) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531270608053633044) (lf 1130494775867523092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 828739301008474124) (lf 2056379) (lf 2056379))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 981886981804605498) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 1103489671851704356) (lf 16711885013) (lf 16711885013)) (node (lf 3522857) (lf 6789149498030877360148) (lf 3522857) (lf 3522857))) (node (node (lf 12416360585) (lf 954848891365916700) (lf 12416360585) (lf 12416360585)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 138002266177610) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 7010591495007622332442) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 1053967664244621356) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 1026943868799320160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 747672312316477448) (lf 61030076833871) (lf 61030076833871)) (node (lf 85770967695388) (lf 828753597881057318) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 4630683653) (lf 1026937272333533268) (lf 4630683653) (lf 4630683653)) (node (lf 164929764409380) (lf 8265096208204882935862) (lf 164929764409380) (lf 164929764409380)) (node (lf 48934106488855) (lf 1130493676490096662) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7231871351402665394188) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 128651921178730) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 1026932871938015304) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675210) (lf 1103492970520854566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408183) (lf 882786897804951572) (lf 3408183) (lf 3408183))) (node (node (lf 50031738740763) (lf 1026906485403975708) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 8412724220483030745172) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 7453115184498247565320) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457383) (lf 909818389160312864) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 9150404814656219037748) (lf 11208532131) (lf 11208532131)) (node (lf 182524098199564) (lf 1130480481410842632) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 855758703373565960) (lf 2007251) (lf 2007251)) (node (lf 1008905281906409524) (lf 7453313361573549899818) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 581639) (lf 117656804900950) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 8486511180285328752694) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 1130493676758532122) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 882782499758440460) (lf 3260685) (lf 3260685))) (node (node (lf 14295408787) (lf 8264952078723155656732) (lf 14295408787) (lf 14295408787)) (node (lf 1414162721943142426) (lf 117656200593480) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 138000118644778) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 8191093041535610290198) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539877081226) (lf 1053942375476805676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98530627489893313900199942) (lf 9150566962934502342742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 7305586267904576503816) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 6789167521225479897124) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436579) (lf 7896161325630509187124) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 1103500665089097736) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 972852293282758664) (lf 2007221) (lf 2007221)) (node (lf 1008906381418037302) (lf 8191246182614638837816) (lf 1008906381418037302) (lf 1008906381418037302))))) (node (node (node (node (lf 286739) (lf 117656804573256) (lf 972886378143219782) (lf 286739)) (node (lf 2617548809) (lf 1008905281033994292) (lf 2617548809) (lf 2617548809)) (node (lf 14698586323) (lf 1130512367516958732) (lf 14698586323) (lf 14698586323)) (node (lf 8121147481) (lf 6051225687487578062860) (lf 8121147481) (lf 8121147481))) (node (node (lf 24740152582149) (lf 1035951066443415563) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 8633995063081749282874) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 134703730999328) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 693635713857699860) (lf 3440925) (lf 3440925))) (node (node (lf 12282224791) (lf 981870486714122268) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 9150539935839179931724) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 1130525565414785092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424597) (lf 6272631660065350516762) (lf 3424597) (lf 3424597))) (node (node (lf 2214846487) (lf 1008923970718318636) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 8486529214475047567450) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 7305649318299359805448) (lf 1925227) (lf 1925227)) (node (lf 963856087935844363) (lf 999889284209819684) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 1597587) (lf 1008918473160097803) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 837769594705231926) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510599237829) (lf 1130507970007253012) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523735135) (lf 972854491231813644) (lf 8523735135) (lf 8523735135))) (node (node (lf 1695879) (lf 125353654730852) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 1008908579568877626) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 6789167512429386874900) (lf 3309867) (lf 3309867))) (node (node (lf 101165137297544) (lf 963856090620674076) (lf 101165137297544) (lf 101165137297544)) (node (lf 15235375299) (lf 1035940072937799756) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 138003205701720) (lf 15504023779) (lf 15504023779)) (node (lf 3211615) (lf 828747000811290650) (lf 3211615) (lf 3211615))) (node (node (lf 53328528777233) (lf 126452293746732) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206509478091) (lf 9150639026026098540640) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438291535) (lf 7305676339897124077576) (lf 69826438291535) (lf 69826438291535)) (node (lf 125353654517804) (lf 8191237165519779430438) (lf 125353654517804) (lf 125353654517804)))) (node (node (node (lf 11074084997) (lf 1117009263874179083) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 8043744286519220420662) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1130507970141470742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 8191102043237306908684) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 136347898544139) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 963886874261880904) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 1103503965637296166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897477251082) (lf 9150638988642703196188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289221) (lf 1008922873220038740) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 6124985639985762959368) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457387) (lf 891813885987192864) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 9150422829054728552500) (lf 11476983971) (lf 11476983971)) (node (lf 14832738507) (lf 137997836353544) (lf 14832738507) (lf 14832738507)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635)) (node (lf 1116991672695062580) (lf 882798992432857130) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 9150611981338590085174) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1130507970409906202) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 7969903243938975268876) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 810733703289798684) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 119855223881800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 1130514569493037112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293511) (lf 747680008495218710) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1116994970222805036) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 8634085150467459645526) (lf 127008023044291) (lf 127008023044291)) (node (lf 135255434215622) (lf 693629111553441800) (lf 135255434215622) (lf 135255434215622)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251))) (node (node (lf 125355399856260) (lf 954862085505450036) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695943) (lf 137997836943368) (lf 1695943) (lf 1695943)) (node (lf 8121147479) (lf 5682263784414951669772) (lf 8121147479) (lf 8121147479)) (node (lf 1053942377691824182) (lf 972878681561825336) (lf 1053942377691824182) (lf 1053942377691824182))))) (node (node (node (node (lf 1106053) (lf 125353386082376) (lf 999910174930747466) (lf 1106053)) (node (lf 7046750217) (lf 8634112153373526245428) (lf 7046750217) (lf 7046750217)) (node (lf 14430134467) (lf 134699570495500) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543862660726840) (lf 7010456379322219577356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 112710479093893) (lf 1117015861950873696) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680295) (lf 9150539925943575281722) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 16845176864) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178785) (lf 828743699054985236) (lf 3178785) (lf 3178785))) (node (node (lf 118209782210711) (lf 1116978477548503068) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1103500669249847366) (lf 6510338081) (lf 6510338081)) (node (lf 3359063) (lf 6272640667264605274138) (lf 3359063) (lf 3359063))) (node (node (lf 4228112411) (lf 1008926169741606956) (lf 4228112411) (lf 4228112411)) (node (lf 50033081294923) (lf 9150621008329054142554) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 6789149491433807593480) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008892087766876188) (lf 7453250308979743342630) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1008906378532159542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406084) (lf 1103503964429336596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040505) (lf 7231862344203410636812) (lf 1040505) (lf 1040505))) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 8634112156672061128762) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 137999716040740) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7231952420594004721684) (lf 3522861) (lf 3522861))) (node (node (lf 118759605059720) (lf 9150566931048665137180) (lf 118759605059720) (lf 118759605059720)) (node (lf 46734412128323) (lf 8265105231896812109908) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 16442572904) (lf 15772475619) (lf 15772475619)) (node (lf 3375461) (lf 972862188887408666) (lf 3375461) (lf 3375461))) (node (node (lf 1297089471455674384) (lf 819754093060210740) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8043708269824413548682) (lf 9150621013826612281444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 7231952413996934955016) (lf 974899) (lf 974899)) (node (lf 136348770959404) (lf 8191246172719034187814) (lf 136348770959404) (lf 136348770959404)))) (node (node (node (lf 13221601413) (lf 116557561708628) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 963870384271835190) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1130512368188047382) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 963856087935975452) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 1117009263874179144) (lf 1515701) (lf 1515701)) (node (lf 14832853149) (lf 137999850258470) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 81371243282452) (lf 3522875) (lf 3522875))) (node (node (lf 102814874558611) (lf 918833285130780716) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099004218327990436) (lf 7453151213295266594824) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 107759119400992) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 1008905279020531764) (lf 15235113123) (lf 15235113123)) (node (lf 13758931085) (lf 1130496974085505032) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 7969885227341442498568) (lf 2056371) (lf 2056371)) (node (lf 98964502642699) (lf 8191327239711350259754) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 9740205138888510980100) (lf 1035947770391609434) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 1035927978309894198) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1130514567479771162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195157) (lf 76973196771340) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 8043600157037493141532) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1117015860944044104) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 138001058218040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490121) (lf 882787997316579350) (lf 3490121) (lf 3490121))) (node (node (lf 1279039888305586188) (lf 123151745351724) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035945575395639430) (lf 1026938371241181270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135255433986214) (lf 7010456377123196321800) (lf 135255433986214) (lf 135255433986214)) (node (lf 3219847) (lf 828752498369429540) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 9150548929844295155764) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1130485979237498892) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 6272559594774731063308) (lf 8523800631) (lf 8523800631)) (node (lf 100064887291958) (lf 909831585313407038) (lf 100064887291958) (lf 100064887291958))))) (node (node (node (node (lf 1597573) (lf 136347495497739) (lf 1597573) (lf 1597573)) (node (lf 7046897673) (lf 1053941277307781172) (lf 7046897673) (lf 7046897673)) (node (lf 1744981) (lf 1130488178797658132) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7969687071156861091852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 112160656171146) (lf 123153758814219) (lf 112160656171146) (lf 112160656171146)) (node (lf 93696104730989123407855638) (lf 963872583295090746) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1130496975964553252) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 81371242692628) (lf 3227943) (lf 3227943))) (node (node (lf 14563860629) (lf 918820094346887196) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 8634085144969901506636) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 138001997692998) (lf 15101305049) (lf 15101305049)) (node (lf 3277145) (lf 7453232287984164061210) (lf 3277145) (lf 3277145))) (node (node (lf 6375858207) (lf 1026943867054456876) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1117012562812010586) (lf 58829979623499) (lf 58829979623499)) (node (lf 137454725906602) (lf 7453232278088559411208) (lf 137454725906602) (lf 137454725906602)) (node (lf 1053928084040663068) (lf 7305739406784581795878) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1409392645) (lf 963886874261880843) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099466) (lf 8265060179407863906358) (lf 128655344099466) (lf 128655344099466)) (node (lf 9003002018649834291348) (lf 137998642298900) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1117021359509012586) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1053944575842664506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 828743702276407316) (lf 3473717) (lf 3473717))) (node (node (lf 50029859676187) (lf 8634085118581622439964) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 630578716770140168) (lf 15772442787) (lf 15772442787)) (node (lf 3506533) (lf 909817289648668704) (lf 3506533) (lf 3506533))) (node (node (lf 2885984291) (lf 8264961099116549947444) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 9150639029324633423974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 8191183105831576469512) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 98960878764043) (lf 909818391576526886) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 1105927) (lf 1008923973604081750) (lf 1105927) (lf 1105927)) (node (lf 3959857203) (lf 8634058111277509328950) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 137998776467478) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 828739304229896204) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 1053928081825562652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1026938369496236104) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1130512369530224682) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 909809593067241494) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 1053941275965161516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026937276964839556) (lf 1117009264277127252) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616103) (lf 6124994647185017716744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859))) (node (node (lf 3557138469) (lf 8265060178308352278580) (lf 3557138469) (lf 3557138469)) (node (lf 1695823) (lf 1130511267736879112) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7969903241739952013320) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 954863185889493046) (lf 7969876246530466807864) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 1387137825643986964) (lf 918836583665827898) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 134701180551200) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 693635708623208468) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 9150404801462079504412) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732412989545260630046) (lf 125352782102600) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162911) (lf 1130514569895690302) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260747) (lf 747682203089240090) (lf 3260747) (lf 3260747))) (node (node (lf 121506572181645) (lf 8456306732) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 9150639020528540401750) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 693629116385280008) (lf 7047274597) (lf 7047274597)) (node (lf 85771235328007) (lf 8191237164420267802660) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 88859811120685952352403462) (lf 8486484157588052852788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15034073292) (lf 1103472078054785036) (lf 15034073292) (lf 15034073292)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791)) (node (lf 981886982677020730) (lf 909834883848290372) (lf 981886982677020730) (lf 981886982677020730)))))) (node (node (node (node (node (lf 155655) (lf 102263037575179) (lf 909835983359918150) (lf 155655)) (node (lf 126456052375686) (lf 8486511179185817124916) (lf 126456052375686) (lf 126456052375686)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 666609718046916620) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400971) (lf 1026943869403299936) (lf 1400971) (lf 1400971)) (node (lf 1098979476296319124) (lf 1116994970222919738) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332425) (lf 138001460477984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 837755301054070812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325111) (lf 136347898544200) (lf 12819325111) (lf 12819325111)) (node (lf 1008928926708973726) (lf 1103490773510832196) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3539277) (lf 909811792090497050) (lf 3539277) (lf 3539277))) (node (node (lf 120956816359564) (lf 1117009263874179116) (lf 120956816359564) (lf 120956816359564)) (node (lf 57730333745221) (lf 8634085152666482901082) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 6125057697579801018376) (lf 8121032805) (lf 8121032805)) (node (lf 85771235688476) (lf 909817291662245924) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 1335435) (lf 954875280248963148) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 8486340043499488362550) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522401300) (lf 1130496974890811412) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 855760899175350284) (lf 2056413) (lf 2056413))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 8486511182484352008250) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 7305658332095684329492) (lf 3195179) (lf 3195179))) (node (node (lf 14563844233) (lf 8043744272225569259548) (lf 14563844233) (lf 14563844233)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130525566756962392) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 7231952423892539605018) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 1117018059967332396) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385855918090) (lf 8634112177562782056544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 6789167505832317108232) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770362912779) (lf 828753598283710502) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 4630814725) (lf 1035944469373550603) (lf 4630814725) (lf 4630814725)) (node (lf 1351104630041640972) (lf 8634031089679745056822) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 65427317907527) (lf 1130494776001740822) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 7305658327697637818380) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 128651317035019) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 1035940071326974024) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1130514568285077542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424567) (lf 7969885233938512265236) (lf 3424567) (lf 3424567))) (node (node (lf 50031738707987) (lf 8634112140179386712092) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311491) (lf 8486511196778003169364) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 5534689829625983565832) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539303) (lf 91266444738592) (lf 3539303) (lf 3539303))) (node (node (lf 11476967587) (lf 819754096684089396) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 1103464381204840456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 7305793433487435923464) (lf 2007219) (lf 2007219)) (node (lf 1026919680415924276) (lf 828755796904312874) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1122439) (lf 117657073336406) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 8634085132875273601078) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130494776270176282) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626131) (lf 8412526031313100505116) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 1008926169741606984) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 138000118693930) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211591) (lf 6789149499130388987926) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 1116992771199516716) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 981902374967394390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 7453160220494521352200) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375481) (lf 7010528450110397169700) (lf 3375481) (lf 3375481))) (node (node (lf 125906229436549) (lf 8043735278220454035508) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1130522262853320712) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 999873891047030792) (lf 2023543) (lf 2023543)) (node (lf 1026920779927552054) (lf 891813888269008952) (lf 1026920779927552054) (lf 1026920779927552054))))) (node (node (node (node (lf 548883) (lf 119856096297032) (lf 999907975907491910) (lf 548883)) (node (lf 7046750245) (lf 8634103146174271488052) (lf 7046750245) (lf 7046750245)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 6125012663782550487052) (lf 8121032793) (lf 8121032793))) (node (node (lf 42334217805837) (lf 1053965465221333003) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930791) (lf 9150503897146556252218) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438565960) (lf 138002265882656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3473693) (lf 738671705165398036) (lf 3473693) (lf 3473693))) (node (node (lf 14429708439) (lf 1008892084880998428) (lf 14429708439) (lf 14429708439)) (node (lf 105015844192414) (lf 954875279644983372) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843297) (lf 134703328591940) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 6789140494130157486106) (lf 3473749) (lf 3473749))) (node (node (lf 4228128799) (lf 1053959967663112236) (lf 4228128799) (lf 4228128799)) (node (lf 12101532535098123534404) (lf 9150612001129799385178) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61030076604459) (lf 8191093033839028895752) (lf 61030076604459) (lf 61030076604459)) (node (lf 981870489734168604) (lf 90167336304676) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 1597603) (lf 1026932874287022156) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 954863182198407222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237781) (lf 1103490770289606676) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735103) (lf 6125057699778824273932) (lf 8523735103) (lf 8523735103))) (node (node (lf 1695903) (lf 1053968765970890854) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 8486529196882861523002) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 1103503965503078436) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440941) (lf 7453250299084138692628) (lf 3440941) (lf 3440941))) (node (node (lf 118757323341960) (lf 8265123215508996046876) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 9150639015030982262860) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 134705073422430) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 7453340374375221149722) (lf 3277151) (lf 3277151))) (node (node (lf 1297054836638056464) (lf 1117021358502264876) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 129206375243971) (lf 1053965466563592288) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 7453250292487068925960) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 126453166161964) (lf 882796793409601574) (lf 126453166161964) (lf 126453166161964)))) (node (node (node (lf 13221568645) (lf 1117009265149542484) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 8265105215404137693238) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1103489670912180246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 747674510937079820) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 136348771008632) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 1008922871206674504) (lf 1515703) (lf 1515703)) (node (lf 15101305051) (lf 1130525563401519142) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 8191327227616722354196) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897410068490) (lf 1053928083168247836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 6789068426640514777096) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506539) (lf 909828284765110304) (lf 3506539) (lf 3506539))) (node (node (lf 12013854883) (lf 837768495193604148) (lf 12013854883) (lf 12013854883)) (node (lf 13758980237) (lf 1103472077786349576) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603)) (node (lf 1116991671687872523) (lf 891806191687614506) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 1122313) (lf 1026940571136852058) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 1026920779055136822) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1130511268944838682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 909804097522712588) (lf 3260687) (lf 3260687))) (node (node (lf 12147990677) (lf 6863008536317934354460) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998013082) (lf 1026943867054456904) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909938767) (lf 1130525564609478712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342663) (lf 7453250300183650320406) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 102263037575212) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (node (lf 135255434215590) (lf 6051225685288554807304) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473785) (lf 7305739405685070168100) (lf 3473785) (lf 3473785))) (node (node (lf 1026919682161262724) (lf 8043744285419708792884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1827023) (lf 137997836992520) (lf 1827023) (lf 1827023)) (node (lf 8121147447) (lf 666609712812425228) (lf 8121147447) (lf 8121147447)) (node (lf 1116992772206690358) (lf 999900279326097464) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 1138821) (lf 126450682888203) (lf 999917871512141912) (lf 1138821)) (node (lf 3825508361) (lf 9150620987438333214772) (lf 3825508361) (lf 3825508361)) (node (lf 14430134419) (lf 137998105427980) (lf 14430134419) (lf 14430134419)) (node (lf 136905775325369) (lf 7231817308207136849932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771370446980) (lf 1117015860944044043) (lf 85771370446980) (lf 85771370446980)) (node (lf 34638307581975) (lf 954865384040333370) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 16845226016) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 855765297221861396) (lf 3211553) (lf 3211553))) (node (node (lf 7896026205551422750854) (lf 85770363273244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 9150566957436944203852) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1130522267014070342) (lf 6510288929) (lf 6510288929)) (node (lf 3424599) (lf 6789149501329412243482) (lf 3424599) (lf 3424599))) (node (node (lf 6375596059) (lf 1053962166686400556) (lf 6375596059) (lf 6375596059)) (node (lf 58829174317131) (lf 1035947769519194202) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164155175485482) (lf 7010510420318724866056) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1026906486007955484) (lf 765703203097755686) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1409359877) (lf 112159246762060) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 1026920777310076982) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002018649834406036) (lf 1130525562193559572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040481) (lf 7305649320498383061004) (lf 1040481) (lf 1040481))) (node (node (lf 2214731785) (lf 126452897923174) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 9150620990736868098106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 1130496976098770982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 7305739396888977145876) (lf 3375413) (lf 3375413))) (node (node (lf 118759605043336) (lf 981870489130188828) (lf 118759605043336) (lf 118759605043336)) (node (lf 46734412161093) (lf 8412679184486756958292) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 16845226088) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 765702099425329184) (lf 3391845) (lf 3391845))) (node (node (lf 1297089471455658000) (lf 7822239241346715402292) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8634004080183119200394) (lf 9150639028225121796196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 7305739390291907379208) (lf 811091) (lf 811091)) (node (lf 9060728876) (lf 891803992664358950) (lf 9060728876) (lf 9060728876)))) (node (node (node (lf 11074183301) (lf 981902375571374166) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 8265123229802647207990) (lf 7449600047) (lf 7449600047)) (node (lf 135804653084887) (lf 1130514567211335702) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 7010591487311040937996) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 981870486713892892) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 116556688949320) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 1130504672948715562) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 693636808134836246) (lf 3162431) (lf 3162431))) (node (node (lf 120409073885339) (lf 981883680853491756) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878448541828) (lf 1035944470984310868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134155788124324) (lf 7969660047360073564168) (lf 134155788124324) (lf 134155788124324)) (node (lf 3309935) (lf 118754235842592) (lf 3309935) (lf 3309935))) (node (node (lf 8338730055520019054755) (lf 1026919677798449204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738445) (lf 1130504670667014152) (lf 14832738445) (lf 14832738445)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795)) (node (lf 98965375664180) (lf 972870984980430890) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 9195012228) (lf 1053962166686400519) (lf 9195012228) (lf 9195012228)) (node (lf 1387139475112869924) (lf 9150639002936354357302) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798001593970114710) (lf 1130525562596212762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 5682272796012252938260) (lf 3227925) (lf 3227925))) (node (node (lf 14295670933) (lf 8264961085922410414108) (lf 14295670933) (lf 14295670933)) (node (lf 34638576148527) (lf 123153758814280) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658223678075989245982) (lf 1130511271360757822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162443) (lf 8191246163922941165590) (lf 3162443) (lf 3162443))) (node (node (lf 86322065875085) (lf 125351037042732) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442438) (lf 8634112172065223917654) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108012517094375590) (lf 7305604282303086018568) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 7453340379872779288612) (lf 3416479) (lf 3416479))) (node (node (lf 3691307043) (lf 963869284760207412) (lf 3691307043) (lf 3691307043)) (node (lf 1695949) (lf 1103466580496564236) (lf 1695949) (lf 1695949)) (node (lf 7986798679) (lf 6789068428839538032652) (lf 7986798679) (lf 7986798679)) (node (lf 102259413696523) (lf 7969885260326791331908) (lf 102259413696523) (lf 102259413696523))))) (node (node (node (node (lf 1204359) (lf 136348770959432) (lf 1204359) (lf 1204359)) (node (lf 1333122668064718884) (lf 1116991672091082804) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 48933972254741) (lf 137998641659924) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 738667307118886924) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 253969) (lf 123154631475296) (lf 253969) (lf 253969)) (node (lf 93696104703966975552176150) (lf 8486484160886587736122) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885015) (lf 1103483074781839396) (lf 16711885015) (lf 16711885015)) (node (lf 3260711) (lf 6789140490831622602772) (lf 3260711) (lf 3260711))) (node (node (lf 12416376969) (lf 8265096193911231774748) (lf 12416376969) (lf 12416376969)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 138001997742150) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342681) (lf 747682207921127450) (lf 3342681) (lf 3342681))) (node (node (lf 10671579287) (lf 1053965465221333036) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 8486529217773582450784) (lf 58829979639883) (lf 58829979639883)) (node (lf 137454725709994) (lf 7969741112153366380552) (lf 137454725709994) (lf 137454725709994)) (node (lf 1116978478555529244) (lf 7453313359374526644262) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483134469) (lf 963886877818667092) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 9150503894947532996662) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1130488178931875862) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1117021358502264843) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1116994970625966138) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 1130511269750145062) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 7453340371076686266388) (lf 3506485) (lf 3506485))) (node (node (lf 32437539397651) (lf 9150593952646429409308) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412128261) (lf 8265123246295321624660) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 765703198936973344) (lf 3539301) (lf 3539301))) (node (node (lf 2886000675) (lf 8412535051706494795828) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 1117019159881777254) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 828737105206640648) (lf 2023669) (lf 2023669)) (node (lf 954862082686615563) (lf 972868785957175334) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 73735) (lf 1035945568885194763) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 9150566945342316298294) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 137998776516630) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 7453340366678639755276) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046450943836164) (lf 1116978477548273692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 1035945568885194824) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 82470351667222) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 1116991671687872556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6272568599774962565128) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424627) (lf 7453232293481722200100) (lf 3424627) (lf 3424627))) (node (node (lf 6778363941) (lf 8633995059783214399540) (lf 6778363941) (lf 6778363941)) (node (lf 5302214727) (lf 1103490769484300296) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 8191264170624869285896) (lf 2040053) (lf 2040053)) (node (lf 981884783653765174) (lf 8191237175415384080440) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 1387139475112755220) (lf 963872580610621498) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882133) (lf 137999715434528) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 6051225691885624573972) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957683957892) (lf 819740902544556060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719070832541726) (lf 1117019159478976584) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 122610245099727) (lf 1130522266477199422) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375437) (lf 765696601867157530) (lf 3375437) (lf 3375437))) (node (node (lf 86321998758028) (lf 1008918473160097836) (lf 86321998758028) (lf 86321998758028)) (node (lf 40136939708425) (lf 1053959969005453398) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 765686706262507528) (lf 66527500755017) (lf 66527500755017)) (node (lf 85770966892555) (lf 882795693897973796) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 127005875298467) (lf 8634058110177997701172) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775)) (node (lf 1035930178205564986) (lf 8191327254005001420868) (lf 1035930178205564986) (lf 1035930178205564986)))))))
set_option maxRecDepth 524288 in
private def p35468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a68ec55d0ac23472896ccf518cd44ae057830ea25315845bbc44916ed449e3118621011241641dc83cf181944960c6819318c51ae635c8276a247331c2b08d12a2431dd4330511f8c4618846338c750ac24164639511d8c6a2aea88dc547219716f48658734a23318b45cd511780a6025a88ac7750d4d43f61fa90fca227062c0b580a5012619a43b9865ea223020c0248096a21f189c86941858c4e01240258184a17f0fac85f510d87c60f9c689510b8cda0292884c7650dd1441e0318065198544160dc8240a17f020c3118621217d440e18d844906d543f631190fca203426c87fc02b048143f6233850ca1f7163c18d84ad075107ce04281f2a1f3416468c50f7817202fc67a8c68a1eb013481c464b817e192a879c061020543c604483eb016143be87580a48c97192c05250ed8eca19f2875c67d0eca19b2325c64b0cdd43a61f6856ca1cf439c63b819b187d439e0c9819718b1439603e807f18d1438e3b98678a14b018485250bd814a42f432a50e180d60a941004d118eaa1a22023c1bd00fe0f541e78d111a4a011c18c8012a1bf012481c464b8c9619fc08150dd84020a3408150d58326040a867c7750d09430633086438c861a5c0d748d58ee61b923c2c7750cd518fe46a90c719ce01fc64b90c10f0a029c0d481a5034234cc62f8c7b217230f405f863f016a02dc60b8bef0092026c1df83cf07aa349468884ad0632052c1d186890eaa1bf231fc0bf00c201fc31286230c42191c0528225044e2af40a48aa10d0613a431f909d8d2a06c2323c0bf00c2191a3c2cc97219e431c67388d50f0a0c44864909d055a33541268063192e4304861807f21aa436a3c2c6270c4a1884041808503061e741148784a1b702c41ee90d9835e435e05290bd0d29435684e8c970c4e02d405b8c1717de020c02481f3012e434e08c8180a13b0c44864828d192e43048618c5f00c2427408186790c7e1a5486781af016a02dc60b8bef21a3012403b50cf82ce433461e8c7aa19b18943118161810a058261ecc3d02d6020c60b50c98c4a0c3a861c5d50b9201a403582b92161429605f80a50c8f19a4335866d0c7e190c32386950d0a19f40d8814b09ca041267ac1a12135262e33c87730ca9235e34b86758eea19d246ac311214a33d446a81eb196a086469b48d599ea235485286250baa17242e08285050e015c0f681c519aa0c3c15c821102322fba46ac8d711aa432246bc6230f56430c31085d30b9206a40d281a11a66317c63d80bf11ae349482c8d1f08ee11244c550cb8ef21d6a864c6230c42174c2e481a9034a06846998c5f18f612b469290591a3e11dc2248992a18f189431090c5810e08f285fc3cf0771427605c80bf2139412604490488c9f193c35048d58c4e188c31085d30b92029c05781a9034a06846998c7b192e13c42568c3d1a4a41641dc847711aa0f3c0c141f38c4a188c85f41eb83d6006c0f950c3992e43060c486250c46062c0c68c7b18be429e04290bea14b429485890a6a17f03240b250bd8ee619a246bcc7b192e30f485c807d0c4e188c25688d70296060c0c0868900a2026c32583bf0dfa0e8c18c83d51a2130f60b3816902d630f460b90bb80a2025a85cc6230c420f941f090b79a3e416469250b18c4a02ac18750a7a14a429c5f790b1062233d285ad0ad196942ce24e8470a163085c1088cb519aa42be03590ad838a0802852d0a50b921704169861aa15701ac0e28202a14f01dc2e885c1009a013c2aa50a5a14a429c854c63512f9429e2c58d36a14b17442e085530aa2016c69b85c912f640e42c18bef135608742b782a519e9428e00e90a1805e07a284fc04f2071427663d909b8c4a188c364c08502c9194632886c8a107420c36541d1839e07442ee509982220ae284bc0d5025d42563b490938eee1ae2847c5e5211d42462fb83630895423e1308286a11b18042ef82d10c39422e8268030a11303bc84446c38ef21b0a844c5df04c60b64143508781e20602842c5e30816126426f80f1086d420e3bc86b6a103178c13180f7050d41fe2018422a0fb134c315475f8ebe16f283dc68d0e1b1db438647218e421de434546538ca61c84257507989620b8c83bc7290e661b4a83ac70920e71de439046198bbe1862838c5bd0e4a1db43af506f88961c2438ac7790e2941b631282ed05de09bc11d46bb8eda1aea835c635135141a620484b0a0cf17442e1902aa0cb11f4831c4010841418600c802d06a9417e0e481c705e14176178905b810e071c11d40d388ce117c0695041864a410282cc08907e20c941de42f18c4a0bc236bc7730dad415e03683730c060dc282ac6eb20a71d5433f505184c60a12827c0a9015a00c2826c1c903961772237c60308de01b41f88372a09701b41f88370a0930fcc1de50478bfe140a822c5cb0bae11c230fc5df0c3d410e31086251579410604483f1076911d623a85cd08dd40fe28c862aa07b2f8c2568be8a06b022418f9034a0770fb4283c06d063a0dca281c507015e140a81cc06700ed40de03383ed06e540d61e583eb076940ce1f68370a063105420b85db0b8a0a14817c1e703ca00c2816c5d30b8a40ae270862aa053073411c47378eee1cda813c4d90c5540962ed85cd033e068415b5023873a12d2810c0d102bd407e2078411006140762728409095d406e2408363071d) (ReplayFast.packedGroup 6 0x7cc2ea85c9025a456c15b46cd8eee1b324f9c05f016e06340d78103139743b434c48c38eaa1aaa13ac275183a230c4b2c067009601da461cbcb11860c44635821d18f1231628d850291870bdc2ea85c911860b3c15b48c384ea2a4c60e46a38d5a1cc4333427585ee0b3c31380d50d4631ac16388c3030209d463286230c42231424f84a70a0631dc4639159129e24cc274893c918f020c88b48c58c4e060431088c1129a445c8ac48c381aa189c2e085c90c42174c21b861d16b2036c0c0894c8d4703542ea85c1050e188435187eb94361b2e31a8a1c8d47188c31089ff143a17042e4861d093e129c4f9850309e231da277c1cd04810bde31388c505ee060431089cb0d96349c17d894f0c462e6c60e82f5062617042e982d5143a036c5ad8437094612645d7850309de139463b42f78d96272c462916b05ee349a326c6ad00261cc432642f783e60bdc35181a318b20bec0f982f50626188416d90b318ba162c58246a383e60bdc17a83130fd6426c01580190402311c35182d523151a8e622820d00ee2f2217bc2fb05ea0c4c3f5829705ee426c01582010c420b5450e918b22d2326217bc29705f602143f586270c46188431282f7030e253c0b1802b040230940b78c0085ef068c0f980850c46189417b81630032025a17bc2970c420bec46188c705ea0c4c0c781670d4630948218ccf017604ac5e980b7035e0bdc34c90ed02091a8e14b82fb04be0bd418982bf0fd617042ea85d10c4242b41448a1d12ca077465882770d7a0b6c85987590d46087c2c39184a2fb1d64351516b918a1b2c4e587eb0b8217543108d2705f6318c0f98c41052e3204856828918fe28748b4c1dd1361459e8b58bc0a23b006402490d7830e058a693c6cb05ea0c4c310917c918b1b2c4e586230c4a231404281f30186058c84d81a31a4d13be3108a5105f62dfa17bc6230c420bdc17d8b9b09ca13bc0d9d0d70365349e17a83130c4e188c2e486210ba603c416d812908e2147c88e82fb17362d6c5e08b7f175e11fc2728d26a23b188c3108a7914ba291c53b8a5109e211fc69350438c4e147c2e485d308e218846238c81199e332c221851316d9231636582f515522f2c4e587eb118a084410b911c918b1b2c17a8aa917962a4c61f89cb0fd631ac16d90428fd7188446282fb0fd5410e310904322d229e288ed18118c9410e365829718ce42b4632821b18f12aa609283129527046c18949cb8c42189482186cb05ea2aa418946cb8c42189436590431452461c8c189cb223a33a24e5c6210d9618948c389cb1452410c8c1918f22da2a4a88ec6210c4a410c554c2db22392a4e31186210c4a2a8482186270b82174c60e81811206036c5498437094612648b38aa8a31f456c8c6c31118d5461e31086250d9628a42e085d505aa0a141439187231a31b28c3c6250c42200431191868d97463c18886caa26309740ee91308d9718843659193232229da8c9c6210c6a29e28c8c62114f217042e4861d094e18dc533518f86261884365917d94f218d416d8a768d971b2c8be8313231b42c486481a1034a31ac61f8293230342b4633517d86220b54365918122fa31b4080918b0346340416d86352165462e04286230c4a05948c4c02b003207a2365c5c10baa1b2c16a8284a30f038c07781628d97460436591838b82172431082bf058a0b0450d861d094e285631b8a088e471ddc39146cba30217d412f85c10ba2188431a8a1505c61b2c36787790eda1adc36382770536078410791830aa62eda8c1c5c10b92186c1888d02942b46042fa825f0ba2172431082e30d9e1db4363829b03ea07ec2b78a14a303097c2e085d10c4246045e082c52306287417186cb0ef21adc13b81d903c246162a98bb8a3070b542e085d52305460631088c90c462e6c2e085d50b9218948c082bf0582187450e849f094e0a1c5bf8503175e038c07784e502c631da8c1cce918d6456c14351818c4a0b6c674916d18d542ce3108bc10c462e642e485d309c613c42748b7d21662eb28bfd0ed0d511dae3b6876a8ce319c4052517d98da07cc62651678a06459a8bdcc4b03e631aa385c7770e1545e612e8278a2ef0974171496b848233624b2c6210c4a25ac4d882fb12c945d612e8276a2e733f41f18d04a2e302148b7c6210c4a08f28b6c1a1061d45ae31c8baea2d318d453b516789d231da0f9c19f03e5458e04286230c4a458a8b2c0850c46189401a8037180e30b48b1c0c302ee058a8b0c25f05f60b8a8afc3d501354576634858f18e940f681e8bcaa26b0f941f09134a2b7030c67a50bb814e42ea8acd15922b62fcc0b48bf8a2b705bc0b58c1ca2b3307c631816d17f5455e312915685070a0c0f45157859e0c3a8aac3eb0779454e12e9130a2a30b540f45125a24a30fc0c58c408b5b018c337869f014a16b40fe514fa1ea32728a6c6230c42337c82c8cdca297188c31083b9224e0efc8a4c0350125451e0df856103f945163b2869ca287040c62451418d3244fe3b28658a27b05a40d7513b8c4618845f1905917c14406312862100f201f403f8c67196e0684880512da25a01843118621020a10fc0da850f0a06333c22484e509da330c5cd90590b1e331a89cc167035d44de311862107c60f9c89accc720b2330a899c061014a43ac083512d817202fc896513184ee420c171512f8ef2)) (q (ReplayFast.packedGroup 6 0x19e40b3816b0ee62314603865500ea231c01c8ca28db306241b08c1f014e017c310862504a6083410a823d184a02fc88b89f30cfa059c0b587650db20bf416f8c03118e3272612c20918f1307e1b08101041206ac6338cbd017e307c4f98c2518010d86080820903560d846338cbd183e300467f8c2582ce05a485d8c2499ff307c600820918ce02dc0c4805f0cb20b7c8b78cb6983f082463380b70312029c02f86210c4a05ac32c82df047a32da32cc0bf00fa0e6c0a44361841202dc0c480af0156017c313829718da25ac03e80bf183e059c0c08183035e014434c869b22de1d943aa8cd90c8a196433e866f049a0414052843f19fe01d40098361062a0dc467c4cff814e00ec8af8cf6983f0a5c4b588c5041231b405f807d020206ac05b8189015e029c02f86230c4233fc03a86550ee618f433c8013020a0c5421f83bd0a0633f42878c1e99ff029c01980350076301c6938cf6983f0824636807d016e062402f80750caa19643b987650c7a1a6400981b10632436467b496b814e188431281b9037e25aa462c101041206ac3118c1f19ee0dfc1c48cf919fe11544624c1f841231b405f807d020206ac05b8189015e017c60f81050cf21dcc32f869521b206c428783fd077e0f548a48c06a1b3029c0b4816b185a301c0288d2787aa026260fc0af0156188c21f85030a3633fc2228cf9063a0dc21cdc6230d0e1a143b287750cfa1a5c0828303836210fc2878502844f339c8ce8cb48413068c1cd8209231e333a104d18b2356089c8db8208844f01fc03d8081180642fc66f4209a31606840c4805f044e336464180b7060608240524303a31646b2104c2092316320c05b8303237d089e60f8303041206840c4805f044e000c8b28103049e43ba113cc1f060608240d08189014e017c3118625044e058c05c81030cfe1d5433791c2983f02cc69342278342062402f82271a4e470c18182090312017c334866d0ee61d9434a867d020602ec8d48bfb22c6307a693c139183a02dc5fd90bf0cc34364647422782ce04e460e81a10312017c313808b0166061c33082270486029433487730d2a469418981c51a4e0a0a330c0b30342062402f80910cc21dd433591c3814a470612791b8a357462c1818209034606840c4805f1a02324467180b700fe093c8d580a5237f19a433687730eca1a5433e91a8a357068c31186211a62348c82c8d1907ce34ca698c3e31a650c0e18181a3051a0e6c66791ab1962086c69851bb8b1e348a181c39b0606463e8c79171196d463e1cd9135034232f48c78139183a062402f807f049e029433687650dd246ec663858f19a946f602f803b071601d28ddc39b226a082405780a700be188c3109059077a330c18a831f08920d941bf8cbea26b188c3109134860746dc18151b984a234128d6c25719cd43662c78c9686070c0c8c5828d0342062405780ab014e017c31186210c4a0804015802f02c60ef40b38c8f19fa337c05b807f049e4362181d18b051a04e460e83030b1e46ac672cc9d043633928d5c0ab21590c0e1468302a16b0a3405590b4860702ac10081c5196a086c69b4209873604e460e81a3034207cc0c4805f188e31046268c59231602dc8d58c4900fe093c052866d0eca1ba4181828d0412469e62b858f18bd082605780ab014e017c311862120b20ef462a802f062a0c7c1048c510ab2468e1bf8366a2731564101430383e6068c62c91ab034231341cd8c47231631241278c41016e062402f807f014a19bc3aa86db18be0624181439b827230740d181a103e60624053805f0c4617542e4862503ea0af489c91a31882313462c80b704a646ac8d691a7014a2fd4334866b006a1dcc3ba865f0c820834622919d189206fc1cd816302ce024462f82290c6628b28dbc3e9217146d664790591915468e1068215192a468c8da917119390c0e3198302a36b467467251b38cde46c63aa86daa35f320c8ce8c7e992b02dc64a51a3a27204e460e81a30312017c8d187550cfe1a6c64a91a98312029c02f86230c4a040c0d780b9235144e60d09139052e0854681513983e6469c5fa8035034631648d581a1189a094c62080b70312017c8d680a50cd61dd432086690ee61a5432f8139183a029c311862503ee0e6c89c8162873707cc62080af014e188c310802d0172030c1de80131832315c1cd816f0125469e0f981a318b246ac0d08c4d04a6310405b818900be46b405286690ee61a541068c45234e231a8d6c07f00f631248b78bf4a357188c31083e107ca315c82c8c54a353059c0b151a782ce07cc0c481af188146960c481af18fd468e12681bf00fe19bc34f80a503fa169485c8d32a2db18948b651a1817e064c03f82df052e052488b919fa1da1a1a3c2c013014a1e1432046ad8e621ab28cdd19b18f546760e39184a3370b7c67346ef8dba1bba8b7c08322dd466631a8916a32f42548ba519580a6464e0e381e8a32319ac052518f816e32028c5c08709dd461e0b3816b118e30128c2c6210c4a08fe043823ea1c30714870518385be05228b5c05f016645aa8c0c0b7016631fc4638bfaa2d7024403a9169a27e198a88bc0bf020543a616f822ea1af18e457b50b38812139425850438ba2172487446b98eee1ae2693c0850c4e188c312801900ae014c86b44ef8c4218942774c1d85ee09d403782cf13ff) (ReplayFast.packedGroup 6 0x62402f86690cd61dcc3ba86550d0a052c00180bf00ea0e1462e51ad996243ec0ed910d041201c48c590e50312017c0a3912d014a336c8d5c1a9235346e466c4cdb80e2462c1048189015e029c02f86230c4206ac31f82511892338c22484ad1812337c33f83bd0eaa0c5418f86eb06ca0dfc66d430398ca0c0c604512d8cda1d9433e86690ee61a5487d81db031206bc8d44c51a1f6443403880af0156029c311862118b212b462b83bd225a0c7c62850fb83b644341048071231643940c4805f020206946328cd91a0a0944052866b0eea1be467b90fb19f933de104807123164394886818900be076c6828cd904a2029405780ab014e188c31083bd225a0c7c67b4cb1828604fc8d281a9234a18fc0d2835f00e2462c31185c90c42174c23b8c45189709446248ce308922d8c2d58b66988b46940d280710622059c0ed910d0412462c872818900be029433687650cfa46a40b58bf5181211246778c13118e085c6584bf598962fd44638217188946a60c4805f21b231042248104a34b059c0ed8c8702d205ac61690bb180d468e3198304a31f44340388209015e02ac05386230c4246341de912d063e31ba613cc8302d2309a693d0bb17e9302602f810483b70824038918b21ca44340c4805f226a029433487730d2a30248c6918f19be320c8a4914b063619ac3ba86f90c8219a43b986e1221a0824038918b21ca029c02f816702d2231c6138c9d00a200e4693809919b60efc1bf83a3068605040ed8012a31f30248c682df041201c48c590e5221a062402f9135014a19bc3aa86db06be02ac2e885c90ada081c14682fca31b01c48c5820922cb30748b1d15d18f5457e2c783a89a4f029c693514b831206ba8a4c0712316320c1048c690312300c0b581aea273188c31984ad126d44d612791ac981344341048071231643940c480af0156029c02f86230c420ee41de83cb217e0efc6048ce719b6095c89680a4981344341048071231643940c480ab00be093c052912d18de302401a9113191144b633687650dd20c54017805f06fe44e41b3510d86be01c48c582090312017c1f383e5196a31ec673863f1a6642fc68281a7182e0b7c64b8c5f02d61962880c43f21f302fc08250d98eba324285cc58f0c5e2af2008c24f05be003c008814f074208d267fd0591a4532d68868d1f07be3492632cd01034e3132631c66901490d8682c8cf880e30d840d280710b5b16b412a8257197916b666a82531a0901c66318361034a16b405386210c4a01c466a8c971a0a34cc6328ce70482071c1068cb498cb082463d807d0312017c85c80a50cd61dd434280af014e188c31082df187a05240a68003095a34941dc83bf222642fc60b407198c60d840d285ad0412188c3108071199e340463b8c6519c60b7c67f83e307ce343687c8d2299ff319467181bf041231dc03e8189015e029c02f86230c420294335866d0eea1d9435386e9046a163c6919059077a346418a831f0ac2468c6864c65814e18843128bff8482071c1068cb080e30fa46318209031202bc053805f0c4618840388c1d18ce2ffc8728c6922ba02942c79059077a19b488f8c73062a0c7c3b28c6f0dd2468a5ffc2090c8f46741068c6480e301c43238c81041a46ba323c3e918c6062402f807d014a19b43b286e900e2191c33787550e5e0d840d28209014e18843128cff21b244043198bff095a446611e8cdea203029c3108625047a33625ffc189015e02ac2e885c909ee10fc5ff8cdd21df15bc1bb4bff8412189c311916f233a060c49b816b041a2ffa86cc6270c4632f46638cb70c6612b48b78183180205ac49b4cff87d2318c0c4805f00fa029433687650dd201c4323866f0eaa1cbc1b081a50ba217241af857719fe32f46638633095a145427a4cff814e18843128561047a32fe3118cd919be18cc2568b968c8f02bc053805f0c4618843128393077a00bc18a831f0482336c65b8cff229901c61f48c630312017c03e80a50cde1d5436d866d0eca1ba433487730cbe0d840d280af014e188c310864720b20ee41de83bf062a0c7c85f90d9197e01c4606816b229532fe03e8cbf180200ec0b5809280e301f402f856106ce01c41bf91131811436602f8c811916322467fc5612345191e0c486230c4232643238cfc993318cc16f8300983f188c3108625183e321a64ac58f1541318e1b081a50b5a082431186210c4a02dc0598c63190e324464b8bfb22de42fc6418c1f991e0b7c2c784ad1541191e256858f223116b60d3836186c2311c10a8c5c86c317542e4810106c2191c60f82f5057a16b263cc6230c420f8c1f391b498d746cc05245ad8412318c10a820d052e094c0c4862500fa32548d781bf05be28b417e86db0eaa16b464b4c1f86c2307c6434c258b1e336260fc3610c8e1dde108831119091d760d48c868db31ddc3ae85bc8c8f32041b0c18900be02dc1b081a90c8e333c89a83111976335436c8c05996e467410b8c988db3440412880a50cd219b43b987650d2a19f489646478db20a4c0d4831119de191c1068ca08c8f0824635807d016e062405780a700be46748c38cd7035e191c126869b014a1d541f083e50cca452c67646d984121b64108918c8db302fc4f9816702d6083418886d90422301236cc8c7042232821b0c0b70412062402f83610db231b405f911713e6))) (q (q (ReplayFast.packedGroup 6 0x11c05980b700e2462c311862119062fec85f8c8f192e163c01c82f521b212b40398ae88073011c05b80b317f642fc64780712316320c64b858f0c4618843128c8700720b7c18c8aa119120e641ea8a8c8073011c05b80b317f642fc64780712316320c64b858f0142082487280ab0c4e17542e48c87183e0b7c64881a7188202fc01c918118fe06040e28053215a0a0c15b403980be00e40de864d0469011e10486230c42076c0238c7320b246320a0c2df029d011e0a0820900e2462c872818900be188c31086250c8606a40d38303008e0e6c82c8397118a1a143ba866b014a30cc8b982df154a2a8432c85a9192d23160a5814d017e0b7c626439780e2076c0d483030412462c872818900be306466d80a4808f190c0d381a90282076c1048071231643940c480af00be188c310862502ce2fd44628c2d20b230cc8b980bf05be2a94550814f0b521a1c64b8c510eca05ac1cb86450cfa305c88b8a8b008e42d2616cc8b18ba32d2462c16717ea01c40ed864303520c0c0d381410412462c872818900be188c31080a50cd219ac3b987750caa1a1435386f9187a30c482c8c2d017e053c16f8c8719fa23148af800500e930b66268c570022457a5fac07103b6190c0d483032316306461b464382820824038918b21ca06245fa8303034a18fc1288c83189243dc616814b0c861a12616c07123162fd4181863f04a2320c1888cd702ce32725fac07103b632c40a08209231643940c4805f0c461884052866b0eea1a1437c8c2d0622069431f8bf50296003c05f8c551892416485d4bf5841201c48c590e50312017c052866b0eea1be40a086230c4242dc85c905917ea003c05f90bba2be315a5fac6210c4642e482c90b7041201c48c590e50312017c052866d0eca19f433587750df205045fa8c41191e457c082843f21752fd6310862320b2059c1048071231643940c4805f014a19b43b2867d0cd61dd437c814102d62fd4604843f2176457c6768c0f118e085c65550bb815e02ac18a8370a173059c0ed8c8b19d605ac60688c7042e32a285bc16700e2462c6418cd7193b05ac60188c7042e3272616c66b0eea1be434290e5031202bc3118621035630b40a6814b001e34c416f8cf91a0a41648af8cfc9a6319bc3aa872f0cd61dd437c8cd9229a338c67383a30c660efc27a8d278a1e0ff2616c0a70c4618840b38c27187a349c67c8c8720b205a40b58cfd185a301c2c78051074e0efc04c4d278c46188431282df18622a94550905919ef18cc8dd4c3d987a325a613ca93184d31e616f86210c4a42e2180cc59095a315a0a3cd33095a31420a0c1db00e206243118621060206a40d381410606051c672839b20b245cc16f8c330cb231e2619cc5f07c6315a32cc05f0cb10e6e0d381a903b60824038918b21ca062402f8c8b18aa30cc05f839a99cb462c60c4303a382462c89a8cd8828f050418081a70352076c1048071231643940c4805f0c461884052866b0eea1a143538c3320b2336c0a38149001a02fc8d38234828f0c040a08cdb0cda1d9433e86690ee61a540d484e30312188c0a382df0606321a66dc6690ee61a54038918b2296320a619cc5519ba33e405f9182828305046198c7998f2325a619c1db02ce02bc0b4816b187a0f8c8938c32983345341f18ce682830c040d4807123160504119d13523510506180814302ce076c1048071231643940c480a700be188c31080a50cd219ac33687730eea1d9434a86850d4e1be433e8c37186241640a08c970eba323c008858f074a08cc1df808f013a2fea0a0c14102ce069c0c4862302d205ac60c8c09087e140c28781b49833349c60c4c3182ce322c0b4816b186242ec6064c37841201c48c590e50312017c05286690ee61a548a488c719c90c060ed820900e2462c872818900be31146588301035618fc12880a50cd21dcc34a8c3719b606bc6484cdb986e01c48c581db188a082418081ab0c7e094465890e50312188c31084ad19b6416464790a518ad336e0ed820900e2462c87281891916429462a4c3782ce30dc0b381db0c4618842568cdb20b2323c0b4816b186730cc85d8c0e99b712b40578c8b1a2631760b59126860301c40ed8cb12316311410490e50312017c3118621034a312c16f824f014a317433587750d0a1a9c0a4800d046a0c0468c8d3320b246ea180c20900e2462c872818900be029433787550db6076c1804cb18c4618848db8d191a6233fa62ec16700e2462c0ed8c45034a312c127820921ca062402f80a50cde1d5436d8c5d186f32440b4816b186e42ec6094c5d9896093c16f8301895a3144319830098a3188c31090b69897188c3108cf91a0241642568cfc988b45342568ce283b70824038918b21ca062402f910d03b631ec634918f04a202920edc1db00e2462c31186210c4a312c6228aa118a206a466c8d0519ee163c67e4c518c46312c3108625188a2a8455290fb06be08242e885c9035618fc2d1856d153d311662590fb03b6062402f8c4518a206a43ae86591899314687d910d041201c48c590e50312017c0d5863f18a202941288cdb017e3122628cc45225a02fc6284c45a1f644340a091a50352336c6224c4b996243ec0ed910d041201c48c590e50312017c8d68c5d014a46ac1af86230b9218842e984770356312c31f4c5da1f60824038918b21ca) (ReplayFast.packedGroup 6 0xefc0478167013a305a886c13d0c4617442e486250aee30dc8868561153e2e5c16f91058c661a768638ce2872b16b434e83ed07291a760ca807d00be029433787550e5e04f431185d10b920d7c2bb869d199e335431984f7172e0d8c576469d832a01f402f80a50cda1d9434e80a9027a188c3108625221a158454f8b9705be0bec3198ce3220a07f2886c13d0c461894699822722030b7c3188aa4a1f71b9c85dc7750df1332e04380b0991302241dc4c378c46189468c8d1f0c662a9416f90c719b913de31984f6872b04f431186251a32330c68f8633154a0b7c66e919d041a32a21b4c35f06ca0da418a831b1a0a448c69241db980e45bc66c413d8072076c1ca813d016e02cc6438bfb01060c441f78cca827b04f431181db007230dc284806f0c4a3224188830f055a146c09a4c89827a00e4038839522e642ea33cc6790ee63222873c0bf181104f609e862303b600e461b850d0baa1724312830f0622426209ec13d072a188c3108cf921ce41648b950bb860642ea87bc49d08e5439e2d690bb827a076c3118039186e143421f839500fa017c67c90fd189a02fc0c990b5814a43ac0824a8d814a19a433687730eca19543748075000a0d9209ec35f0c46076c01c8c370a1214341ca807d00be172431285d3027a01c41cc8cb519b6094485c80a5216a2a3467e50b9827218940c59125190e42de156830ea16b0c6c035843f0072017c33687650dd20dac2ac8d218406009c5fa4cdba316188c284850d0b9218942e98cd9151b146c18782ad08e504f661b839503b601f401c805f07320f9c66d8ae90dd21d9433680a5031604f40388c8e827b0e5461b839907ce01f401c8cdb00be076c57486e90eca19b4052813d028a062c37287730cbe04e431386210c4a0e4c54684ef011600d4049839d0306240a574c3e706be188c01c850d087e142402f8ae9062a0c6c6829123187a0da2682c6230c42338604483bc99b7094412a85ad196e0c440438ccba18602c2574c3e70c4600e4286843f0a12017c1b2836b070615845744c7f991e27cc62b439583b600e42ea85c90c42189417a8395016e02cc27782df17f6020c63f83ef17ea449c6478c8b190243f415e8c41192e32c614b8c9d8b1e28a263fc395016e02cc5fd808309de0b7c01c8c3717ea42fc5464bf580d602c2546c35f0ba2172431086250aee323c64b8c810b1e192a277cc8322de2fea1cac3950c46076c1f980390a121884044862307e60fec1dc4395832a076c01c805f0c462fd41ee850d0a1210fc2878c7f072a344c87e8c57017e041433c87730d2a06d4647439583b613bc5fa862300720f7428482df0c4218941ca839f07f62a3264ccc5d0cf21dcc64b8c898d2a06d263fc35f196930c68a081b497eb13bc127819503b601f401c805f0c46029433687650cfa30c463f8c791a2643f41fa8bf518ad31fe61884ef049e01f40ca805f014a19b43b2867d03b631763118039188e143421f805f21f2347c87e8c5e8cb3065403e8658988f0fd468f4c3189de0b7c0ed80390c4618946188c79186e142461e862f151130f61c1851b1a4130de1f781da98633494277824f00fa065402f80a50cda1d94374866b0eea1a9c34281db0022231260cc3831a59231601c805f0c460fbc2868509087e0d941c1851b1a5913be0ca81db00fa188c310862509de02241f983bd005e23141208393229a0f9c67348c58c460fcc0448621077a00bc31282410c460fcc0448621077a0c541c9805f229a231437487650cda44d405244ef83b600e411384ef07ce32d460c806d010e2ae2277c22704ae06540ed807d0072017c31180a50cda1d94374867d09de462c66f8c1f19ba43f41fa8bf51891307e8c5831b07de231601c805f0c461434284843f06ca0e0c46244ef844e076c86384ee97ff00e402f8623198643f41fa8c4717eb44042864ae98a36332a55cc3f5016113be12b807d032a017c052866d0eca1ba401c862319be32dc55c8cdd21fa0fd42778c48957300e402f8623063615841b5843f15170fbc28644ef8a1a02fc14b843f2265089e673808709de33541068226918b146c6704659817e0a5c89946439a6609441f3807d0072017c31280a50cda1d9433e8659199e0c3c14682ad222e31620edc04703b6190c05b8c908db7156c55a464d999e34cc2e885c90c42189468c85770c97158455a464383b634cc69183e300fa04e401c805f0c4a190c680864d19c6094436d8ccf061e0a3415690e70c960c0236dc1db0cb30c441088cee8c9b1884312808709de2ffc667464383b634cc321918b18f2338a006c235001a0522321c1db1a660f8c03e819500be095c052866b0eea1a9c66790c719c6163c16f81bf0469076e02381da80e30fac03840478c42188c044803907d6011a1ccc63f1a090e5e0cb866f0eaa1b6c64c41db895a34941cb8cdf04a246dc0cb807d00be076c05280b7191d076e256839719be065c01c805f0c4a19b43b2867d0732076c67e43998cde1d5436d83991a490e6e69285d10b9218941cd4397895a0e5a1cdc57722462ae21ccc251032e32621cbc6210c4a021c1cb41db861e0a341cc81db198d0e66108831119d90e5e2778241198e071c1068caa8413062c64841db855a445c18040718c4618840448047877a008c04480b08073082402380b300722fe485f918c8073)) (q (ReplayFast.packedGroup 6 0x17242e8835f0aee338c5c98b628c8f004460e8c7b18ce191c8ae439587ba004460e805f072a01fc052866d0eca19f4600858f198e2fec62b4c0180be317c5fd8cd4872b0f74054805f072a32dc6248081052e0294875914297ff163c6244bfb852e040a5c9cce70ac232da5b1cce7196e3124319829714e91dde1298cb68df702140b2801f016113be46a8654827b004401c86230c4218946368cd9010a04f21cac0110072188c310862518ea337c09ed0ff02c9027e0cc819d18b207cc63b4011872a004405980b70146027c09e807d0072017c3128071061e323c5fd8311051a020c8b790c30162320c1f68c8b0c7e1a7437d87650cfa1ddc64082ad222e31021cac011072a02dc643439589de0b7c1ca4ae9997a0e6431185d10b9218842bb8cf9121b15845c944ef802202cc05b84ee89ef188c2e885c906be15842bb9105172d0e56008813d0c4618940398a808607188c3108d0c828318cc2b08b96802304f401c86230c420044035918b02820f741ca8ce506060e6405888850b5221e2181d1b7027a00e43118625180a0b7c48687fd1571050600880390282065485c41418022462c035813d027200e431386230c4218940a08303061e0a3415684f70c7e2ba403880b1010621e40c1858f0f22323c0b58c0e95d300e46418c49017e02c44f9808302d6300a27bc07d00be089c2d58251014a19b43b2867d07da2ffa181c1410022462c035813d00fa00e402f88c50606029433687650cfa2ba46068b6309ed2ba61cc807115d12d8e3118625184913de3118ce719b218cc27b48c587de089c2d588c50c863012462c3ed19f1190e311862505be18cc55245ab87da347a113c3ed19b90506008918b027a01f401c86230c4a0d7c0a082f5061e0a3415688c50c7e16ac05f82270c86143466d843f04a244ca462c141002200e4312830f055a0a348c5813d0c7e16ac11383ef0c850d861b080a4844f0d7c2e485d309c611dc11345ab8282004401c8625061e0ab48c5813d00fa017c624807104a2315c052869d06c342ec335422780fa188c31080bf08922d8c5b385ab22650506008918b027a01f401c805f0c46306411980a50cd619b43ba87650df21ba460f822702823004284807106c230f418d869d1189089e03e805f0022462c60c8233014a01ac09e80390c4618941138c2585be1ff40584c198022462c03e805f183208cc052866b0eea1be4008918b07de300260cc011231604f403e803900be08cc052866b0eea1be460c8c1f99b20e64038869d19f9306603e805f014a04f431186252202089e33787550e5e00448c5813d044e18cc27a8515190530368c5806b027a00e431186210c4a30142868c5d00e2303416f8aa10ffa163c55c8d12981b10fc02f8cdd08ce43e46244c058c4618843128d1919c634cc82c82df192a348a0a0c66d0eca1ba433587750df21a14008918b027a01f401c805f0c463004286843f00e20d941b0800f0281300609e807d1a66338c023869d1a452ffe88b8c548d3b0c6c8af46438c86338a334cb9b06d32e1c2768b6286c319b43b286e92316307c66f4209832a065c6804011807217542e4862500220c3c18882b9041218fc8db83e300e232d487e8d228413004401c8311218604f4311862104120d8403880b1198e18fc04388790b1e32da1b0c011027a082431f80390622430c311862106c20844675905919da02c404388790b1e335a1b0c209002200e418890c3027a188c2e885c906be18fc2bb85610d3908261b083ef04110d86008831106c20da410883ed19850da61f68cea86c3004431f803906220d8465d8071198e0c6c1b4825118090d8600883610c7d0da60088c8100720c4431f80a9218604f403e805f014a436c335816b0eea300437c916f22be32da1b0c011062201f402f8255014a19a4108820d0ee632146508695230e06ba104c1970411004609e80390c461884008836907ba45cc438836086d3004409e807d0072017c31183691a02321c1f7818b0a1a16b4438843f014a33e433690fd0eca313433e90e686d3004409e80390c4618840cb8369073221c467c806d20b22ba667e80b10c4618840438c2510f121c61cc8cbd0c4617442e4835f0ac215dc438869d90ea02c21b4c011197a01f402f83eb07da33f467c85ad07320c6c2b080a50cda1d943748367070a340a008c13d0072188c2ea85c90c42065400883dd06d21424287869d121a416487e82bd1866326489b829714c216a452e490d8c460f7401c8509027a04e43138cb5217e40d428d81831a1230b468b838912191a7601c839586be01c465a43698c4618848db8d3307ce0f8c67f8c368023065403e805f00220fbc2d680a50cda1d94374867d06d22ba45ff801107de065403e805f007216b4052866d0eca1ba433e836915d219a43b986950c461424287850d087e19641ca90fd036a31021cacc8b036208340b3816b1952231c60643698c4600e4286843f0a12017c62e851b18320da2008c13d0072188c1ca8011199e3354319888109ef22140584011832a01f402f83950b5a029433787550e5e04f431186210c4a44341af9059002213dc16f8aa119ee2a9227bc69d00da065409e85d10b9213dc21f90ee98a305ac89c4011832a01f402f80a50cd61dd437c86a70d0a04f43118625044e314416f81bf00220e8c3fe814d045e) (q (ReplayFast.packedGroup 6 0x47c18941b9857a315c14b8a2705be44620a2c297072e0b7c624413d8c42189411382df193901c60088bd505be0c0a023c6210c4a011c0438241004208bc02380870c4a1884120802100e202c463d8c6718da17542e885c90aee31cc2b0813d057a30fc14b8a750c660fbc63b413d80e204f463640718c4a011c3108087048200841178047044605140ed919d194600fc65e806322e633f403e85ad0c4a18840438241037233e418d8071189a02fc0c980130c821dd433580a5016a321a038c01117b2011c3128621010e0904010814100e1051631280470c42021c1208021045e051214cc021030908be1f680b0828b18940238621010e09040108145030b006c03b41458282027a09ec625008e18840438241004204f40a0c3ef016104f631280470c42021c1208071013f17242e885770022188c5e98bef17c240f40a08be880e300ac01085d50b92174c08f82b5022e048423640478ba217243108625008e0ee40ca8193041233f465e8cd90732313487e858f0aee33e45748561028a2ad2023d0e50022188403883b90532027c036804717b233f41cc858f00ee012c0268049030a45646518c0704862372046c01117b20d7c03686230c42312c03b804b009206148ac8932808f17542e482bd008e188c310862505be02346638c571a4a018c0df80bf052e28b451486330b46348c0fe83f50a1a1a8421f87310d02041a046c5d50b920af4023835f011a0e5414b8c7918bd023616f86230c4218943ec87db144628a41cf84ad027a163c1d080bf19aa34cc62381bf0a1a10fc32c81070cfe19f43aa87650c921aac3438013045e0524019808d02ce025c60b409f85320ee42e480110ba218843128577013e2f6467e8cbd19f20e6403385610b1e2ba455a8143128e061403b409f8b9217442bb82990772175403882bd0c4a0b7c04f8cc718ae34948918297144d027e14c83b900e20d041f786230b92174c04f43978c42189414b8c5518be04f4325439598f23352181c0110c4218945e98bc919622fba14cc3b90baa172403882bd008e00443118bd519b2337c65b8c4919ce019c14b83e3044e0d7c14c83f50a1a10fc32c8c83016a434460142998c46338c622863314c1089e67385d10b9233742bb8b930c5e29d2038c07107720e541de90fd06be089c02386230c420c0c67e8c8718960e642c7910f053224cc0b58c06860743f41af83b921ca16ac63c8cc7191e0c0c03191b7072e029414c80b5181d16ae16f90fd06be188c3128c97028e443c14c890109ef05ac60b43bd8b9217442bb82270c4e188431283bd19fa32f467c839910e215842c78ab50286434c4a343bd8b9217442bb80690c4a0b7c1de8cc71a2634942b087ff01610ef616f85c90ba215dc31186210c4a0d042868459077a163c55a8d1d1986156c66943bd8b9217442bb862519aa347c6968d370702157c542434185be188431283410b1e2af4319864c868317242e885771a3e34cc25683408773458c13a439580e20fbc1f6839519fa348c69282df0c660e6a1cac3951a0234cc16f858f0c990e562e485d10aee12b4462834115d2163c1cc43418c46189416f8643153e33542af8d36844f004431185d10b9218843128bd317b22f8c5f782df0b1e2a8481e90fd0aee192c5f0407199be339c1f18cb700c600445ea8c69008e43946418071044e029405a8c03053301240348076844f339c1f18cb700c6188c33687650dd2089c87e850d19ba10fc18d8b9306d5089e33587750d0a339c1f18cb719b2338c2568c27029613dc0078d3080e3339c2e885c9044e0fbc1f68b9319c615dc65f4047808e093c1268cbc808f1ddc66c4011808e004201cc58f0c7d004603880110072189418782a5231618941ca803900e20c3c03789fe852b07cc8b68311057100460388011007217542e48625061e0c4415c810103e645ec1088c6682cb017c052805f0cda1d9433e90dc827b2ffc62f409f8a1a43dc28440718022307401c86230c4218940388c6d073202140b2802d013e163c8aa8cfc813f04f4038c03900e2027c8c586610b55027e03880110072188c3108625013e0a540449059077a31cc0168164852b01c401c86610c8d027e2d68071002200e402f86230c42189404f850d087e1bec1c9808907720ef41df802f005a0c5418f909b18de31ec633911f00760dfc1f3836b0dca1b9c37687730eea1cc437086410d420d0c1a0824100223074292805f21ca31a40df9147002608541068299052a101c88d46fb80e2188c01c809f0a1a14241af85c90ba6191c0f990f6813f17242e8835f0aee16b403880110072017c3118621013e1bec1c98089077a00b418a831f213631bc63d8c77223e0dfc1f3863306ce22e437487650cda029405990bf17f11bee03880390cc217242e8835f0aee004401c8c7b18ce31dc1ca86330ac2021c45b80b08cc3188c31286fa872b00448b24071872a02b48c585ab03e6188c31280a90072059401580b9219a059c100828d00e2004460e866113e6163c63f49f398be27cc64b4661989227cc64145ab8022307401c8c7b00e245721cac01107de02a460e80390c46188431283950b5619840b2802b0482089c2c7807107da344a330c3ed18e50e5601c80710022027c2d680a9183a00e431185d50b921884312864703e6059415e802b017209041ca80b70cc2) (ReplayFast.packedGroup 6 0x18842cf459b8c42166a143c5e5050d0a2e2f2828a850b1794142461b8bbe186a30ec5df0c390bce31282f285df189417742eb8c4a0baa32cc0852041057e042815e82bb02140ae4163810a058a266c62309990dd6036837486ef01b41bb437180da0dc201cc39300711936008913a8c9717f430c46478bca4142321c325209518fe0088be88b8300445f345ad80222f8a2d5c01117c113de0088bdc877b00445eb43b980222f521d0c01117a50e7e0088bd0873700445e6439980222f221cbc01117890e560088bca86f300445ec436980222fb21a0c07d017a05a40a443038a7600c2180c6bd057b1d643584299853205ac0b48dfe853338ac0b68e98820701fc0ca82df0206052214ac1af001b01fc34d86970eaa1dd43558685001909d64e581ae84831aa43b2867d046508f634c81af02ce4442119c19500c60a5c88b41b982d63d120d5c06d06f1040e0818234830b142428584130995040e461868880ef01dc77582911f3d01de14b828f1de100e602385d50b920a5486381850072040c0d580470622189418781a50c46188452e81b9009242c403b41b980222f245eb829317a506ae01c8275008e18940c2830f034a06a418880110c4e17042e48621207a0c042568ccf19de0a4c514814311f606040778127138618741638a76820700e413a80470c4a061418781a9034a0c4431386230b9218842e98183020606ac5cd893322b206e409384710a3e0da20d5c0470c4a0c3c0d481a50c420c042568ccf19de06e414988fa8207004481e81aa8073011c1888039020506e6648816b182506160238227218608cc11e8087030a06e211ec2330b92175411382b9048208f431381830c4204648ac894f0c6a2534090908c8483011c86190d0847b011c1138233007300e465b8cd70416453a119c22700222f5c5e98233233a082c5e84233808e17242ea82270572069486181030466020c0a080470c7e00445e986230ba21724310903d045e2f842bb890c846700445e68bcb0c4e18840c18bc5035605ac81e879d0281089e1888046835700445e682750c4e188c3108183178a05ac49941478ee61a0a081c011028d023605d8102808f0c4c046806b008e04e416782f70402006c03b808d231606aa104c02d06b507ce04281a3028106e63108625048106ae0088be3028f2f542c78bee811b011c0f985d50b920af404690390096021431386230c4a44720a2ca3f0c6a2902046c13905ee00445f18bef0b1e45c45ea4047811a011c8c583b8827b00bc1ad40a5838a07b2046c04700d600442e885c9011a029409e8bd8814b0234023806b002217442e480a5027a2f8a052c08d008e01ac2e885c9014a04f609e856d030a080a09ec3ef0c4e01dc00b801d0092013c55c903307b613f41fe40a5a31600445f78c7917a90236023918b21ca01ac00886230c42082409e8bd919fa33646438d0107c212b41cc82330b1e21dc0468cf90d3a1be43ba866b014a02d48688c06827b04f46918d250c66011c8c58cdf191e00445f18627062606ac0a38c0f030632ac0b5824311c104f6023813d231601ac31385d10b920c4c0d58183028a0d7c2b682cf040d06ae03590d0828f01ac16790ac813f127428f40718cde0292023c6210c4a011c05380710772090400d801120722f2a038c047014e0044310862500e22f6404f822719b1027e0389173073216b40238cbd12d633f40088bd9013e0624055858f028e06ac3ae90d100c600445ec807d180e02d4052866b0eea1a9c03b8231009a090c6514147834e0232038c047014e00442ea85c90c4218940388be3198e051c15e8c57052e06e466f8227853209020dccd250ba21724310862505be28b451485a30ade289a0a3c0710022089c5f140718b5a011c05386270baa17243108625028e0af4038919d22de09040c1829900fa0044311862117a62f245f78bcd17a22f14031829707c600fc0b580b511f6444c1ce88f480e3011c2ea85c9028e0af4055807121a206e20edc063234106e62ea85c9057a01c431386210c4a060c0dc82df03b6163c4818aa922b1076e3128cd5192e305c62f829702d623ba0dccce7196e300c6248c83052e05ac31788fe828f027c1af8047014e188431281a7027a443c0a3801b009209040a24147815601da0a2c6230c4a051416f8147180a190c48084f7192d051e3108625095a051c6488c130b1e05ac481414599ce300c6418c5119c504f6008862717de40f45f48bcd0c862f548b7818318a22f1204fc07d008e06248838cb50b5a027c67e8cbd073233e44b5831b0ac204f462680bf028a163c66c81db233a328c01f80130c821dd433586e7014a440c05a90d8828b04f462685d50b920af465e839919f215840088bd90ba215dc31386210c4a2ba455a8a7102860a4c4a38ce9024a060209eccbd073233e42b085c90ba215dc31386230202319464384ad15d2163c66c81db22de05ac0c18930813f172402385d10aee029c2ea86210c4a027c6638d25224606e469291230b9217442bb86270c46069c691863307362e5c16f814319be252c8b78182813f011c2e480a70baa1884312809f057a0c0c11e85c90ba215dc3108625027a05146618cb719a60b7c2c786da860717242e885770c4e188c3128cd518be347c14b8d370abe289c52d919b028645bc0c188f8813f011c0d3809f044f))))) (q (q (q (ReplayFast.packedGroup 6 0xfc7e4814d09d73f141058774829b3c8c0ca82bf024a437c7578e53017a00f40b6814d224219d486784eb012203740a491750ccf0c04122414d8cf60532275c03d224219d404881dd01b90536119871e801b00fc006814d042a08441888fea89cf0c7422e866a852b01a40d280b0829b00340a6803f042a3cca120c075037b45a4049414d92d6003401f82151fea00fc006820d0422053412681bf00fe018c16f82350d521aac88a86ad21da344433f91910cce08cc1ee8241052a139c4988003023639640de8f4e89cf046c72c816b1e9d0a561ee8e0b1dba00d40b581bc84830a644988003017a37fc74c81bd812623bc0d8414d8022053467d89011eed053612681bf05be08d435486ab21da344433f8233029a06f449880bd04820b7c14a811b1e9d09060d78e98837b059c4638f711e7a05a408d8ea2829b3b8c46381671219003601f800d037a35e41888f2b041605320dec1bd047b0c446dc82131bc106f6273823d023e090412681bd21ea3dc41098f868483022c3bd423d849a08f41888729037a09040d4875921ea02fc126807f1e7a3dc47c2866d0e3a13ac4a3d0e321390906188872900ce240c11e824d00fe018c05883dd0de61a54120890d835e3b72481c01720711d5e29785508e53022c4b2829889cf437c18882759cb2082c3ab4241849a01fc03180b107ba442c876866d21b63d3a11ec18b03263b72006c03f001a3cbc6bc823d1db6047c79582131e6508f611e8e1b1e0e063c031829712ca3a240b78275011908f6783818f047a43b40a682411db6047c1058f2a8483018c14b808d1d12082c0928f2a829b43d4788400d807e0934006814d0482370c4818d84848309340de824121ea3dda120c1bf0e52076c486414d811609340df816b053236147a982df046a1aa4876823302323b72006c03f049a06fc03f8063048225ac4a38dc31a8a361416f81db0106003411a8d6703621aac88a80691a2246440a683dd09ce377c0d380b0921b270c08c890d1d31270e4868edc928f00fc0df90df1cbe040c0ed80bd1c1604646ff4241807e09044a38d44848309340df90df0482397a4b5c19503163d4a120c29905be046411a82411c15251e0b39111012e361402881691aa900fe01f8d9d128e0c447cf821d1f75251e01f8d9d128e39240598f951e3a3ea412782df12d60a547a2496b9e3a251c0dc8e48928f00fc6ce8cc7198a251c4b58f5f1203231c029890092d7085c1888f9e928f3c747ca8f451f52251c01f8d9d016e24324a3c1671e3a3d140b48ea91267014404b493185be06540a4403f9f2a437c7248f1d007e3d12486c24f12070b7c14a48f5861202c201fc8f5016a05ac0c5803f048643040484901a056026a03bc6ab023246c403b82fc852b062c14a48fb862e0d9247ad0f51ebd05060d4814091df0efc69348dd8182045a462c05b06a9230e0d8809310ef448434b466d852619b2438c6db07851f6e29785a08fb319dc331477b82320a623bcc3f506e106f612181bc8e7344fc33b90ed0e7201d23bbc25d05c11dd687a8f688ee7399c2af8e6e8edb04143b2d05300251d8e1f683fc8ec300bc1ab475f8bbe18aa3aec41f01bd1d6e82f81e889d713ac2738105233e052a3acd0f51dc51d5e87a8e388eab43d479e474d89ba18aa3a4c6490d6d1d161f781aa8e83062c860473b863a0d5a351c3d5013508c618e8358837b00fc0de80910d4608c239cc0df08fa0412399c32306421772398c27705361cbe36186b68e5305b415d471f823e3bba15dc0bd02050ace15985cf0575059603581648e3b065c852471b816a444a237c46f08e1040e12781028e2f01fc874469d81021a72388c3e122051c1603d916a811b0634046422f80da08ba381c18d18110a0e02b828280eb017c03a414980fa0522118c07f0461052e03e814a829f01f40a7436780ca0d9a048c07b01210e9604083a486cb01941b2436b80ca0daa0a6c07d029907f603181fc820f0184083410580c204121d1c08107450e9e04083a6812701ec049423580fe08d21d4c08107511bee3b6875e8df31db438b46c78eda1b1a37bc76d0e7119163b286448deb1d9438d46778eca19da379c77318c518f63b9863c8dbf1dcc37b46d58dbe1b52360c6df0d811ad636f86b48d4b1b7c35246938dbe1a4a376c7330e511ba639987108dcb1ccc38246e38e661bd2348c7330d211b863ac874c8dbb1d643a246db8eb21c0a358c7590de51a9e3ac873a8c931de432446a18ef21d2234dc7790e811a2636e871e8d0b1cc43ab46838eaa1cba340c7550e3919fe3aa869a8c831dd4320467d8eea1b8a31dc77b0c7516f63b185bc8cdf1d842de46498eb616f2009c6490025191632280128c831904009463d8c7a004a17ec2df032a093c17e466d817e018486a434183160d02335c06d20650ed604483b48137020c04d45538bc2154a144c5e5051108060358200876f02241db43bb81120eea2cec6210b3908160358204840701ac101420780d6081a11cc087047108ee043823a8cc3021c81442ed8c4a0bb221bc5e3086d131e31184c68b4318842d044c98c461322265c6230995131631184c486e701b41b9411780d2045a04cc0830131025e0418096813b020c04e45518bc215422abc5e10aad15562f08554887b178c21e44398bc610e221ac5e3086910ee2f1843a8b3f) (ReplayFast.packedGroup 6 0xbe40918c77861e0c4a17cc0a7004a045c63d833f18f2325c17c8791061e029c012811718f61f7c648879498eb020c04382df1caa05b4758479581061e543e2cc751d2e05b47134795810602143e242f9814e009408b8c9717d20cfc63c82f90a3e138c18787f51862050c3ca8c98986318d43d44795810602140a1879510aa0bec3e2cc771e051e560a18403091612c439586d522c2209217cc0a7004a045c64b8be9067e31e417c87830fba050c64c42f9814e009408b8be90202020c0428795023e0b546458143193218e442187c50916036c6f68d49190639f401a80b300ea0be46184c998106021464c8e8a8f2b1e5417a83128f2b17bc12f86390f2a050c17186cf0d8e0b1414e4c9d8bca18aa64ccf0902de387264bc0a7061e2a4a64ac6e90845324617d8884991f18e44364c8d85f61ea2645c6390f29321e01280170bca178c07f4c8589d212c263dc089010a1f9620984ca867f31ec189833f18f20404041808505ea32040bf80d501de321431c87e4990b320c31c87c4990717bc12f82c304f21cbc14e47dd8fba12243f24c818106021426d81828feb18d43fa4c7b8106021408d817e867f31e401280a718f6045c8428167010602140bf818301aa03bc08d811909c2135463f883510fe1fc442787d10582100c0448083010e45e435f86e9084a0cdc19e833f11521f6c460839d1cb236e47e282290e0931fe2ff861c98f7020c042811d02fd31e6053830f0626202416d8804901318d44044c779d0e05bc70a4c7582d205ac6fc4c7382da38b2637c5ff093e1872636ce5702d63d2a634c1cd0405262e8de898b21e5319e02a809a8a0f0fd428341d383a607542ee4c6580c606ec31e4c6387c60c6c2b0836a98bf02fc6284c5d876e3384269883098b302041f086f298af014404d4c55838e08e25e8c06918a920be2098bd0902b14942a5480b902a202c19d882e902b0cf419b88148eeb1dd41b246898d12197262ac06d08e91d76022875c98a3018485a4c4d80b600c2625c537189318142ee4c4787ce156c1b34c45833e032408b4c4188aa0fd41bb4c2787e2309a61fc2e704711a3e04783c90d1e05ca61ec30704d20baa61bc4a70c3d309626b8c249867148c2a34bc5880211ec211469b8d361cd252ec4db0a3d22e60778286916703dc446c2d5050d217e26b8434908f180430d48318826131a40bc0c302b91e6e45c8c33108e18dc4468a5d11662f141fd88170f361c04418849b0e1a0cdc832885e9867297445988b90c6e2234250879a985b103421a4c27864a0dca3cdc8b90f3618dc4464c258a3e307e0a083128f3729744598619102e1e6c52e88b30bbe1724315479b89ae1e6c4234c1d8dee1d2a5eac07b00fe077c124435d97aa0f1a1a9c353003a0d7260cc05507a2305e18f835495731b0413b4a278c4618aa439c5d90aa91f2627c851e8f3729744598a27111a2ae426c84cf09b61c9441888730f361c3419b840320ca109442f80db0bfe1f2416c861c98271b6c1e24c0f8db60f1a606c4d1081a10da604c26305e1301e38587370a8a16dc21044b789e212da602c40d0875300e16a828a98030d2c21d4bff82222fee303847697f3181c15b4bef881610e25f6c6e10b290c862eb85530aa2016c190835497d3102c21b4be7869615525f1d08322f12f863038111056d2f76297859a97b3134c1d884c497af13545e84bd58d421bfa5e9c607022212642384bd182ae131a5e6c53300612f2e07d843a979314cc2988030978b020403d83fb078a20c25c9c0f1086d2d8e3488ae981b605ca55ec6b504912ae603e8081099e135c4398a23108d2ad60948180955314bc2a94aa184ba0b9254fc3110c3529c6040807f1459297631a88b8945b14942ca4a278c6e22e2511c403096927fe1e2868f8db61a3a4f9c4e10162020c0c149cb89a6132a4e1c05501310c1616f8304820f0184224871120aa041a4b5d0e30cbd24c60b78090921b17942f081ee91df14d42cd487789b6061a3bdc03b06fe0d9c3bac4ef00e91d6602480988eab13fc20984c48e53067c064815c85230a44879471f812221dc0d8471d83320a5c87946a98826133c27c84c4860707ac0f68265050d0bf618e84670ef10aee29e830284eb137c315407789c2026a01fc329064e1772006c00d007e01dc6d780b71e9101de01f800d1e9202d486f8e52807f003403b80b3016e38ac0068077016e004401f820d191a240479e423d8e660d52119c3ed06e501de00680771af2437c70d80b51e0d01de006803f00ee08cc15d8311047a02d413a423d9e9e082c3aa4233a1be08f2081c6fb0e4a12ba03bc00d007e040c119871d00ee0aee6a280b51b0901de09280768467040c01f81bf001a02841198dc305be08d435591b105760bf46dc42bb82361d62119c051207101de0df80a105be01dc11a4103807e06fc00680a104660aec86f810285fb0a3c17e41038d5202f4081871d9cbe02d47a946a99d3202d46ff42bb9b860aec6aa4233837e059c14c871d118e0b7c11a86a921da08cc38f8729023e1dd40b48f3d04163d3a3bacea304163ae23acc1bf1b86359c16f823322fe08d2394cd5502d2361238fcedd02d239e238ecebf02d23d4a0a6c403095d0036006803f029a08547e946ad878613ae37286be829b003401f8daf029a0c44275466d84c20a120a6c00d1b5e)) (q (ReplayFast.packedGroup 6 0x11ca38dc07d0e353a4e2468e798c6e232a6b6ce931cf235b474a8129071a01b403582151f653a5669b80ad015601b400f900f1a360ff474a848d090e0e244258ffb085610cc07883cb0a12272c681815c9d2b01b4094900c9adb3a4c73c837f070a0e0c6b68129200135b61c18e791d2604a41c280ad07fa0f4c6948d6d0c553a4e69b80ad00d63a4c1bf83851d563b4c76283fd07960efc7668e551daa15847134e5586360f7c05680ab0ab2142c284843f095639541b54e9380da15d60358ea7042a3b2a2b8c5750b9615c2743c4dd17d13a161e68d029d070e0c7f34e7d9cfa0e2c1bf8fe69cfb3f6c1c28fe09cf3397c1c2837f1ada02b41fe8fe119e239de1e9862a9cbf01b40358f9d042a3f9a0fcc07b006a024c331865f21da1bcc0fc90f28fb305bc3ec4e199c323c140b68e289c3305bc0b48e189803102c26e8c009cb3180c6934e578762166a72ad0fb074538e618d83a298bf064c62f4e2d8156007c815815e9c57100c210870920e644f42584e278c7222c26b6c0ad0156019c31185090c7d352e69e8d4b1a7205ac6a44d3d9c4e34f40b68d6c9c4f05bc0b48d3a9c47078c2a647d981261f6406f4d2d80da019c2c183631bb11f8644587e11a59385620090909c1702b4055850a9bbf134c64e4daf8c020b4430d477b862e1dea6c2cd8508f6121c4064d85902211f442c4d7f8e9209da6bccab9186535d612d81e10a4630cc2fc90ca9a6f0b6c69b47e18fc207ec4454d379a6e187a6afc623015a41f41fe4d3785b6211c69b87e10c6e1fca69bc0ab015a127c2858d370c3617f46ba8d3f06c6357a6bac8650c6e21626afc8b70c6e222a69fc8210c6e204269bc06d00d601a47f28ef705263ed2699c4d50c5534c6549917890e721cc1424d2d80da01ac2c183631f6d349e036806b0a5a15ca692c5990ad9348e26a81869a430c5c1bd83649a3f413c1b94d1d87a2346618f83b4897f12fc364475583a208020cec19d04ae468a148c19901760a420fec24d03f90eae26983ab0ea9345e1a880570aa9344e35086b68a831adc36086490ee2150430a4d0d80d2019c0974d0980d63482681c6250c5534062058cff8c0e177267ec33b19f714942a24cf98b6616d463c4cf78596423a677c3390b0a151262bc18318ae0602676c3b107b533ae1e18ce98dca1cf260bc5530aa2016c60b4ce78c0e11b2672c4e9095d082600c820899c736547cd837f1f39337e7c88f9f0b1e3e9a66ec52519b7151c55ccab90e7d3366252861c99ab178c3154cd383be1532667c5fd0c35331e01382008c771bcc31d4cbf893631fa65bc4a70c3932a617c80a718ed32563378c918dd2108263dc6e90cdd0cfe74a8e8502d637da17cc2db067e0be43dd4c1b992a1afa3ddc6350f752fde2a388918d4e1af23cec25b04f10be616d833f05f220223cac08f073a38e23c1c4d7092a2fa23c0ce8f02d637c217cc2db067e0a8465f82f9004e005c8a88781010a021c786802704020c4460d4781804e080404381dd0f2a1e043c18d9304363e5a3c1c083010e08346af8d3f062236a46bf829702d61e0a3c0c12505aa31843c04795802e021c0428f15041a40e46b942f997ee0a8416d833f197e009c1008089010e08a4188859f0fda1e7463d82f91952135c44842f98106021417c879498f732442678890983732dc60d8782899302a40538089010a31ec28584c89937424c8ba4c8783be31d6292854697ef0b6c19f8cbf198a2fda630c08718ea31840b5816d1d25318663a8083010e37d40b48e229837020c0438e3102d63cda5fbc089002e021c01380850c5617142f285c3190e243426585a118c22fdc3e18c1b10f1318600b8027121a179404387810f3a306e0ee822919352fde041808502862fdc60d816f18c133160538089061e011a648cc910f39330e2ec8288997f320465ec6390c6a227a65bcf671dc20a5c7ac4cb58a4a32c6114859299570e7425747c58112021426887f4867f0a84402833f19321e8c0a1887f0f8a133c64547c5900a0a8419f8c990f46050c43f87f1014e0224041808509961034654830f119e0bec3e24ca9804a005c651c2d501fd32663ee84db191532362928229073a165263cc42318db09e4549c6c10e251fd620684ca8fbb020c0428182867f0cfc3da82bf05aa44c43e8433f8f6a1fc401380850fba080419f81dd05aa1f423eec017004e454219fcf0b052e3b6217cc7f5052e39dc76b816f1c110a860538c79067e0be43ee830f004a029c08b8101010a2a4c63787a30fe2097c6368c8d05c61b3c3638795023235d464c8211054132662fa88ce991b009405381170112050c43f86a91917226431b88ce98db020c0428c6d1e492a4e16d87a302361e523fac083010a3bf4740816f1c1d1f7617c8c79004a029c08b87dd093e1fd23eecc79014e009408b82f90fb9215637086d08fbb1f743fac7f105f6233a3eec2db18fd0be663c833f05f2322c64682f50112021c54987dd0fea0bec3dd8c750452167c42a47dd814e009408b8089010a050c3ee4c9783be30ca63ac083010e02147088eff02de3a0a42ac7ed05f623223eec8550fba31d420984590999215644282fb0fbd1f7604486a909a21f7417d889f09122152646cc8d0f05322e19f8c31014e0c3c6454c91828621e2645ca930f29320e16a8312912318e444842f9814e) (q (ReplayFast.packedGroup 6 0x341c3154457802a02641e784d900da019c2d5838908ae171468a851b0989115e00a90270131025e03680670b5631c4315401380da019c0e188b11baa004c28e806700da2f7c754401380ce01b40348d650386115c6c1818d01760414829867b00ce01b46c180ad07fa004c04b803d008a350c1ea8dc6812f0efc890806700da22dc6a18015012d22de0b788b680270efc33a912100ce01b40348d651b0602ec0358d9b00ba0054010816718c6350c1ea83cf1b8e374c022831901ba328c040801304e636b40dd823b1b1a1d5c0f84ca380fe06fc3204c63807a22de05a80929163019c0348479212d228601e816d01bd19de33b8686910f008c00a84d71cb1202e0b788c288af115c287806700da01a46b281c301aa02b401180151b06063468684a307f60d547538dc71a860114405816f016a15440d8852f0d2e0edc8908dd30782024a434c03d016a1f6241dc5510aeb175c21d445780ce01b46db857508ae01b40338dd900d6162c69685711161115e03680671bb201a46b284571baa34dc30b82d909da20ec6938d2d116d20ee035806d00ce366c00a802103de083c6c645758386019c0368db701aa15d444385891bb115d605683fd00da019c0348d6508ae375421f80ab107612a426e834b0876103428288690aea375a41dc61705a6349c3f0457589e2226a22bc4430902121469b8894838701b40338457038615d44508ca300ce20ec033837d18c522862ba81c300da019c4508db6994704a46a94c638252356a41dc1291aa115d641d838b0aea115c72f806d02523b2a41dc5750386115c0368fdb02523b02388c52d0aa115d61c2837f0386115c0368e7d02523b121d2c3a506a9070e22b8023002a070c1aa80ad074b128c1fe41c39076115c09480670aea070c03483a50892351c1c28e7a874b070c2ba8711070a1c441df83e500d601a47558e7b07960f540cd8ecd1c0a0c6c1d28c631da90e96059808100d63aac02e80210dce442485d910b074a09342c6823b1d651c4603383bf07ca02ac035806900ba007c6a38d4d07a60f2c1ea8d550636356c2af87110dce42ec1d184ab095a35240c3815e8aeb115c41d812900ce01b42ba8d52907720ec03383bd1bc618aa5e8c06900ce04b241dc4570046005421683d306a9115e0568023002a115c41d8bd119460f4c1aa84d707f9328e0368067194636dc1c48fda99470e0c1bd8db497a320ec22b806d00ce3aec6dd8fe31c160dfc7ee483b88ae070c2718bd10046007c00a8d8509b2136c26b83551076328c6ab483b803e005474b80ff05b23ac441d848b10c13a5e03680671d2e354c1c48ec09d2f0e0c1bd8d509b0b115c0e184e317a202b41fe83d309ba3a5c6ab82db1b09355e03680671aae3b1c1bf8ec29d2f115c0568e9707f936166c28eb110753b660368eb980ce3aa62d5862a9d270e041c38dc69c4f01a403381349b9b37347fb838d1ff537361c4838b2019115e03684571bc63a4c6b68d150712341a6b6c37f070a0e0c8004457908a18aa0e1c1c308ae35b46e68e2706fe0e0c7548eb91daf00443154ea99d5214647ff4ed383c63b2613f8ebf9122153275ccde31a15389e6e68d6d00da389c0e1806b1f663f8c010820d05063e02713cdcd071a115c0e18d6d1c4e1464008806d1a3618aa758c48508fa212a713c06d20160e247138ff89d53008c00a84331cb313641aa4dcd88ae070c6b68dcd1cb201b40338ea91d620e045ef903e9d633aa47588e591bc640fa758c06d00ce3abe6ec837b1b9d3aa672c851900ce2f943154ea7802a026a749c06d00ce2f945ef837b17b5396605680ab00da01a42e985c90c4611cc2864e55831a06d26f1c023002a178c2f083589b9b01b40338de31bae0dec6e68e278a3e382e011801507a610cc1aa4d6d88ae070c0338d6d0a3604a46de4845815a01ac03380231a0a209e01c85ac9017202c4138339108935b622b81c31ada0dfc036851b1c1535b622b81c30a3635b2705c1291fc935b628e84a31ad9367e1888ff29adb35b40948fde9adb0044011801506b235662f0862a914336fc1be8db488af115c69b8895111718d444d41c388ae070c033806d1aa63b2405680ab1d960e34763851b1a6e22542bf85851116221c72c850a8387115c056806b03860dfc1c283831da23b147558ed30a360ff41df83cb1d9a395444585611da9070e45081c31a6e126e2ff849b0c31070e450806700d6353422b81c3112a356c2af85851116396444341c380d2019c24e812e8383070c0e086489143019c6ac8069025e146c0338e0b1ab1115e05680ab00ce143c6b68d371d26367c6ac8d5707fa0efc22b84a90a0a1374206843b07960d2c4508d5488af019c6ab806b1a9a35640368d530a1e34dc01180150932115c6ad837d0abe35441ac8d271c4d3a8e375910920a6442c00481049143019c0358d4d00da354c6ad8e550abe22844584d9f9d26143c6b6806d00ce367c6db806700da04a46ea4e938a1e34dc7494d9f9a6e3a4c6cf4ddd9bd20df46e84d9f9ada367c0338ea31b7d367e6b68d37015a01ac03381291bc6367c75383fd06fa157c1df8dcb0796377472a8e269d4f35b40338de49d47019c6b68dbb00d6365469b8023002a0df42af8db5086212a41ac8e591c4d3a662968552914315fc2c288a09d2f007c00a84dd09c2328a74ac5d70b96) (ReplayFast.packedGroup 6 0x420c3bb4e7b8a4e17c473d4ed98dd21cf276bc5d70b9611b276ac2b71d9b067c064815e9d971da4849870b04f216ec2114ec7a03a41d45e24ec58d7609fa761c1e117713b06241848d159933962018ce49d7700c41388eb9882e1772759c403144641d42104e7d8a4a39f42a24eb189e22daa754c6bb0e491c863908ae897db2fb43934ea78912109a46ec8dd02693a5e550908322e939f660e85949cf739842cbc5270b46165a73bc33b20c9399631b8a1c944f131c2e28a269cc70b0c3ce4e618df61d2a72fcba50c6a2e8a72ccaad0c6a2aaa722c2cf056538b62438489122938ae243848915f538664f6863513d5382e0e6823e9bc7030c07f4ddd890e122423d8ae29b9b249431a89229b6b2d2c31a8b4c9b3f24fc6c2c635128135b631a8a0c9ac7121c24489d88e3f02d438f405d816a0172182c0b70361041e0cd8106849f093c18248a1817a22826adcd6d1b9933b62698cec9a03178c6804931807a24c225bc409096d1c5e12787168d3b0f7c34e4705806a1c1233cc1a30cf122de01e88b69aaf0b6c66c4d55834a42da417c4d5105d0236030808c9aa7188c3128163005a18840b080af19c206840234d5184c60baa25fc1a3097d35360778cf69a930b6c6374cc58c4a33126a3cd2d013534f61f58c889a5b006c11d4d278a2a06c268ac01d1a1b0fac1db4d0782ae333626385db05e1330603e807f1541329e12483c70d6a1c1a3dcc07b00fe1ee44558c9783c6092255eca7103c62a3655e87508eeb09a415a400b8afa325a000ca8d0002002c3ba4ca38bb60ae246ec8dd026d31ce0d4850883fb06fc0fe4c7180ae03fa631cfeb1fe2163c7e34c53867a20523c4c78918e63c22627c4d7086d2f462fb85ed0be62efa5e3c6050a5a15b2486c9d715a2036c48848db96020ce459648d196aa0cf459544bf81a212fa443c1c703d9202e20684c68f33068c40b478f8bba1ccc3c5c53900611dfe18e866a8e070bc418742d9839a08ea0fcc2d90c3502b605688d103c2236a056c1dd03be239a00ac1c50409004e3bf81f9002a004c3c7837f070a1c0c056878b00d20f4c77a40ad815a0ff23c7c1f9015a0ff400a806900ce004c3cc83d30f1d1e660338069178e1c723cbc4e1030d1e3e6b1837d1ad507e600a801303f20dfc381851d0f1701a4033871d873218aa381c0691bc6313a0fcc06900ce00541cc8bc708ad070e26e843a8383100c210405d807a202a00ac77f0382017400a81c303f1005602e80150efd19e6260815e802b0f2c00a43d783d215520e1c0ab22ae011a02ec05d0efe004c0e18845015a01b403580670cf215c46ee87030a3a357c1fe8e2d09c20f5c69e87990ab615846d14703908a019c315867997d60df45ed43a58a3a356202ec05d00260e141bf877f1eaa00440fccde31cee00560568023002a0e9202ec013070a0dfc0e1877f015a017433c851d07fa0efc1e983d703f21e3a33cc013070a0dfc0e180110efe07043c586790e3a1c0c687862a8e3b02b41fe83bf00ba0e141bf871d03f3063405b80bb1cca40140b783e703f11c766f18ed68cf3063405b80370176008c00a850f0a36128c443879706aa0efc40586790c821c741888e608cf302dc33c4797831a02ec3cb48878a1e063405b80110e061e5e33c86410e3a367a381cde30e051e2e0c680b700260e141bf81c300221dfc05d806b0f16146c2518797110e190466687031f59221e28780b7002a43b434c81b102ce0fec04c47978efe146c287818d038602ec009806b0f2e39147d6816f128e19023cbc023002a0fec1aa478b831a02dc01b8479017602b403583fd077e1e2c3c783cb1c9e3eec45b87d907be0c6c331865f0cca43b436f867f0c8238ac1d1478f80d63eba3c5c0ad07fa01ac1ea8fae8f1305bc0b48e1c8eff070c06a8d0c8e830f3c04c4703815a0f541fe88870c55191603481328c83066c2248104889f0f2c81a8331981a0d5204bc38b1a0d004e009806d012e3d34036806b1e860cc41068f3a86630054010915083ef107406f41c1838603545e84097812e0634009806900da01ac77482151df1025e00981c3016e00dc05680ab00da007c04b83fd077e070422786411db2137427084d307a6057c70c877f0f121c0c1c5833103ee198c45b8e6883ef00dc036806900ba3be487680bb011a07dc322470380da398c7988741116d190606a806d00d217843148de318a6341c6058187017605bc3ec833b0f2d113e05683fd00da0f541eb8ed91a0e0e2c68d41c1815a0ff4009806d038601ac0e08e4707aa3eac1c58fb6838301a4036806b1dd202ec66080ad07fa0efc05b803700ce16ac0b788b70fb2198c332841d21da1ce433f87031f6606c421f84a91a6e13943158d5f09c21e3a04bc0130386318c34c81c1012e02dc01b806d00ce16ac0358069089e3ba466080bb0e72115c7d9444f80da019c2d580d500d20834227812f08af1474315444f80da0054010890d194d070600981c3006e1a5c89080d500da01ac034806700ba21dc22b877f025e11e4251849d094e1e243c5879f080217b42c586150ede1d9c3588715071e113c19b8331017622dc32081c11c8d318e2878013116302dc0da44578156059c00f806d0386004c04b8e1902be133c0b7806d18163ae204bc16902ce01b403385ab0156007c00a809909b20f5404b815f08ae)))) (q (q (ReplayFast.packedGroup 6 0x23b4312863505fe23aa383c4d51a0d056e54f817502b6286c06d86250726303c48c8c35011e2d8c31b8c3d199a078c19e8707078e133c3808a670d76308a666cbb71e9a2e825b1c0db16c530d631289b1135e18dc7a6899e92332c7448c8b2e985f10042114c0f81b618d45988b63977230f419e8c0e9437287431a86371436282448cc5df1e45056e54f815a8d5b26cc31b89a08c77076474c415b9232036c0ba8f0907261ab40ad863716c6133c25d82ef05e20bd412c85cf0bb209a431d808f199a298c2fa82c104f21af435b86e10d862a3414d8b9f03ea15ca31dc6370c7630d40f186bd0d4e2054561c33b15852d8e0ba891902b61ab41c98b6301b61894617808f199a1c1c19b875f15f530be0ba8f090c4a0e4c61781e3187a340c3af85bf0b8628fc12d827d0d7a1b84546856d165530be312875f164d056e356839302ea246406d815b09760bc412c8269185e023c6668a6f058209e4609cc130d7930be5948c2f03c61af4353897f1029056e35683931232036c0b3815b1a8e023c6668707066e2bf26a3cb2903c60fac1db802f003a0c7c07f81f11d4225fe19d8aca8d5b0e4c0ba891916c6036c4bf8d47099e12ec178825904d21ab431b899d12c60b0413c86bd0d4e078462946ad935225a419e86ac9a8f05d448c839316c625fc06d86251a8e0cf461e875f12ce096c356c2c10d5a09e2628c18d18a1351e312875f134d34b62ef8d028e0f036c1e387010e0e1c34349842515d20ffc09c84c692ff260c4c086370bbe3c8c4bf4b6381b618e431a8ca719de023c6668ba5099e2d8a666c1e3067a3cda5b1c0db187a29bc6668e6302722d8c35f4cef965230f429281e3185e1af435385870a8d329e31a80db1352260c61e8525067a25a473186bd0d7e1a9c3748f2a9233246454fcd0d07af00bc00e83d6951b149c2d18590923305d448c8a8d099e12ec17782f10b9e2a7c74e4a8d923218941c9875f142227844af833d011e0f1c38086f703be314a49cc6391ad924661c986cb0a4a18d44b089e3011e0cf41e387010dee33bc4ed46cb8c6a284a0bac1750d96189448c8f05124a247e49186370ebe133c48f49198c6a3c1449246cb82ea3d2c7a4822307261b2c48c89391e9e2d6249cc2230c4a0e4c49c8a2d0ea21ad4546875f099e30740f18249011e2c3c31b8b08983b262431b8984951b261c58681e3011e092249ccf4f169d24661c982231e963d240ba86cb1e9e27aa365c2530d96238e31a8b5a8d9718d45878989151a2d42129c63513d905d67a58f49044618941c981751e0a094c365894d129e1d7c267863712791b2e78286250d96238c3af84cf11ca28b43a586f711ce02b462948e7923a18dc48c48e5928a18dc49c48e39236250c60e88de8d97189447588ed05ff1d7c267863711c9094e78281751e963d2416c8f0904a618d44a7425384460e4c12982ff099e13541aec6391b090bfe68185c5098e055c31a88e1123a30744a242538446094c26a88e711c615e42b888e884a7340c2e285bf0b86131c0ab88e711c615e42b988e882eb3d2c7a48d2d1a8e0b641118f090c4a0e4c0b380ff05fe0d7406d82530d96133c25d81750f722c7419e8c0f0c6e267c0f1808f194d303e4d88c2b011e303c35e4b1d963a18dc59846cb8c4a1d7c68189af0d962cba615c9b1185629e23a7c6c104f9094e06d82230726094c26784bb0f7205d4516874b0e9e1aec3728f31186b30bc31b8a3d185625fa617c983148230ae0f18c2384b609f24ffcb1f0c6e2cca0bac3930c7605d431b899d011e256e701862d1c0d05d64ad89a9011e380c28a89ff02e928565dd8637174518ee58d86371651094e1118d03142a17146178c23186a2fc451684c700ca0f9403d875102720b9c34981711856145405a81910c62094c31d4a158c4a1d7c68189a7164e1b2e0478bf086bb0d7450e8a1b0ebe133c50a435d87260d743af84cf0d9628b43a786e512aa0cf41e3808f12c218dc4ac495593c618dc4ee46cb942618dc502435d92be28441ae89e085ff351c16c82231e120e4c36580db05fe18e431a89b1166225545d747b984d20c1c17642ff81b6088c31c863512b628b43a587510d761bdc34986b51cc61ee417f84cf13462c84635c1e318a50bfe16e8d030b8a30bc6118c3517e2131c03283e502720b9c0b88c2b032202d417f825318d5256e4d48ba516522556267808f17e2340a365c6cb12aa18d44f18a1306bb023c19e835d145925564ad8955067a28b43a586f70b0e33ea60ec525067a28b40f18c1d0a952a360f1808f151a28b27a7c62507d60ff47a6c4cf0ebd3d2e015823a9e9334b47a4802f07af0cb418f83d69e930edc82781d5038e3d161aa85549e7b224413e4f3b8e7a1cfc36086e904fa16ec2124f3798a633a41e34db59b6a3cce31b863916b93cc619e83c29e5f18dc5d64f2b8a8a183c2134f2592a218dc49f4e9d943e18dc5054e8d9d1a3a740b58e069e47133c681415b8836056c2634f1183c230ca73ec33d20c5238e47188e7067a39f2786c6030ad93c2e312826918953c2619283f1076d3c1626a8f0382ae289a390c72114453bfe26e83cb07d610d4207840d19c13be630185769def13c42574ef587d633825e5c4dd069a2f2a778d07705c93bbe19d8b069dd70f343af4ee38dc228b2770c0d504f13b7620a80309db7) (ReplayFast.packedGroup 6 0x29142458a349ecf029c7b34ec187e6142a6eecff71bba3b047fa427184e20baa010c02101613fde8058fff1fed402e59a8b4b090a2b3a7ffc47f09162b6a7fdc3710ae13fe604280271d8d3fde57a847d16dd3fd659d848115a93fce2f485ef0bd629d27efcfdf140613944fb4fdf89da13a44f742ef85da0bbc04382709fbb021404382ee9fb705547634fd3933242cc4c8427184de09c40184e618a4e39827e2c5ed0bde293a46bc0df11ae06c27d9c31f076d3eb62f0862504de14cc2ee4fa9894a3e5616d861e9f0f178431282749f032ccc1ce83c29eef03c40c34ee187fe16ec770843a9ee30c1c16787749ed3077413b4c1b8aa2306c2ab4f67835241b27afc5e1132d3d6682681e89def102477b4f55865a15423c7c625006209bc3c74f53863e0eea7a7c6f90e493d362f485ef14f13d2e305870699fb29ac2728a5482b733f40ad8d3c9e932e2431b8b9c82b73a740ad4f2f8c0a14e42ee4ef589e213a45b74eeb85b20baa742c5d70b9a3a12507cec70b9e283a763c23b05e13a762f184dd1a053a160ff857699fb056c2f184d11a05301e35d86f704fa301c2a54cef8c6a23b2666c4d1081a10d4606831f194f01641ab4c918c061772615cccd1029301e19780d508752e9e5fb827e951b2ec45468ba896c71344206851180b6015c21d415b9e9a056c3128eea82b714440ad8f491b692c9619d8cfd153f324439e4a67866e023c6fd4a0f840215da4add0cb10291d2e31c8ba48a23056c7a4895b0bbe14447a68997079a1d2a4efc2c104ed2696243833b0841265e312902a92b7056c653851102b63d244ad4919923223b24adc6250976239469e84e10c560fac81a8ce1005e00740f8895b0d5a28540f18ca50676263e583895d8c6e2bd24adc6350c722e9457b89a303c60cec65248e592723a7246cc33d180d14460ad8ca70a211c1e8b386351e5d1446383815b131e0ad4288863712b6257406d8f4911ca2e1c53381e30806096c13e86bd0d7e1a9c374800b084623645d3495d82ce257450483fb0776277c017801d063e0cf4047809d03e2077c71a495b8c6e059c0ad8a0f134a2e8406d83fb07762c94016801d011e027407f895a8a230e4c5cd8bb9143a100c06d8c2b0d6e1afc83986e9095e108c2128511067a2ebc1fd8b30931f056c38381670fd6036c4cb86350c6e26bc5db8bad07f60eec4c78b2e932f1c1c0ad87eb01b6059c5dc89b1178218e45d783fb07762cc44c7c02d003a0c7c19e808f013a03fc6fd48e58726265c4cf8ec71a92263a383cf4d19de3d341fd8a9f0e0e18944728637079a1d7c5b18af51e962852472cf4d07f62a7c38383cd11ca2d8a653c3d71de92a7e383815b194e0fec54f8cef8bc23a1254fc6390c6a2e944d181e3153e3c92653c63501b6059c1dd802f005a00741eb809d03e208ec07f8ca719de023c0ee8df091cb18941e6875f11ca2c1c7a5c1e306763c92383c6251e963d341e687069e9b056c69e4f4b82b618d431c8a0d1e930fec69e4f378b7e170c2b64f31844628b2636cc6d084d3cae20086489e4b036c79d88149e47129c32542b584d230f4183860105a20b6415a4f0580360802781c5fd1ddf0b6c30d4ec593c618d44f04d8584b617e43244d4783f63d8a5e6ca110af6285a17fc5570aa60d3c5e6415b85fe056c26983fb0c4a1d7c6da4d0784b609da666c89104fd306e2ec905c85ff056c26982ff181f17846814ab9893e186248fcc1b0f390bfe0ad84d305fe3c0c1fd874b9a5a12ee1ae8f2485ff056c26982ff097634b45e0863707f62eb225dc6350c720fec5d742ff82b612ec26982ff123e1d2c55c81e307f6134c69680db181e18dc534825b04fa1af43538815183b0cec57a4c0f94f6096c13e86bd0d4e3bbc40a4b639a5a1ab23a5c0db07262ae40f18d03187a0c1c2df822305b228b43ba874b057e3b1255ccd2d07f61ab254fc33b15ed247e2698d2d07f62852472c6250ebe2eea17fc6350c72239448f81e301b62a7c35e86a705fe0fec57b4a9f858e09fa49ec2231879247e1fd89a291cb0fec5d244bb89a612ec31287078ebe16461fd8e9c897718d431c83fb14190bfe2c28cfc82eb0f1c674854a82b705d4383862502b60bfc4928635123d0bfe0ad82ff16b6189431a863716b21d7c2678b4885ff2a7c0ad81751e1218941c982ff11ca24f431b8c3d157214945b181e3181e023c2c8875f099e12ec52282f104b6173c60e87010789307635d827718230afc30d45918c4a2d8c31b8c0f011e1c1c6da84cf0c5630742c8862d182232bc61ac053013130763a886b50495303e5868f4d16112d8e4c38f4d18392ae65a78f4d168924f60ad83931e1205d417f88e50e0e2c3c4c48b51011e078c5a88b0f07d60edc017801d063e02640f88e3511cf0ce456b48e593da27ac31b85df1e4627a217fc6250c1636d431a8c3d099e27b44c48b51149618ac29281e304b617bc16185c70b7e170c13b82eb0d7a1adc17a86a70dc21b0c14d85470b2207d42ae857716ad056e0ba870702b60bfc4a78635129a177c31b8f231279236623c864a85ff2a7c0ba870702b60bfc3128393157223644738b6311ca3d344a14b6383c60cf46758c5291cf239c7a6891a91b3189446f88e10c6e3d3446c4ab98e0e18d461e88e1123a251447f81e304b60b0c50dcab918a5246631a88ea85ff)) (q (ReplayFast.packedGroup 6 0x42144cf82b509fe30f43dc82d902723dc43028637170226cc5df90b30e4a1bdc00544ff8c6e267c15a84ff1fb6277c50f8139170242cc3928bc10812149487b8a7a93bf12ac82e82ed05e2140c5c08a1f178226cc53d830905b21394204852503c6096c2fd81171ec216f477286c1052609da4cfc2b5133e3d24010cff902ae0084763499f8c6e0ad41d58b9d111b10345eb44ff89fe03f444644ff8c720eae15a8179142a0ad44cf875b09fe2ec45d689a1141614940f183ab0bb6171c2ec826f04d229a44cb89df163e3fdc629815709aa132c39a83931e121a845078a8c87570ad427f89a10eb6282c0f18bad0a4a2ec44cf83ab1fee277c53487b902722b0c4f9c30713e5277e12d85f51197277c2de43ab856a26840f18bad0a4a22645d8815707561ee47638b1f14d20084629825b0bea2dbc795873489ff0ad446586ac8043055c1768309105e13fc01048cb933e1d6c15a88cb04b2171c13488e50e0e18dc0f18a7b132e27fc629873f13bf1b044ef48cb933e1d6c15a88e50e0e18dc0f18b091e92232c53d87b902722c6c4ff8a6319092c6e183899713e716fc32948cb856a2c247a4875b11ca267c0bc825b119604e40a881eb058209dc35b89f320e632124f9c99718fa145465783f70a11232e15a8b091e9218dc4658707133e05e4176905d1d8e0c2400d802f13e627fc1dd835b1dd527ce1fb89f29613055c26a8ec7003642d41d5c1571d8e0bb41848ff9132e00842e283ab17ad2b0e4cb8b1f2096298e86a8c5293bb105429b8c90933f0ad46da49958dbe197a3b3c25b0586192464a85410ece09dc2a186148eeb096c1618d7e8ca70b3c3ba42b59a92355c32982b502f218944ca8ba114c62da45d28b45080243bc58d9089140a43e45c1839d09e212bc39290f70a4e3c0c5cf49958ca605e4312863717722d448778b2921f22e4483a8afc8ca7355c6a4865292b72a4c2124955a12e1ada3a4c74904f9194e4aa82b502f23b0c84490f90a0643343298b1d133e2d245b68a09170e0cf40f184f106a607ac7be4653856a2554761908921f243344ca895b147a258c4de8a4f148a0e7419e81e309e21024329881492b70ad44aa8ec3211243e44ca8525219a140c0ad81790bea07ac4ee825b03c22c242018ac312b52c265848b35073a3e124eec35312b227744f481df1ef12656292899516be2cfc52b89f918d617ec20090eaa19b2dc45d78b8b141a2d34204852516e2268c5358b210bf6078c12d90cba196314a7b3d0ff175d3b0e31290ee92ab355c4aa4b5b83c643ca4aacd490c6e0ad40bc8625211243bc87c911312aa2d6c2928ec3219a096c7b34ec38c6e292c12d910e96b718dc5828b1d16b62dfc761848122053d9e31b8525221e3d9c589907515c93d9e20185250c6e17ec23d8f67192a0e744bf49558c6e25544f651139632280c5b38a6117362d0c19e825b0bf611ec20085251929443e31b8b3d161e0e747b3510d9db2314a7bcc403067a0e7440a873520e612bc271815b067a0e740f58f78a20f1ba40e04f8589e23e12882c89110292b0e19e8ac2a207162486951019db220527b3c5fb08123d9a329c6530e693bae19e839d1ef12a7e54f8c5298f731ec2124c6b93f231ac58a477584d23bac3ba50ff97162c847988b4c9fb700ac7ed50fd812a1e5a87cc5df09aa340a6abc4df1aad43de12d85fb0df541c6371873c9ecf41c480e4d579aae17347b350f383c22582877c4e10ebd43ae12d90ca9ecf03c425284369d83078c124830104fd2f5e26a815717ae132c7b38ec0a1d3078c71182490d6a1cfa873c1e319b9158e0fd8562a1cb046c0c050dd8af630ca3fac4df02ae1fd286dc1e31a0d436624b864a9e630e7419e81c11d661c3c09c86e11e620bc2592c487164943568398734a1a70cf40e0863b9db215320bcc1790c761d6e13188b885af2e2c31a8f4882f30b5c15a85e105b635246228d0302f2430a16bc2d70eb54346238847307ea142284dc5cf1ddd0b5e13182d7213531e612d840318f1433652090751475255631b8955143a41d44ed50c38c3604b42e590b9a1ea154a85bc55100b607a285ac09b030542c605783fca15b10548174f4f9e9e407245cc2d5117142961f98c88a13b19d4373509ba0ba0a1284bd07309613ffe07c81e70511306e12d81dd13bd1d6e7ff8c1b0eb6154a31dc63b09aa303a841c3f3076d3e1e06a81809f030cdc832487190e21c9a7afc52d0aa939861678be08c7723947af90830c7618e47a48e61080618dc31c8707160e121c19b8f8120da1082730c63913fd18ee8418f5f20a23e1c31d8a691fee2e245d6825b163e0e7457a8337176217d484b8ddd1cc21c4474c860300b60c847d681e89cc32ea47308a8ca12f0e742108eb30e1e04e43708a8d0e223a643adc05b0eb518ee31a8b8b080618d43838a6b15ee40a412d85ef0586122c0e087090e261924360852704ee18ec5d550839f0e36d283ac403073a121c19b8421078641b636d870ea0a30b3c81e504b963e3fdc5c49023175932166428a2316660e745e0503d860e0c4a819c01b005e0d52624c5e10a5a3122642c403190940a6590833715ed40865a6848d15ad403653484871471402e12d85ef05353ffe2ec85331d8d3fde5c484031695358e6b189d91416121c4f54d639fee358c24689d09fef275424589e89feb) (q (ReplayFast.packedGroup 6 0x544cb8c6702f539ee5ae8bb117822c1c5999075173931761ce8e7a802b178400a84df0c56174462e855517ce319a62ec5e1002a137c31590df00a607a40e290bf104d005600a8c5d09c2319c2ab4c5d802a178431585d10d46155200ac05300ee014c7e285e10c56014c00a82bf21be07a401781c51ff231742e08ddd062617545d08135034a432262ec5d50c4212a45d083132192209c05781a918b9005600a822709c2155c02a8c1986aa14c42a94227a1be178431585d1077a155460c8226802b178400a8a2d0d4617442a840158d4600520edd0a106a900568ca90df0bc21c44806817d02ee18ac1de83b90c4617242e9839502ce0b3c09490e5002a17041cc83a11bba076c868847103520de2806d00d09c23fd2806c0530bc218ac0f481811ff300bc01586230d9233d40578d059a0a011a195c32b07693fd6029809a9fb7128c21e4a2f9fea12345174f718bc23dc47e9c5e11dca42b20bdc6250bc228b4010852f0aaa014c0f4817b20bd3f161fd809a9f0f080c5d04f8582ee04da7bcc3f506e53bae77589b298bf112462f4f7184c233fa6eac37d1ba93d9e84184ca898f054c2634a2f945e28d42448a3881cf40bc72f80e69e9b181464a85dc81cf039c1434f318b022c02628c0bb18a13cae0ee91749dd72f041148abe9dcb181c75c4ee392ea12244b84ec38a5e16848c985529cbf09941338030992b09ac64a46a380aa1a8a6bfc97b1342121c4c34d57834e04d267dc413161132be4d1899b09ca264a64ac26d006132161f783fc98d735ac2248dd88b6716cc2104bff89da2d925fdcbaf17db2c841ce8b8a97af2aec2d18ab69137226c44084e510c92ee6303841704da17725b4cb69167f2cfc8104ba18c0e42625cfc11105652e6e077828a970f2ffc2544b6da01a29225b4cb0716ba121c5d84b3f8916122457b400180ca000259cc11517f52c7606280c70bb927ce2f489f296371b240bf4b0989aa1312561c25d04b6289254fc1fb175129e62f58b7a82f705ec3154a2d89b618aa50eca1d091611fc5704a1d95a6121459c499f8c0615ba471cebf04ed0ad6312802109b6335415a48bd9356078c50b4767863a0dd22a0c01310350ad6828875b117a1d9c15a88e31e9a18d450e89b114f22e6c0f1825b0586100c2a048bd8042136c312872714591d9e01084db0c4a1c9c15a863520a2008445c8a2d117a1d9c5308f3107f629023b3c021133e3cc4201876707f6278a4cfc99b1406078c161825b07560cec57648bd93da292c4c482c304b6439c2c28ad690f71da430a454184ee1afc2a091068ecf14943b3482f8c0a15ba15ac02109b6189415a87278b8e18aa337c33d133d0ad60108ff9056a2a34393866f117a2b0a337ca9f056a2a34393882f1e622604564833b03be19ba417ca8d056a1c9c010882f1ff221ec561c3f9163605440584a9f856a2a343938021105e2d645868b41073a2b5419c83c30e021bdc2c48cfa905f13e4417472789360082337d10103810ad65468ac30e4e28b415a8b7d165e2f045cc8401067a13c4210870920e612c409c8b1a856b008426d8525161222e415a8f31067a26645b28a9f14010ad658b8b1113c20ad427885f30cde414451f4b09973a3cc45994a2d80422a3426d815716111c9e5468ac316762d645868525163604e40ab8b41056a0e7481187250e4e1b845168223187a292487b88b913d52c6e01084db16133b1c0c1801b01352b0e01084db1a592a7e20081e3153d2a361fd80208cdf43dc12d87250cde12c437481391f0e108a50dc2bf050927ce2f985f514a5267e19d8ac889ff0cec27f488d867213fe2c48cd2856b100c2048b3a82f3137c21b4021804205e427f82b51cbd1dd62dd8f6889ff18e401082b502f22852010c2b500421c1a1d5d10504ed0086010888d0eea0eac27f802104d2171c12c82b50c6a36d44d18a6b132e078c1618a1b16411dd60108263056a239227fc77509fd232e0f18f3d10291dd631c8774911b137c2e38d028eeb0eac84283ab09be1494010826904b2176c15a8bd7111a259c4c889990bf6102437d87250eea3f4a446c2b50042096413182690a4a0eac2ed8bd7111a137c0f18c070e4a18dc7a48b81203a3a741ce89fe911b137c4e289f50bf6280420486fb0e4a42cc3bac139210d008601084ff856a1c1a010c021210a232c31a852509fe0084446899f0eea268a4cfc2b5187a1ee4111813916e20b5c74e840916420e745f690228eeb267c0f188cb0a4a13fc010888d056a3f1431a8b7105ae29ac204877491970084842899f09fe0ad44d081e3004222345c4852516de10244f98a690bf6232a4f9c4ff056a00844468b8916de102461e87b9044604e45d88ef51d3a12c458f8727073a3b8a465c25b11951e2e30185dd0ca714dc3c54021856a0084383460d859e0c4a010c3ab133e13fc15a852513e6008431a8db505ae18344d18a8d0806078c3ba865314d500864f983ab09fe008431a8a8c93e714941d5899f09fe0ad456186351b6a0b5c7b38997080627cc53587678bde1d9a561c5250756267c27f82b502ae00843dc8bd71f8a0ffc31a8db50ece29aa546cb4d141f11fc5b8499f933e18d4507488d80422232531cf2f00612636278898c941f13fc45c8a0c93bf0d1421d499f89fe0ad445c8a0a89ff18e427f4653860e181c32944ff8756) (ReplayFast.packedGroup 6 0x10d2843c3f311dd41be0d19086a013104c195429b83f6097c14d4d6580be01840328d64927718dc49d4fbd8816181c08884729e03178c31184d10c55235e05d818d11ad3a6e26784db02bd3a46024809a9a0b341418f804697a7102c5e94e8b8f06135c24a805908693a06831840120dd389617d825f05c132ae2048caa9c2704440994d6f8a6a167222fcd6f08be05b47804d7b89be10ea6b9c629030135be0b7845e950305bc0b48e0e94fb08a453e839d150135a61f683768a8b0ce42a24d559aaa3ec42ad8fbc9aab157c2ae9008892312446f9471d8cd61bd600e90388d933804745816b1d351246740816b1d21117e71281691c2510ae0ee81df142106de034851f023e240c60f4011809a3d62001d15f213e45c400184d70862178c31585c10b560e041b440038bc6000c00884d70c5501b661887a28007457c218877f087e143c8b280b5036e1a6437a90ed1aaa427c20e8003010a32043d48d690c6a1242001c4d722be10c428f877f09f213f481d831d07de415c036850f22ca02d40db869722421a648768d550856427c2f186c901ca022c0c1877f063a0fbc82b806d00b202d4018871d031a10fc0828003017e02441ca845f209a35cc1218d6e9ad335a46bd818d0f1f02fc08246c980b2030c3c786c8a2e345948af917101e246628b8d1651aaa457c218909f026a03c416d8914a2df02fc0a54d55a13e33543128623206a011c6aa8826a2db375c2568dd2a12b12142f6858b058e185484a8f68a2d70fcc68c4d538956057a66ac4d719a90c8e191835683a7074c11c43959aa60e528b4c445091d459e18d83df06cd459626b909f02d6457c218851f02ce178c6818799072a18aa8b1c03500e9457e84f915d8f06135c25181370a3e04bc21b82cf034e033408b4fb387d63eca8abc01922ad0b8e12f82e2a2b702a43e2850ca293016c0188349229145662a79148a2af00b41ab41cd839a08020d5c3f1064a06aa8aac1eb014a454613082c900ae0a1a8a7c3e90b5d45361d889caa297036c3ce41f1822204d209ec05b027a07c28a4c05b03e1451e24b8618a28707fc0f4513b9cbe00c40718286a26f44dc4c051398a6e0db42b950c9859609848648f8681fb03f484751378c6a260a89ac3f3076942fe2f290bea26713cc0a590cf0e5944c629a856ea25b0b243364ddf8c46377a893c05b20193e1e1658f86a24b40d442f5077a0ee12c2232c4ad1e2d117e232845f03a543ae01b80bd02d202dc0a590eb00e934861f28d20a2470f7c18d8364a23f02f40c5814a84830e241e0824083ab431411c81d50b3544762898191060925ae0648678811b22dc4b5808ca237146c642480b89a2202a378c70b0de144668bc911795262f1273cc6eb20a60412722c01310412e4e26f8b92913701ac0348e4490af1f8444d84ed09d2215a406cd37101a13b44104c11982239e43f04c118c721f8244acf9d111711247d1485984ba192234dc69b0ac9204626884c48fc31f8400988108fc3222c44a91171a92204442c8c110bfa1f82608c88b1822225288bc2bf1116211c44a511399ee07ba127c195049d24c605a8930a16b133c85a4c2d89a230b265bc60105a632da751c0611d451f6601e87d8a21f06340bd5107a1420082882c0db22f1440e02c8354989f128c62751018946147a87fc59d0cc215da6eac08301120f6a6e5cd5b1b9637546f24113822611cc7bc84709e1b0dbc78650f98a620d242a850f797022c1c23e8b5c983330642ab42b78bb2172c15b50eba19e195a872c40308492db61f583fc945f28bc5b64411881a10443644bff8776011a136c26d0d912f465c385db1f0d2c6e77a8bff17110bbe2998b1a82ab00c40aa82ee94f32f4453c50d59f1637941068fbe81cf079c07350cd83d243260e28ba0a17f098462550b78452091285ac4f9106142ce7ba8e5d04863f1a856c05703d1344e1148f2b1a26164a850c625145942661b18b808ee31b043b886149d73180c75c5097810a021c178500d81124032843c1a905d941d63118c9519fd412e1f7850aa05315c44cf864299ff104c67f4ffb933e3fea673c3d7076d2e1e5c38ce6a04314bc74c8ec398aa167250dcc1717b91bce11482e0850714bc2a990231d85005600a86f309b60a0a379c0150de6137c141c5e10c561744681902105061552379c0150bc21bcc50d8d03050618aa7fcc1c7047d0a0e0c181871ff2456c1418312839317640e490b69f97098c1434a1ba096135400a8a1b117203bc16a826702fe0c4c5fdc1a10d91286e82584e109aa1bcc83a80ed03d2464c017807707760d543888a1b1cf618e45568b4d13462fec5d7902904523f2a83ac4d509c2412c379801502fe462485886c8a0971d6c010852f0de601dc8c9902380b61542379c0150bc21bcc681862b0ba21554810c8450306061c0428ff90186456c02c8047201b0c7c0184fff87d60ed262ec2d51735286e31b8635175a2aac4d08a0b1fee2c7c5d48b890452097462e46f3802a1bcc50d4b1b803600bc7a24a1b89c213542a985570a6241841fe8355015e016458d46f395520082113c1fb168d002600486f282f702ec08240778a5e167200ac01500ee178426f80fd0c56174c2ea843b1ffe0d2c04d4077802a05ec02985e100ee18ac2ea88b882f700540bd85e10c56089c2ea8a1a82f705f460140158bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff209dcdaf1952029c6d78087010a3f7484d870280f332640c2821d0436085403c8805059a1f4404287b91fba1fc417a88cf04b617d43984079827623040c2821d042a009c03c820304022f1c266413f9e560c0485b413b810e35cc454857d1ade22d203cc7a3027604fc03c8083010e021478a8e3f02d63cfa09fc0890106021472481b91e3904ee04180851c8e3c6c0b58f4280f306143f38083010a01e470782df0622390a03cc31b07be163c116822b00be01e404280b3006a3c7c09d813f0f091f9e02f8089010601e404380851f3e390478b8f9d1f2202cc01a813b027e0f7c18d822b045a1e120c2c7e71b5e061445a8583103d10a60b68e20830b06143f388191ae6178400b8087004e02143888e99065e07640f48daf0f720b2413088c10f6a20141438229216e03541dc86af0c563124386842907fe10944274819a13e1c42400c1e90bb2154a3f3c90310321f9c0538087010a1c0c40085cf198d200601382051146157c40045439be2150c6fd42f9899e132a0c2c903030a0be46a18daf1169350e0c287e90af636bc40f47e99b5e22a20c2c2f9030a1fa4400855f198f3bbc45a4801804e08140448d9d010e35546d2855b0b3e22ba3f6c37d1b311fa62e585cf004e08140538087010a1c0c17987e9117620043f648bb8112021c2d04801915e2324400855f05f6365a3f4c2a1004e08140438cc71a8635542af87e911760bec3ff4d559b26163c6d24d439b52163c6e24cc7804e08140448dc31ace36746aa82970fd130260b581b085f30be42664819998e15c23f3cfdd195113364548589103d0b3604380851811061616682f9010a35dc0418d43030a32043d1816b1b050be62fe861b05a617f40438027010a08042b985d905e20be2166c819099a15f47158017004e080c6cd820f03f636343f382cd03dd13362be88a8830b233c45485ab0152029c0448029002e021444c84cd030a142426987c5106a0d6c427833d1b8d13360428d770112375c8b684ed10fe218c20984cc9c57186c0138601040a228e6ed855d1b3520664518589103115d626e834b0aea2f9a6b9c08701121f6a674c6471f96015c8c04c7d8c6a2dd262dd0df0259310e31a89da966b2cd44f54bfd875a166a59dc63913792cde05d819b02092cd619e89e0921b171c84b8ca88ca32c3431a8b0e808724342f085e30ca2107c02191a71a1d1f6650281df12b11d1e4fb863513e9010e2ef85e50086178c6b140438ca2107c23c80d5008604bc3148b350fb2061c6b98747166e17842f281eb0d46329259bc5e1133a1224715499d83c207744ce47478e8e31123eccb350086194459b847901aa04bc3a387d8966f194406d8b3b0916242a59ac0d508f2010c167813693cb0f24674854c8e8f043c8c580690c52147c27d80b08d8b18dc53d46b98b7209da344ca690c6a29aa328c47901aa010c09785df026e1a2432886b90bc63cca35cc101057e170c2ef85e30bca2d2c59a89e923520444522825b0bde1ae414f81f51df2089a328c68908f20354021812f00d2040409b82bf121a17842ef85e30bca0d7c4f2810f0222462c59b8b4b168a27a452285ef04b6463c32846b98d721b12328cb47044e148c2b2829f0ca21d1a59bc517192527962ef85e31bb91a2623c80d5008604bc31485e10bc6179428f8b3713ca2b34344866b05fa00bc00e81ef179e0e2465246898a1e1a2259bc47901aa010c09786290a3e143c2338689808624346498beb1a3600dc05b838300ea1a2424741b7816e01d2021c0d5008611e415f81310c52177c2f185e5036e37746b18111058228ba021c90d0086107c84f8d0e921f05bc05647d98bbe178c2f28d6301b638b449f848b121d010e4868c9300862ff448687d9023e33c23ecc9e5121a11e42df85c508e2437c60a8c5b016a321405d83bf0fb127962f085e30bca2cdc0f089e497fb31f446b8c9f023e310c05d910f0cf619d486f8bfd007a05bc06f48d78bca17840f5471991aa1c62021c50f0086235c63ed0f518f9235e87a90df2072327c5fe8033023e02d40b788d71885010e287890d0086324c86f8cf1182a047c05a816f11ae316a8d4c5e10bc617945a281e113d1469e1fd835289df13bc89151a58c6a2b5a8d1d121116d46860c8805c921f2b3c06d890ea33f0f544e1519d8a46361259dc5df0bca2cea8cdc62909fa147a8cac0db12292cee4fa85df0bc62cec06d892aa31b24fc06d8b4a9c5717942ef85e31ac617846bf81e3169e38ac5d1518b8b8e425c150490d921a107c8c6490d921a462c2f085df232a2dcc2c48ae2a32b1784245858715b9462e2ef85e323162cea486c479121a46342be85870b1203542ef85e51036276440f8aff01b62454314818721be04bc0878f37231f0dbc058490da31a03542f085df0bc61794486848b090e0e345088ba301b6250c43b90df07f60d4c5ed490d8bc2177c57d8479231a035431485e10bc617942448581231e4654233890d030e437c097519588f218a42f0851f15dd463e2f085c30b7e15b457c518d8bc2177c2f1918d169e162c568518d8bbe178c2c3858915a9462e2f085e30b0e2cda8c3c25d230708a41725181846e07b22b1c5f90ac545fe061867884eb178c13a517b83c20b0412d8cdc839f42bc10081cf050945ce22a86428ec3006c3b0517180a202628b2c4dd0696) (ReplayFast.packedGroup 6 0x6b46f740059c0e01c408580c91bda01f41538195021237cc03180cd0ce21a14327802d000a380c06985610369034e31982f5021237cc06580c9054e00ac8a7858d0ad637d40fe828d037d00160848df3019a00b43a28dfd000a37dc10582111be243d469c4005821237cc2b08063019237b403e82a7032a442c89f9109023e048c0028d38819b032c06483e907ce0f8c7018dfd1bfe034c0d540719c0e04246f98063019200b42ac80cd0c0618140df807107ce06d63358dfc80e316342ac8e071bda065403e82a70ce201c4342867f0b5e18cc7019087032a00040da41bf819237b417a81091be6032c153802b0ad637d4127828f1bee047c69c820d1be20b548c440cd9c0e03246f6819505ea04246f9806300fa033406582a7017200b400c802b17e62fc42ee85350a5a15ac6fa82f3037e0b7c2cc8717046a163c6ff85a900e234440a781ed095637c482481df1c0618cc55945a98196032401683e907ce380c6fe80d30cd5166603e82a701721aac88a8d112322053c1f383e3095637f482c8dfe8ad70bb411f424f832a0bd4031807d04460b7c0fe82f314521a7c8a291b1221616a41274109821221d22b4c5690ad61772153ce0710ba0a9c015859911de080a2ccc2a70056080442e82511bea166412b8df910f20a9c01582af0ada080a43cc025000208ba43ac02b04012176153802b04020a9c70382511bea382c12b83071bf10a9e6f982551c0d0a961358e851e5d05961f780d190ba37cc7028079015700045fa400580ea00141b34001800237cc055885d1a7102ae7028001001308546f94001801221d400040098402006c81c80019c0a34e410d821d1be237dc85782a7054a37ac6f78e071a7202dc0b28ded0346380c1f488791bf2062405580a700be2fcc5f8821b043a37c46fb81c5215e0004855828d05520a8c6fe85690bba03444208dfb237a262c0048654800302dc0c4838508920f9400082571c0d059643c8d39115e37f41f388ad02c922be69c88af115b071445648af817e21e469c816507c637fc4568325031202bc05580791a722fcc5f890af051a262c6fd805b2076403464a85691dca0dc20b2c0bf00fa06240b248799a72094412b8df51bf221e4456c21b1be1228e146820090f342bc1868c54822f069408b4875a0723814167804d10df37c410c8df6836b142c28781b51bdd21b61888df690bb40e40268df1041e3812424c6351de9210e01f866a90831ccc626483f9e0a40e2415c3cb1f65048e08f81231a720e0c700481f816e37ba40cd0f51be2047c1058df68deb1bd481b480f97c645da404cdb508b7239406d84ba867f117c19f445388b6114c2ee48019366268c24489888fff1ab43fec6350fcf18e44d147df992a2fe208ac1150c0e11c2263c4d5098d1f761f2807f04a2317a3e5c05b06b51f0e02c80fe8f771ebc7ba8fa5041a36fa3d7c7af042a083c6c447af9eb6086c6ca47ad840e1eae0e68d6e8f531ea47b1821d1b0d1ea610b82191b4512e617881a105d505860d184b902c11e1e0e481ea85330a647774785819e057214cc2990bfe17341f790470a1642c40d1914c8e63129c24f8502859b305c1a942998a363e5203cc0790f761e1416680790e620a6440447318fce1e1214cc0790b1608a43088785059a32a43988d4d059e0a6404380851e42050c3c347318f0a0b3465482cf0f5235cc03c8017010e009c0f48e990e6222bc3e587ff03ba0b1c1148f64859b005c01382cd1002425a3d4c58100f113262058c9085330a641808d4d225a0b542648079002e009c0f687ab0f5a1ea43dd47ad859a20223d5cd730f591ea603c8083010e08a431a86110f5220e40478e508993132403c858b101d0a6614c87af0f56005c01280ff09aa1f723d5c2990f5e035403c87c30f5607643ef86bf0dd21ff40f7871110311ff642080d500520cbc753886d07f6440a3d5c7c30532035403c87ab0fbe1eac3d7884100f2021c35e86a7107e21bc2bc88751ade21e46478c5307f620aa3d5c7c30f5601e40f1881f10dd1ebe03c87c50f5e005c01381e910851f7e73187fd0fbd210e3e2883f80f2207e74c8819903221d23fec08704fa097461e87fc8f231e4423f848910b91e4641f84831085132626983fb09910a6614c80790f221ebe2c3886e8f23020c042817f05321e443e180790052005c30786390d9221b41fd84a30f5620ac407835510821ebc53348198afe203a14cc0790f0a0a6431a87d68533020c042817f00f230c43e287e70f5e02140418c610532163c74647e79ae61eb403c47af802e009c06d84cd00f2160442447ad8c6a23223c2c0790c6a1e144564789880211fc21146c98f121b223c2c0790b0a209214cc0890106021414c87851e0e05bc70d47858112020c04282991d111e0626e834b1ba91cc603c85870b021eb474c87ae83df005c01381ee899b07a474c4301859a32a203cc301191601e40148025002e009c68f80a9005201e41b885fd15710c0603c80a900520c0424d8370860301e418087b507f620d40438d6f1182020c0428c810f46023c2668805045238440a1873110fd133601380850f72425c2e785d909991cc60548029010a42d41b844cd840215ba180c0790052005c01380251a3d08b62e785d90ad904ee04783c880f304ec03c422b8f0239fa0dcce1f1df605b474741858152)) (q (ReplayFast.packedGroup 6 0x43b43c74c4da0c21f0a623c40b10bd30c624a87c8984b1764084429784ba0a5a237c41308dd20c619d819488df131420988310e5211ba60bca9304f9045e22c87291061032e065811682bb05742654c098c6a2dc25fcc63717012fce4f985fb14f52fc658d8b9c97db039407a80309197062c465423589be08d25f1c18b21d516be01d85ae8993178c2644ba789b61f225c9c3df1c7116362e1858c93bf13744ef4b85839645625b0c49d23352d6e059916295cf12647de4ad98c0644e255cc4411a4129e60b4911e8bd3182c2f44a6788163a2a531c19f214d28a626b8fda8e7302ec39c4a09894630924c5c27316b5253e3118cfe8bd317a453c42c38586402a135c26b1e5d240e18e83270875238e56c8aed09da2b9a408c40b210a20440af48cf80ae422a465c0b518111e3e0c9878e919342d43b148af8b9a328a2c6c5cb0bb217442c648ad81ee06b2451d071203522462ff9146910b16242fd83630a4607ec2b2429b8bf20a6a3f5c7eb1cca2822440c203215614cc2a94879857a092a43ac4a317251fae3f58871894e3e52437c4d7220121b61a5871090bb160c0fd8fb690ab1c3c353888c903f036c21348198a8e224438c47bb89ba10d23d4d18918e11d4e2968c908e8b08dc0eb471984ba09f2084c10905711c5e748812c8dff0c1c1348be0809b0444851804d192a433237ec25f0db11ae6864912c8d57078c39b90930d72151a350c11f0bae453234fc32f01aa232a239c2d318dd105623984148d3b0cf43414685831a06c2341c25d11c519c606988c719d915e62bc8d7882bb05740b181a30989193e01f83708c8b00ac017903305fe0d62319c2d50509184e16a8fca86d70f94224836a8bcf0f94289844106ca1c6424744f387c2144c27945af871244748a081b68b53060c02881808b33031c76e459589f60fb423a457f8b262154170450584c242fc53144978186057a11ac497046a129424c8b80846b125c26e8235094a2cca11ac497046a129458342358a0a125c26884d7046a15fa2c6c03f06e915fe23c857f094a2e745df839d09ca10247a79090846b141424b842d09a2135c2bf84a5173a139411a83390e222eea2bfc4a51761141624b84a51781125e26b860b0e0e134426e84d7092e18e45f64497892e135c28290d68ad707842c38ba68ad3161c57e450589ba135c28285678c722c82282c42d085e11e431c85048a87088c61e8aac8a0b135c2828ba50e222eac2f5857f0a4e268c04783c50e021bfc3b586a10c2a165415f8229155a3f2c1638a0c892f253c26b84bb09ba24742688937073a135c4a0842d08f2125c48b892d0812139480e82350e4a0ce437c89450e2242444a545058b0a0ce42928ceb0a8913d658d8bb088e71eec10987a8882b1eec3d48211041636421f4c02f04710a9e0f082a704fd0f9e29e811e86cf00ac00c81ec837f18e40df8614869b2aa402d875686473d8410a8d8e85e723bc6b790411a490b2e310862a8547454489641bf8bd216d42d88b8b037e2e441518a030b0e07841638cda854f22442a442a38bce17a42f68b670bde29842f58b97037e22044428111093a0aa40ff912d054610541b6847285470b2c151804d80ae013409942a38062038c88941bf8bd222142f58b970bde29842f68b671102179c29682a31406044424e82cb054e0db433681e7037d0a9e13084730ba63f4c89642a3864617a42f68b67093a0b1c17985ef14c217ac5cb852d0bc2221444085e70ada0dbc576858b054e3fb41518710854f17a42f68b670bd62e5c576836f06da22142f78a611102179c24582a71686016c151840b192a33cc2b443238bd217ac74c8b9685e717a42f58b970a5a17b44cf8b66855309841658ba0854f122c153840b16850a9e23c848b10be2d0a151c2a303fe43846828ee510810a5e0f08cdc851f09842968f711d310a265b084ed170909b6134826c849f0d8c2b34235873a21c465541fd97ba0c8c2cd41d184ba078c8c38229192e05b413e41bf83ca44ea0dac40b22c906b624c8be8832b036c698842682cb08a4712412388fe39f208fc3b10b41025626f8095069a0f6a068c62504e902ae1e88f5280d706840bf4009879e345404d400584c60a22000ce0500f200040028df301560fb46fe855b1c0d0016000855d1c0d00060688d39000201ac004400180f2034469c800500022fcc5f88215043608746f98df11bee2fd485781c505520f74151881f108237ec1f6877b1bf904260e8820281a3381c70280d10ab2156c37a8dfc81a338140688dfd213e37ec1be81091c020f9c18b83670dd61a046f790f50a86059470184410a26124c3098df7023e11d456f8f5f15b90426702812b21ea21ba068c3ed01a1034e2978554819b019c3224071870a311a00fc19118b100160028df3005601c400f8559040501c600280711be500160028deb01a60a5c0668df881a721e46fe8e070ac2007a066c0051bd60a4c436401f90f237f40028deb0172007c012800101620fbc1f58e03020e37fa051c3ef0a361412038c02b114500160028df9021237cc03888191a7101c6108886c800b03246f6819505ea04246f980cb054e02e400f802500560004703800501620fb41f783eb1bfa380c6ff85610c6612b403887530dfa453c34e858d0ad637d2038c3ef1c060fac6ff84ad01463444341814b09ea) (q (ReplayFast.packedGroup 6 0x245c54485ef02861024702825f0d9a1c8c37e82e5096a148429282230726168458241718f0637fc62380d505c61b4c348800382e2000c0b9459590de37dc2718aed0286102454b429da1ae2b5c48b8afd0bde380423c847f15ca0fec1a98acb067a0a7417a8c8313b625f406d860f1da50a766ff825f05c61b3c35d86c722960a744ed810119060b542ca80b103423c9a700c91715ae17bc70082f51c0a424c8a58c8313b5380656b89170bde3804702c7691c07161c30a4e01a1261b34385914b05c6276c0a18dff0bca2bb457286231cfa409c5654dff8272050c85a8aec8837106c6fec635058a28ea6fdc4db06260c3c0d086d987f6315a20dc41b0d3b18d486b441b883635e431a85ef15122bf456b825f0b0e1b6423c88d905aa0fec4ed8acb03c21a7236cc5870db2276c0f08d668db3136c3f08b050b0e149430a87d30ed22b2c36c84031bbe2bb26fcc8e309d213c456d4df789a2103443784a31a22132c66683b11dfd37d631b8aee9be707348144d978c6a2a226bcc6351475357e31a8afc91b3320446c8a5c9a7f097c1148d16878b0e4c1e24d3784b615e22c0c58115f1345e1ce840902863bc425a40238bc6137c0114cdb8286255266cc7f3086d332e0ee81df13ad331e12e90e6992b2a1c60f91528feb33343fa4c7b81e2137c25181870d46371260fc9d903c625ea43ac1a10301106e26f887501e2128c28f84bf030100160af849706ce0012009c0130835106600984189823004c66c4bed802635e25e4c01319b528260098cc6919f004c46748f580262fb2026c013009923660098c1e851f004c1474645802619122ccc0130b31194e00986528f17004c3c5450580261412452c01321e1210600988409137004c89347df80261f7a43dc0131e9921ce0098bc890cb004c75d486180264522138c01304e1215e009913a82ab004c0aa485180264032425c01320e9039e00980e6908b004c47a48378026397a419c01319290bfe00982fe905f004c6654821802628220a0c013028107ce00981f2901b004c8174803802640c2058c013016100c600980308fe7004c80f42b589b60b2c15a47ef95922b8c57f89150bee148c63d47e18bca0b2a3e9c8d910f51f361c988ee8f6f14d487f47b198ea365c39f47a586a2345c21d479f8132270c028843a8f1302644e1805301a519be56a866f15f50aee00982ba8a83465456a4345868a1eea10bc1ff105d01a626c8c9c80cf085c1088f6080470b2c01040138046004c69b85df1a92357c42b40239822004e00982bf1c4e11e42a087e10f12212c0338069025a035424e88610802108c38782bd0d4e203442280230f621e943f782c10f9a179407790270f3e20cc881888d011e229412581d910e51e9600982bf0fc21ec471384790a82212c0338069025a035424e88610802108c38986c111360c1c40187a50f9a077438c47a580260afc3f087b11c4e11e42a0884b00ce01a409680d5093a218420084230e1e0af442285e501de19b4813879f03b2206c419478980ce01a400982bf025a0354713849d0a82211431a886510a21edc3c482c7058a1c3c3e987f3057a1794077866d204e1e940ec88371037023c125480d901a18d4410480d9a7e004c15f881b0fc3129c71345418946389a009c0130a8218d472240139a920b6c03480670026129c09a4013802620343f04d758afa35d26f8c4cf059530162688c049bdf12ac1da41d18e6a1cfc89786b50d8207426f6c3391b8f023c4f242358c6a08d2459c8b3176a162457f48b38b0615f457d40cd85aa03dc60180cd1906423c4598499019610e687a812c82673e5c1088db0819b03dc16a908f180642040668439054243d4099443981ee300c45985db0872016c1338dc700620d2402d81ec9bd706040c38c450e2d375e31a8aac9b8f0994459483b8696137441d45498a4616242a44dc589be10f26bcc5e10c4a3eb475d472f8e5e0a7a4cec533038a154a3ecc83f0cd60dbc81c801700ce02c4185860c8e9718d43a5422b933a1f620dcc1b9045524a6497892909e225020dcc1b902de05a470649f99fbe35e44fc4dc386160c4a6d4c1110261366672e816f1ea1365e35a90b69b270fc480486429b1b023c0004d898c6a2b9225ec4bd07e60caa604cc0916dd361e03f807b0102394a66ccbed0871106e31185dd0833106c20c803098e331c43e185548a931a9c35886dd0a920e44106856498d70b4c3008cd887b30f644e14b2394161c645554b0b98d6379a563cac716160cec5914d83946a29941b18a4e9af3283427889f09aef13a42728ae49acf465c30a474d8bc61d326a1d0051f9a163c7fe4d399eda083c7cd4c5f98be41124bac48b091225d20cdc19103363b7a698c1df21e534960d283129a47348c0bf4bfb82fe061c26a8bfa9a47348c5314d21816e02cc7144d15972643ec8914d11897e1e640b0843698f7036c200833d18f51bc623e90650de20e3a2a2c57b0a46151267fd1650bae2f9a676c479026133ae20584990869141e2058499086a2b9c2838bd299b7102c0d6849915ce2fb418e8434998f3254018853d1a01158e2938562822b13f408a4ca38466323c37a812e9933427c0f84c91924a122c48b4c8f805a007407f4c61844635ba62fcf791d2931660a18403152d314e6298698952f41dc1714907939e241c06d8a9698a7) (ReplayFast.packedGroup 6 0x19a625686689ba3163c80c464fa1ea193a6d6cfed055a36b26a1cdb11a860dfc6fe466d8cda37261428265040210526d6c2111f7d193e4b2828a807f00fc827864e9aef04d469288dc95ef2bdc6d882131aa92bde10e821102663f0c2c78fba91c737e44718d7715ed032e14380cb025935566aa8d9c9b5736c46d5837d1b5936ae6d58dd10b1e37226d6cdd31bb6163c6d64db19bc236c42c78de89c03356c7574dff9d0636fa6fed011200e163c7e74b5396e62e3c2788bba948f291c0fd8b5295e72c1431b8af28c770cec31d8e769a0321cc4198d009b7710346dd831f099515d63c0857517ce039407a88729bef12a47d04dc18b6e10926dcc49908161eea699c6231a65369e6dc8dc10b1e369a17fc2ab101a0bfa6f5c60b002936ee2068f67101535fe0f08d069a7f09dc2da861481f714b426440e981f603a44394d0586fe36fa120c0b3048115b6296856c99b7188c83e48b38b0222ca5f9c5ed17e51916013864485ff0aac17f4c178e96285229cc62100d1085e29c8216855714c460b40cb8556032a4efc40f13bd15ae163856a848301041204c95832e44ca39cc0370e71191600d864489e706442794c83a18e074a4bac2611f0d09c64ba8d7e81f33f7413840e781ce03e24bacee312ea12344c24b3da006403c1bf8de686b701641ad4ad78c6a2a065408ae508fe2b5a540c48509162cf212fc25f2305283e07b8782892306a418744898d82306a241c4830912283a0acc159099510a62488a8108523bf2144c28909d23ac2636cb5709122eaa623cd25062606a423b4c3194d6122452540f9850a0a2c07c8836974316dc2a546d98c6a271a2b4c4f910dd1406085856c8643036c63640138642004c2b485010b16041c36c869c94fb1ddc6064501820e15a400987111d321404432499f89be42140788dea922f3f8c1c28dba8f0b23d40d646d989ae3a6464e90af0b922f1a280c71106a2245a262c40b09a2131426586d90a021e1248bce990a5a267c4ce81e88393127446c40138b1646942b48e990e22182c00a810700260724432d0af082d004e08385691d322194857858b0c1600540098bc70b9232746bc869d00d2133c31a8ae512fa2c1448b8a8915da34fc56544178efe15c2009c1070ad23a640f290af0e22427c02d852d0bc201e43018ad9188e30c4009880d19c2105c41385dc90cb162c2b48e990a5a428c53e886509120fec31a8af690cb15a474c8711065e182c00a852d1742320a399c60b1b69196612e82e483931894301805b0a5a178403c81c903ca30c43998864839318942f080792312464c0e4878b05e20bac20981a10cb1320e30586350c721844472835d032a2ab262fc6350c7229aa5d0d0a31741311e1b78570986301e4116836d106d307e0948312982f0d1c2a84be180a6015c0c34bc78a5a15ba5dcc417022504561a4811496130d2c2a846cd96121ca208ac52d06a21b32083c1070ad22ee419083f921f201e4058811506e22f1a08ac40b092a04525dcc569020e2ee4190429587f20a525dcc71117720c745e34bb98a5a2e861fd8a7c969b1784310852f17712ce6634859c861b043418682b296530b3c185810d0565120e5a684831679044e303811294fb1544462855294cf176453348418bc201e443988410aa1299e0e485528b5712640da456d8a62317a282c99d17410e661fb80b0820f041c190c6350b163cc2083c5690c161c4474c805b0a5a18142ac828d00f215b4533832121f215bc41981ff21ea1b64366803105e6140c7a990431a0a16b405c863f06e20ab42d5810707310c8653387111d32016c2f08079064241842548ddd21ea170462485050391299e3888e99069612a46ee90f50b820f4c6ac456d94ce1814296856d07f9299e302852d0ada1c4474c805b068e01e441982cf17c20c2c0584a09899e18aa4aec02f003a07b20a9c4d502a6315a2c0c5870b1616024aac1d50b3d1fbe09887cd92ca04d23bbc40d09a2057406184ca8adb0dbc2b6476b8826140459c46fd928a26a40478b288ad318d42b446d98bc6188c20685dc8d9b178c3f9887a8a6f14e429b46c78a16068c26545378bae14dc47a84368ad3162c2b446a194ce0d5c623460f8186058a134c269060e3b543dc40fd859203f22cac6211411150666d917885cb100406d8c1708450b8e0b88b0714720b8c4ae8915150e2c1c57d82e50a8237dc575454184be0bec0a191610da61a440018ae309e2102483c40038f06125462380d500050b9648a825f05f62b541728aeb0b2a27642a0897b183e09f435b912f22c21ddc09c8223045242d458186a11ade1fba2cac2e515d6106e267862319390b9612f85f50286100c8b086cf0da61bec37685230a4a0b9451142e382e22c1c171895c85cb2bfc3e68b0285c705c457d8b07150e37ec16a89d9057e136c51c82fb192a04e436c41719bfa18d40b8429d892a311a0b8cd791952106c544829d21ae178c544825f122e135c171847902e20bd42ca8ae50f0637fc6238c3101aa147c57684e309f63414001868b20e644bc25982e50596409c4be8a7d1609165648b8afd151221bc0668df709c6276c576897d028610244aa90da82e311e448b8a890b2a05c45724595922e165454442e3922e2bf454485ef09460b8c3c18dff188e0354001868d0ed6380a171cafd15ca0b8c6fb8aec85c7)))) (q (q (ReplayFast.packedGroup 6 0xb1c36c40e581ca135c84f903909461752072c4d70bc2340c654915d01ea039443985528bab03d421e45cf83ba1e52275c4eb027516b619f8729025916660d180b08acf058c01582390b3914ee11d831105d50c8e554801284370c8c10d820f1b4113d617d8143152d12563db904111dd11ee5b98b8f176e32ac5934477984e167a236c49917dd10e65938b8f073a2eda071c0e301e600c20d5c1ab0b3d001613182f109720012133c8b901de0b54601826706263fd45fd4429873a05d21f9c5f903f615f434d800a879b0e4c3ed43af9322023c588439b933a08121cbc12521a90d9e1b1885c83f30d9c0fc436f96960cf458f436da1322c1a140c2810cdd0a2e1458bb686b3261c586808f12450c062a588150a462ef215dc02906b237520e5c2bb039600c217fc2f10972125a15cc23b09710aa65818ac9073a2baa147cd5711b90a2e5588229134d0a265eb8abe850f14ec0e5c3e90395039e748818680e7039c039428185022d3c19b833b164d0a0619c833b161909563118a08845b309c4aa41d58f22213c44c847b10c5073e3048b1c83970ebc2d0413593fe18d42b340eb8c6e2ea2073c289172e13945bd407385122eaa029cb1b09ea2fc42728b80801b0b5432780531a9a0032029c00d0eb60c0400682d500a6039c00e802d05fe03bc096809b1a4501ae31b86391665014e00688b900e62574180800d05aa098c140883700a601ac895831280d702c4035831280e73174006c0eb00e60b54006849d03e103ae180807305aa0034189849d052a04d2052c495053a0c743504073801a352405282d500e618942ea82850c423fe41dc88c7072e0e541cd816b06d2041c4a688df04522412052c2d500e617541428287001a331431185c90c42174c0529059039e0fcc0ea40a58b5a42bc01c4073801a35240068073225a4324039800d054644b40758c9d014a0f4c38840a5814a0aa2039c1cb01d601cc116823305562572116c2d51b91072e180807305aa00341b780b11a4a10a416a830100e600341b780b11a4a180c2f2822d00ae0a0412a81ed039604d2116c00d06da0dbc30185e5050a176c2ec87551ff501ce075830105aa003403982870bb6173c1fb81d5988e02c2039c2d5019a03ac6ef8301045a0a2c64e805701c60fdc1e683d30626211417f807303aa0b8c4598d430e0d095614085e51006038c12a428b801a191c14582850bb6173c0e78313188e44ac284422d801a0b541168287050a015c857828f005610e2147c5e505021664071878a839f11dc08e846c830b43e440640eb801a352416a800d0bca073c8968cf70546098430380eb047a0614303912d03e21ae414782b8830b009c0f6871112e903ae30382610bca102c075818504a910e630186530aed10a621c828a842b3c246b78c26839f179485882d506260c3c0e784291f96015c06680e300e6416c10a87068cd3404c6e88fd688a713f427d80b0855b0ab46a541cb8396114a2e0c4ad1bc1163e6e58d5b1d2638022adcc2717b900fe31085350991003600682d5007e43d4145400d81de0032214d12d0c8e0c3a1b5ca7b0c6e29a201fc03f00190d8626f84e106a50ac66af8afa807f03bc01f400d819a0032157c8ef1be635ba156c1b9041a10a2132cdff1fd90936126855d0abe3fa2126cf9d0ab63e9a006cde505aa19b401f80e301e60034039c073010e221c15d82ff1435085e7f78de704223f020fcc88700e5032e1058da080e716742cf80890575003616a864f05aa1794006912d050a173c13281f91aee080415784a8801b003401fc2d501960c4a006c28101c6015c16a85e50626416c00681351aee0ab4692803f042e187c6ed8ddd052a229403c8072842f0ac430f85c11b5a22cc0f28840807f0ac4156856f0ba215c410b803e801b179400682d506260934157c3fb08ae188c69e88268527190c413424d8502015c2f290af21560294157830b0e220fec11e9103208600a45fa400d823a0b5482d85e50952186c66785c92156003457982158c5604cc57b807319be08546d34133879a2db2039caf718c5003616a8ccf2156186c2e58daf118e0c4c82d800d0342125c255808501620f740f98d6907ee22946b2807322060c540998361049a0a4c10985831b0236dc6b08dbd1a820dac224818d016a3a8a149cdb11b7e35ac585829314a10d866d18da11b3636946ae8d550ab62dda099c133042a08446318fe71de63fc48948fee8267361c1b083851dd23d0c7dc8fb11f2634840c6813286c3361c7278fc11e8e3eec7cb8fc301660644099c58f075209441b040738aa201cc6d58133148e1f746e78dd91bd20cdc56341339b461fb46cd407380e608541088fe706fe3f82039c073070a0e2c7d540739f5e0dfc7db400d85aa333c855861b0b9236bc189905b0502038c82e87031bf20c4c65484910bca18ac85882ff09a60f341e98073026636ac00686690fbb16242c18bb28cd32cf43348d7c826708541088f2d167a318c3348fea80e7338c6b880731b5636843348d9c80e708740998073167a3bb47e187dd1f6d36ce34e898e84ab015c82685dd119e14c40f6424d849a09546d942439eb639041218f909bf344ac1bb4d719e363c641bf8d70958f15845634de585aa193a6edca1d16fa2d6423e8b029b5b36b46f24dd3857a206a15cc2d519ee09848aa811d0571) (ReplayFast.packedGroup 6 0x41c4c583c70c9e1af435385b28c9f45d413f9051120d16ce3c88cd2878f2624470833d01b63b2214fc10713da25844f18d31067a18e46698a0d0e7a1b94374812313ee0a7c1e3853788f20b3c46c43c7867a16cc3e9429f820e27b44f18639141a0cf44b0870b078e0e4c3548a03053e434a25ec63501ca039c89689a91426077408382cf1ee912561678e32872f178c47784d71a061edc24a85690c85039e073839700260abe29a82ae872f003407280e7072e193c3a586350fce18e45068b2114d6306c8bd86bd175e0af43108d6f044609d464b808f12810e5e00680e501ce18d4327866d097a128c1cb8d3109ae1e5437e8a4113c620e412d917b212a14dc5988b131ade02940e68ef88dfb0ce44f286fd011e23fa3cac4fb02e11bf62a689e50e7e1c2c36090da897b128c437896912c245ec4d888ef097a3334892466d8c9e18d40728a131352077463d809d0dfa38f2327c00d0c6a03943368d310f2a03941a9864f0f223dfa3cac969130626242f787d3091625f2327ca4113c62c3c565848b0c9d1e4619e88e68cdb284c53789a916a2193c2458afc8b03128c1cb40e781ca160433680e701ca033431a874b0eeb182c31c8c5f11ca2eac4c58d368e1723b404789e28e073a7c8b88e328cdb18d407380cd0cda1c0c6988f748cdb039c2518397013a033431a84d70cda457406a87031a621c2c3b8856b1da6148c46d477191da278c38bc08f1c791c2e4d689610a4615aa381c0e709460e5c04e80cd0c6a039450989a90dfa077471e466da13e049421e44fb89ae178c681439781e223641cb915c81cf0034072858101ce039427d80e70c6a182c31c8c5f11ca193c4d144fb8cda1d2c31a8c6d1a6230ca1cbce91024a21da073c3971902039c23c8a5d07f2166423f40e78c1603941cb88b309f6081c26d80e706d218ac6598cd1041a2faa27dca5d1a5634a481f439781ca1c0c1cb84790c1622cc31a8a810eea13ec27e877101610e5e30580e511660e5c04e851d0e1633cc38b470b82560da4385478b9316276a3bac49d07f218d43b880b1021e328c23a4771804e005c0128029104a347c81c8e00872f22cc1cb475587f202c21cbc09d072d1c5e678862a8e1704a43158cb3182a324c4878c38872f3fb47ab8f8b1ce602b40b7816b1da23cd46f1839700360812381c0e506a519b6305873f0d8218d4618880111ca436c60b41158bc2188c3e2840d185a09ac08a42d99ae6034c5a682d88b5b18d45bf848516090b0e24c82c28907102c24c8c1081d3175c0748d7a880f175c2e88c24856730f43dc8c690565101631a848281cb182c00a80e48227102c1a4811305b30d441a48d0085872f4c57381111ef215b41a4855481cb0b0c20280e5155211e420382cf05b217541678dc30b591016203800d01ca2aa474c8404880f0034161847901ca182c3368ddd022215b4203466d8586039456b85e9859e0c8a2d6cae70d723c2453e44078aaa427c20342c38c160054161456589be3dda0c3c4df059e03c40c0818714c61c5a23fc4db18ad0b0e74c82c286470444336849d0f990b0e00680e515520b0c20283230aae0b3c16c809d213e11fc2168433026d11fe84f832f0a0e1594218847f0b5a0d722b2c47f1fd90b661838c3d0f723c0416c82b39d9a0aca202c2cf09ae21bc283903d07de339c36c888116510b0e2ab82c30aca003462680e50c16427c2024565858640cc0068c4d213e080c55485e104aa3d4c41385e108ae04da262c6070816045c61284c488ff17a42b2876f0d6218d4163847e8db3128c4378a7d15151ae620584990c0e044486840e7824e039a337d09f025919b624e8da88bab18d431c869d090a2dc22b2c60b0ac9169631084d11ab1159630a8563858e239223fc9db143227dc80d8a0c880f11e46ee8c4d059e384a202c1370952044409642c3859e0392129c6351001066631085e11459039630580150332039400685d483330b14072c0e50332094c31a8a4a84a7066407282531d320bbc1028635013a2c3c49289890cde2d5a129c00d01ca094c0ccc2c3091606646bc432181b61012161c2c303323a641918321080a036c479833711e1101667c8ecb0c290c8620287690c2a16d42f5832111f11016849870b103e10843ba88d28587003436c81998332003449c800d033233bc191800d0332039417782c31d3208142f786150ed21c2c04e863513c625844ed8a191f02023c0fd89f7093a392a161c00d053f122c6214199833217bc191829f0c2a1da4849914b06b90a7e245869c833303940cc83230586034c197829f091611e434d863508062a043368aec833303941918199058718d42f786150ed2424c8a5864f11c106660cc829f8c6a32420ccc48b1d320c8c8a586bd0d6e18d436e8b050d8611fc245825b0bde2c040fd85270ac636142b282c3053e1694202840706ca066473c46a1899e12743e4469b81b6256c8a5466f83f607740478e2e8cdb133c3e4465390f21af2327c5ef0ee2306a072c0e50c9e0b1c00682c51675193e07286390c6a268c072869d01ca18d431c8b210ca6193c19180e50c6a18e43058c5f03ba306c35e917d0db612ec74c866d044207ec5d5466d871204ea329c0e50ffa3a6407283230c9e18e432986150ed2424c60d8c5e8ca717ac2f78a648c9f039400689388c8f0034304c2c50bab)) (q (ReplayFast.packedGroup 6 0x159c0ee84a08cdb14bc761463f8aea43d431f874c8c9f261c4c888df0cb225b208acdaf01da305a089c623185a04540894391881a0e422c6c26b0a0d0e4631185e316c63d62108c211072112462c687670aa107be1f8859a81970ecc4aa40678922019c0654123928a048c5094187868e0d3c419412381b62d42076c00d1b5e061c29f82bf01da021400b802501061f440f781e10f7220143278c810f4606e406a80ff0e321f1443786b710fe048c2719073028641a4431464f9b5e03b40c38c8a8c2345c409b45699e761532076c0ed07b70afc6e18754875b376c55d894d16fa19645ac430f850207461a98f7e81db061c6d780ed03a218dc2c48af483a3162458340ed9b5e23946d78187057e07446e19051016203b40f086ad1b6a0c3c5d88aab0f621c1c4aa839307660eb47a48ff706de27fc66990d30e6a3cec23c907301aa12bc6d48ef4861f1ab431b8abf0f620f6c38341d19b5e061c15f853f03d60c3c82889a1127e078455581d11b6a036c38c86bd0d4e307466941d1934224fc55581d10e0e19b44d0893f1556178c0e8870703c2184420684d10c9e27fc3cf85688cc32d5406d8948861f078425d8637061e3ccc06d9051157e1c6440c86bf0b6e1ba44d28b06861f414431b86ad03c214fc0f5830f0cc219b657385850459198631b85e309762c1c308840d0c9e37b44ff464f8c420ec472b914d11de17642e587290211184602985f18a063e32208d02508210ace18382698566181413445a9930e036c46f45858c0a35bc33091308a9307840ef89528a8b39dc2a4870e84d7102c1358bc88a8707840ef89568943050c789449180ce363a21dc50300a63b3a202c0b107b70fac4aa430f93662f044a88a1f03a22afa184c4a121190c0e2818053202d0bb639b90dc84ef0cec1064267a21a1092129c339114615120e8c1e303a1083624385f106c613b474041ed8c861dfc1ed40eb81d62efa0c3c53f030e005c01381ed225a075e31a8542830f003408382bf07f220841918635058e27b44fb89db1a6218ea07cc3ad12a903b68288f01030e137c07881810aca03b44ef90df025a298c18380f90041072e47786430f6d070e26e850682a3126487a81f081df0abc45940e1853e02ac133853f053e02ac07782d5173603b418140ab8156184429f80e70156004c2c2829f0a7e05440b840ab8c12038414f85e30bde138416581cb01c217bc14f874d1e0240b402380f10aca02ac0e141cb8bde038474e829f0bde138407080f1030221d42b2841107aa10ea070c155053e0384010860b0c6a09dc47240ed81da43f2070c5ef053e03840a8d06711760544184839882a3138416585c705da054420240e1853e17bc0aa860b20ce0c3c24887ad117614fc0f584e10596171c1898405034606042d48183156a035409280e1011608340e581d7044624e47608252861f17bc14f9067061e0f3c2cd4405a0ce22ec5fe80b0861f0a7c2f784e1080a0c3c0d08182880b17bc14f902d17b2138416587ad0a7e07ac2df8155053e17bc270879703060c4c0928a63183e11c4202820d995a33241068be482ab0fec2f740f981f205522f7c53f01cf07ac073429f801a182414f428f851e21ba11bce4f0ac239a207cc23701f10a7e2c3800d053e193c336917b18bd16b666d85c31cad0a7e2f7866d0c9e3d2c2d68e9d0c6a16b43ba86390a6a35bc5568e5704460a7a2f7c64f0cda18d462f87e70bde1aac3b48b3f0c2919b649c864f87f616b629f85ac8c8f13b449345ad801a16b22dacfcb19d2098c17f41d183a231d22d6c1eb021914f6137853c884b0cf4212410d81ce04342d6912d07f30b1c49c41238946326414e410d81ce0afc2d680e5021a0b1c091410da0a221bc25183f90fde044408686d9199a1432091c5ad225a039436585ad225a039c15f83230c6a27dc4b089e313da276c42a81228b670b1c2d9456983c61c5a147c4a30ad230b484f828e8b670b144df45ad8c8e039a2a1c2c70fad0b6631082d884cf1d6c13343f38a460fca29ec53d0e8914de2688dba8a030b046bf44bd805a2ee221bc43f17e50d162078344886b14b428043c791ae24021cbc48b06410d5e0478223192d09de0f0860b04ee097466e8706853f182c0f08e970c720d740a182d684ef18e455640e781ca039c8968107097a18d414f83c713160d5c4c186ab0ed218e4590827718ea30cc5988b2d0c0a0e5a1abc635097a0f1c073912d053e178c08383570fce18e421a84df00460b2c5568cc7175d10d61e384bd01ce18d44c583570fce18e44a0808f086a1cfc35a86c1192e45d42a14435911a1a721abc0e501ce44b425e8635053e0f1c4c581070a6e1aac3b4843504ef1cfc360827704fe16d406a861509ae11e421b840f087a0d5c027915c886b135c0838c75186615342a3832f067216c414e861508f210d42e685ad072e2c0229bc98b020e14dc39f86c122ea13ec4b745378a9a0ce44be43c781ce44b430588e50c6a039c89684bd053e1604073912d097a18d40838d3112c202743b8429f820e0a7c4c583c7161e14dc39f86c122ea4144548453792fe15321e3c29f1316041c1e387330c720cf4341905115590f1e1e3829f1316041c32786ab0ed216cc39f86c104ee16d429b86148c9f041c4c4833d0d0641444b743c7853e041c1e38b0f123a0c842458aca878f) (q (ReplayFast.packedGroup 6 0xb4017839310a2193427b837d06d100e61ca801d2072172401c83bd0c3600341914039803a40e4312802f04020e8401c8293082500e600e9039005e034410083a10c4617442e4862106224614413803906f20ee482c864d05be15cc2af82f7045225e2149c5d10b9207d456c82930ae5034600e80d0882728840fd8a84872b18943058171002a0e543128d970c1618940b880150826050c8cc44138c4618d457643958ba242e41ca42f380a60b1c179440f80a60b0451a44079db645e2081c40909e2040a1d6c2d120790db612d81fb0e5e306a1a7c52d0bfa42bc2b74347868e00344e9434792e62b941a783ad15be07741b68a7f22ea1adc36183d7146236bc1a343d785f60a6a1b6c97303ba101c48583d715ba0eb457285e104e62b7c3128d031b122b8c6d78a31040e07ec2078413083213641b6441992e6242c560809d011e00043d48e2e882725cc4858f010e9a3354560809d11c6140c0478e4c881f036c7d48acc880f0f5c56e80151b5e28c412d8ae50bc20eb456f8973080e2b8488385270b4629fc11482fb0afd101e554823900ed1016291917507b71af4353857d0a8d0f5e1a78ae5068e2b941d68adf12e6002c39f86c10c6e436c56d8cb714610eb657286350c6e2b8c7918ada86db18dc56d434f80a60b04518434d83ba04fa1a3c63515c50c8e02982f28607276c8ba8a8885e728e416089d8859b0bc41f587571a3214bc2d282cc819f177482680cf11350bc6686882b1ea90ab615688fd11be23ac4958915129207741b181fb1eb90b0e57f8b070b462c0a04ac58701c2181404a80e11a9a038402985ee854b008486240959e02137c2f180950c562f2c068d03906d10256207840b0bb6174c06885e307f6210c1fb8ce1012a0a9465e87f2854b178c15280e081a303440708605210a072a11cc23909b631543128d5917c2221a11cc23900423fe211cc2c30472138400a87e103d50b0e11c8c550042008c15c8757001a07aa15cc01506a508e62ef823918aa265c88380d10eae0d341aa9089214508e60f581c7211208e2159c5c705e10a4606d81430e323aa451141d78bc2409a0dac40b0f760cbc0da84dd1d0e2e8c57a858901aa22b450581e10a9a1cfc360850104fe014c53441d588c211a48264109950243da076c2b902be3b1a06bc3751fc502262ba80e480cf3e741f28fa280a7003406b80ed00a6005c01384cc80a703b42f080d7010a02a405380890052005c01382bf1a12014c0888d4906462e7c14888af05860acc63989cb03d23d12029c0d701da35cc04287b90106005c0438027057e211c0f4805319020fec0728835100a1f4446087a30f6a023c11481dd1c61014e07680d70152029c6848017004e07a402982bf108e02143dc801503aa075c40287d110c61e8c42781090f69014e15f884701ae02a405380170f021f14072850d2072014c03340ed81ae03b43e382c70fd10b0e05387c50d710ace0148025002e009c68f8b8681af003406b42918b96101a0ffc4e90c8d061e57f847d16a90546836813a81af0f6c06b411795fe2de45aa8f811655044e88886108213077432c40d781ae042431c82c713a9042606b8daf131d03661638d6c81af035c6d7856281af36bc07681091746268450582bf1762005449f80d7022e2ea406c811303ba2d2c0c386ff01b62aac59186bd0d7e1b84374830308462eb42db85a31961045e6d780ed17460afc3888e9900b61e1c1d640d99b5e2e240768ba3002a24fc4d08a0b057e0acc0ee82c31696061c06d907f15262c8a06bc1091b5e03b45d18015127e268450582bf16de045406b81dd1e022d2c6ee82e504ba40f455540d7821236bc5b78b890812014c0768ba3002a2ec42f9893f1416268444b8893057e2ea41b182b303ba2aac12e814309621c9439586bb0df21bec36a8b2308a214a4295917701ae03643b28290821336bc08488e48227104c30385e10c4613440898d03098a045c1eb84070f4a212a08ac6050e223a645e3805b2285042608a81510c4607fc20981091d321e1c62441099b5e045400a815103fe0bcc15f84130c0e178431181110dfe042412c8303068e077431b89511dd62d7406d866704f90d1e6d786ac86071bfc116876b080907fe08a85e102a2188c18186050e2214b474c805b178e428c43d81ff08310c0e6d781150606377400a85e102a21ab40ee834709a6340c31b895117022d7432c8abe868f18dc5c08b33177e2d7419b858306da1bc2181cf0102a10bce31185e309a21632161c2c3093201320a8cdaf02a223920c3c479009a044474c856d097a31c40984151857e36bc08a8015056605441818187069e14bc179866d068e034c8b5859a869f18dc73d43478cda08b41778bd0830f04540a88303057e061c21d82bf022217843038187080e15541a783470fbe0c2c1cc41878e22061c74c443ba1562ca41cc4187869e061c1d6c50503d10c0e6d780150a0612a46ee82bf0566014c18183ad0cda3e221d6c2bf05663774254850300a60c0c3278f89075a1ea47fc843b1faa08a431b8906860708641814151822a0afc25081511d320b0a250c2bf1b5e045400a82b300a6140c31f84a109763d2431b870713fe2e0455f8eeb04ba345a250c2bf1b5e045400a82b309410bce30282f2894304542978daf002a014c281866d0c6e26cc5ce8951157e) (ReplayFast.packedGroup 6 0x3654063811d1dce03fc7ce8c851f4607f67d28449070a0d1a063c0c7032a07f409382e106a6127c00a82f485c310fc07f8f9d1b2a0f5472083cb1f3e0b8411fc3851f4907f621f80ff1f3a3e840c98d9503fa0f541e58e4105ce3e7a0fec0ff1f3a0e0c0ca9103063e3e7c17391231c821bac4e1867f1e82059c88e8c851f45064e02c9038818f065406080c320c23b9c78b8193018e10fc3c790ed0d323d041ea8e4102d606be05a81ae818f065483080c11dce030c06380ff1f3a01640fe8fa1024e36547d28385068e11247d185031396453441541fd888a053e1a38383060103fe02c8195197232ec118831d06aa0efc07f8f1703fa0bd401580b9018a0304773814f0a5a3ae458e85fd1bba37da0a7c193063a309c1ba83731ef2156c7cf843f07ba3e8c3c784ad0cf6433c85d814f074e0b7411f8cde85eb00343e14285997232ec31540ff832a0164118831d06aa32e465d80c3050a40ac07f4285810a0c7441b880d050907f60ca8059063a0d5465c8cbb2055065617a81fd1f360be47cf83190ec632147ce8fa30616049c6718499068e11240ca430b9f463e7420e8fa106f6179c7a042f985ea2db20fec2f50ec610c402c90b1114a07f417c4301a072365217ccfa50c3e15c4126801300050bd665d874c85cf0e0c170c4ef16b50ade1c58fa484eb2f8c78b425f82d612ac125c4971e2d075e0b78947221d073e0c681ab82423b9a0cac11d1dcd061e0c581ae83070b9c7c8411f987630e431540ab80a602ac2d940eb88fa3852065c4031649010e23c82b4800703ac0218949001a285c0018bb5117a047c5de80cb16aa10ec79240cb87f6032a0bac7830d3e0a72065c003176a047c5de8525001a22f44d5804312922cac04780cb172a0e740ba833915fd032e4d5804312922cac04784d700062ed408f8bbd0a4a003445e80cb14e6285c12d840d180e1abc125411f823e0fec595411f801a000c5da88bd019629cc50b825b0086047c2f184d70595047e1df8b550cc2234413e8f3b0d7e03e62a580d38dd23702001c00d142e010c4a489ab019617840018187177a188429780d31a06075c26b8b2b0f121984047818281a7061c5de852f023e2e540018b790812010c4a480cb14e6003450b89ab156e050c0698b2b0f12023c0ca886f09c612c407c8724832b2e544a48ab70286102450b8b550cc22ba4000868d0d16183c638870d20e6030483f84b108863822069c043030e2ef40018b79019629cc0068a170582034a0c3c11f172a032c539800d142e010c4a489ab030e2adc0a1825f01f21b3a0c3c9ab0086252408f8b95001a285c0658a730c4a075c595808f073a304c60d4003823e2e541fd8b2b00062adc02189490bc2003450b80cb14e6340c26b8b5508060b0434d833715fd000e4d580431292023c0068a17019629cc0a1800309ae2d5457480f90d19000e02189490286032c539809f177e138c17d916118b21b4c5aa86910005060e00081cf18e1047e26781178c463562021c2e101d60fec4d58117023e2ed44d58b2b01d6032c539870100862de40c38b5511a210040c188d9057e0f2486d808b0d7e21dc37480d50849060e08f804316f2061c5aa8bb51656032c53989ab08f239f42448712808709cc08f8bb5117a26ac0758183032a1af43538301165626ac08f8bb504e622f421f80eb0306061c5aa81950086136c16541958196306c53940438d7a1afc35386e90a9616dc21280430841061e2c080ea83070cbc14e88d0823f26ac08b80eb03322ef44d584db0d9e060c6078ab6822f032c53980f98d76306a065d051156e045c6a68a1704ba2efc1678053116a18346e182f5016226ac0ee8f69069a454c35b8bbd027241cc310827501f2032c4aa8b5508fe2e541c98ce51751045e8288ab71292047c5958195030e1afc348845102862e544d5808f02721ba435e86db177e18dc5d490b51656045c20683c505f106568288949001a285c08f805301aa19841678bbf0c6e2ea404e8c4f0822117a0c3c9ab20a22adc0068a1704ba014c7b4411f8616047c29c80ea823f414455b8949032a2e540a18a17023e2ed402981e11d2e088c0c341958b5a0c2a0c3c30b030e2e541d8859e830f414455b805322ea1adc839830b1292050c8a981870b420e4c2598631177d061e0299051156e25240a1915305ea45d435b90730d82097418585210bb20b3c73082b716f206ac39484091e5212c422385bc823f003408f40d39292034c197834b16aa061c0ca40d39292034c33881d9172a45d40a184090d6e3a5c839829184460f3425a411f861625240299051156e26ac50b8f2b0d6e41cc0ee82870a5e22d41cc82230fb6047c1c98b9502860a4425a8b5507fe102426e87a517ce2de48c485948733014c8288ab703ba178474b814319b62e52185c9ab0616285c5de9051156e014c1a6430b85920c4c18588b5073111460b9808f13550b860068a1683070974114918705c204e417a818288770cec57f41838626136c0c080d50306022c15f89ab03ba194c13f442b91fa036c52443b988820ee220cc2c71371104e16082c513e90ee61bd8ab90dd61a0424943a1898244d21cac0b51a4d0de64ca8092860f12ac28142f78b52257a16fc1eb19660a4e068842b03c2257a134c307059e09a2068c42b134d00e600e802f207200e41008827003a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e406e82450d5e1aec683819d1f4d02e605c88510b35063618f83312081061e01a8ea5087e117459b8ee6819f033c1e580991e81033e0c3831f07e2415c6138643006a32e465d83cb1e12364c29a80cf07fa3a643c18352830f0f2c32188c92081031601a8ea502de02d4773818d018a0efc86088b6818b3b9c05f818d006a3a940bd8f9b0782017428780c482f710fc77380350efe04c47ce911b111503163b18c85112902fe0c680351d4a05bc05a910f03ae19ec876850f22421a6445b83bf190a0e547d140a3806a3a941e781771c82198c33290ed0cfe02fc78b80a30242190c773843f221d02fe05a80351d4a05bc0c340a3806a3a9405f81a30982028c21f8459221e3b9a05fcf9d006a3a947d18191008205ec773819f114902667ce83eb013202fc6ca911b07fa3e8c062818b9d22390205fc0351d4a02dc05f865b0cfe062c0b3816f013a39020c5c3eb07fa143c28d81b103223e8a05fc0b7006a3a9401b8f9d047e01d204ccf9d006a3a9478b80bd02d2062c04c8d95006e02dc05f86990d2e44fc86780750296041467140bf9f3a02646ca80b7006a3a9478b818b2279026678b83eb006a446c1fe8fa30a3a02fc7208049030202620c9c11d1f3505de01a8ea5077e0f3c0b6c8b71c81047618f804f089d04162559034818f00d467640c58a1e3d0401a8ea5032202d40b781b10d322294876819f1dce11240bd40bf806a3a9401e807b07ca019428780bd032e05b47a080b511961c7c0d98697219e052c1a084ab05ba08947ff83e91f21016655c909d0eb9014605d86408083110422481ab1f4100d60208f9d07da02fc77380c1197232ec01a837120ae118c08c8fa500f2233c20a403580823e7402c8051006a031c193885f001a323a05fc05100cf04043e6403b807606da020c04107f6031a020c0511f4201647cd837b006a45c472080671f3e0f040208ee7023236541208b5b05ce195422086df1f462e4c7a081a704bd01060338f9f07be00d48b88e4100b23e6c1e08041062e01447d0837b018e143c22288fb1a2a1b9c37584ab0cfa414c34083430f1e124c78b829f0186125c186816280cf00d48b88e4106be01447d080c70a1e03147738445017e019c7a0810522fe3c5a082cc53119503160288fa100b23e6c1bd8035023236545ad865511aa2ae47d1896b050902fe01a91711c8201447d080591f360dec063850f088a23ec37586ef0d0219742498b5b021a43d46ca4059818e016426781051f3a031405f90351f3d03160628105818e016426c8433063a440a05fc03500b20f6472080c700a23e8428783df063602fc6ca81191dce11147a08365016a1bac33f8e54817f00d402c83d91c8201447d080c705ce110428c8fa280b301447d08035018e143c02c8f9d233e390405f8f9f023a04146ca8b5b05ce196c22084450cfe3e8c77383ef034e3d044658f17010a02c2082c11d00b23e7405f8f9f07be00d48cf8e4100a23e84063850f02323b9c7a08445016a04141a3816b0d5211d427e824a823b0164062cf9d00a23e841c1814e817f01647ce80511f42427c6ca8383213e365418f83cb006a467c72080591f3a2d6c32d867f0d0202fc20e9102817f01447d08035018e143c8b4848f1dce11040608fa30cf206f478b4059818e0fec02c8cbb1ab21cea059d19f1c81014601a80c7197232ec02880bf01663e6c02c8431063a0bd41189103018a13640f682330a5a3ae2059c0c7024e365405f8e410a1e146c7a08fa3032222c405982e0817f00d449940519f3a031c0938d950a363e8c08e849d03fa3b9a01ac1931f3600d47208f4102ee3c5c0c580c702ce143c0288d95016e0b840d84051806a39040bb8f1700a2059c06381271f420464773809b017e143c65c8cbb079e3e7c81f8fa3095a110c1f08c94832700d43518e40829f427c6ca4035832a3c5c7a081931b2a053c7cd8059018e32e465d803508ae3e8201ac0850166059c287803506163e741c18b5b0cb619fc0d8911d031e3e8c0a08f9886171dfc65f80150e7500d601a80b3197232ec1df8093207e19947d1867f223906567a081931b2a00d4059814f1f36031c0b3850f11961a6434b913f21da44845ad8093077e06547d0838d1f49065606384310a36440c7d1811d063a3b9c7ce80bf0c8104160c68685088a041434a4193829e064c7cd414f829e02d47a0414f818e06547d0814f1dce049c0b3850f1b2a3d0434282e186021a620a7c195029d0a1678b80c70a1e0e245ad865b0cfe06f64658f40832b031c23c88d882fb2d6c05981bc829f04747d0410591aa438c1b2800f0209031e7a0800d02fa053c0938d95016e031c7cd803b050a0654647849f023a3b9c0c6866b1f3a338c03a83470caa11240a386df1f4632141df904b0e62068c2558f1722de2e4c0b58f9f079e39020bec285029e32ec0938d95016e0b840be875e85c3031c7cd814f024e365401d81671c820b840498663060344fc17cd1bd1f490b861df83c1216222947cf42859b66053c0938d95018e0adc7cd414f818e3e6c7d089651b2a0e246d9814f18fe0b820a7cfa318fe182c7d080c71f363d0428983b90c963e741ba83770c3a007405786012072237207fc3bf0ec5031e02c80ff1f3a031c1428fa105f23e8c220814e85f30a1406382e1a096069c3f7428585c20f4c14242e1824e) (ReplayFast.packedGroup 6 0x107c01b8f17007612ac007819f01923b346e2803d070e3e9201ec0071f42144c2718acf1d36147a01dcfa1006a3a940248f9f000e007c7cd80371e2e02041f08191005200ec6ca8319001e0104279872d217600f2020c19f09c6012465c8cbb087e11046228f9d07da19ac1bb832718963c2c366826c807b0e8c1df83c1031500de05e8169095a1d7433b8a78805300dc21f80291b2a00f438e8f9c807b01040034029803e3e6c15b801f00de00dc21f80351f36001c0228f9d07da19ac01480b1007a04b2022c0a100923e7c1f0835f0ef609347d2403d80923e7c0cf846501b900de05080351d4a007c7cd804500923e7c01b8ee7007a365405680591f3a338c03b405988ba0adc1a3403d806e3b9c00f8f9b000e138c02480351d4a016405e8f17010a067c01e822f14c61ca47ce8cfb068e0dec038405980b23e441288fa680b300dc773801f1f36001c01a8ea5010e3e9c12b8f99034a08bc7ce806500b201c60908fa080cb00d4752816702de44447204037806a3a9488780371b2a02fc09e4037a0a6196c050801f05f23e6a00fc0350cde007c84f8d95006e3e9201ecfa704ae09440c18f98806f0e341c28fa109ce3e7200fc03d00ca3e840388f17010a02640cf814700923e7c00383e1032200d4752805f006e02dc03a86550cb6235436f801f0cfe06c405883ed1f4e3e7418d912322ce13942d383a8813301947d080491f3e0314720919f07aa05ec1a38499093e0ae2038c0651f42001c0248f9f006a3a9405e84ad17c629e46ca868721da04847738641221e3e7421f877e80cb00f40038191006a3a94289814f006e06dc8a08304807b00d4752816702de02ca003c0491f3e001c1f18fa6801f00d409840079f4e003c7cc818f00923e7c04080351d4a095c0038f9b0172390401e80b500ca053c02f80c680cb00d475280b91c8205bc05a80071f36003c7cc8257031e02647d08fa300923e7c04080651b2a017c1c1910b1f3a1ce417e8ee680cb02e472080351d4a05bc05a80071f36003c7cc8257031e02647d180491f3e020409882fd1f3a01948c881b32242143c87a80711261031e85e81b68173001c3518f9a800f003c7cc8257031e02647d080491f3e020401a8ea5083e00ec6ca80b9000e04f41e08868817301247cf808101323e840078f99031e095c01d8d95006a3a9486f8e41016a0f04048d1a3232100ee02f8389016e42f401d400f9f4e00d4752800f1f3601147d181a907de20bc7c880491f3e09440a0808501063c5c0bf833f1c821df41e0871a801f053c7d181a907de20bc7c880991f4201247cf8081006a3a9405b800f07063e747d3877f05fa094421f8c511dcd003e05b80351d4a00dc7d181a907de20bc0db865722421a8c720816f0122090c0078fa48133031c7d180991f3a02e47cd837d1f4902e67d183ef0a360ff406380491f3e02647ce83d51c8202e411f8d94818f3e8c01a8ea5018e05246ca8037016e01d432b912107de146c1fe83bf07aa05b20a4d09f018f052406340cfa1be3652063c3ef00923e7c04c8f9d07be0c6c0638f9b0a36033c34b8657006a3a9402280751b2a073c0bb80830162068c89e8f1682ef031c01a8ea51f3601140248f9f01323e741ef831b0a36033c32b80751b2a047609080c51c81033e85d80491f3e0fbc1fe83bf060e0e8a063c0991f3a01247cf80351d4a10fc22c9123023a3b9a04cc0350131028e3638502813311541fa851b07fa0dc4620850309a6240c66784a88093012404c817722e63e8a04cc0cf1c823d0401a8ea502de031c7cd8045009202641df80a31b2a338c0be41779e8206440678e41006a3a941f580b50092190c21f845d030e3b9c33d81d72242143c0bb83fc8297018402f8ee7028f04846ca40cf879e033a08ed055221d033e7a080490132190c24e8762818f033c024c035023a390405680490326031c7cd83d10319031e0ca816703260c941f881891e2e031c7d18197006a3a9405e811d1c823e843ae8673028e052c25583cf0769065608e8e41015a01243a04193823a390405680490e82031c7d18fa11f3a02b401a8ea503123c5c05e816700b2064a0c4c11d1c820f3c0c481670eb202b20c4c1950986047472081891f460f3c7d088a5098e1d648cf8f411b2a16bc7cd4195823a39040c48fa3079e0fac7d080351d4a347482083b51f363e7418a8f41083e0dec2f34189879e0e8400e809a823b3d0408e8fa3018f3e8406381a71149047605680351d4a00f47d08cb9197602d40c8816f0a26230c0d883bf023a1a647cd910915723e7419283f120ae309c3218f0920820ff46c98535042a42d427c84cf0bba0ba45d3846e829302dc05a8d95027b437c72040dd806a3a940cf82751e8102b601a813680ef13bc03a407180ee022c1218f5b197232ec7d28071213e36541c28f9d001a40ec74c80ac8173048406240779f4a003c84f87ae80e30a9455483610c55003e0a780351d4a00f40be8b5b0e0a0efc32a86570dae23540a38675001e3c5c05e88a101ba10741398b85027a00d475280bd00ee315482d82dd0b3622940c48148801f016c01a8ea501723e9c03b873b1f3a01c418a800f03ee1f2a03bcfa70a9e01dc4158f9f032a3e7418e83ed1ff640ea0cac31b00e102e602d81d9006a3a94111888718aa416c0e38c3f0a9e0b747cc81f31f46)) (q (ReplayFast.packedGroup 6 0x11e403e807b01b62ba4346870d084e2f14056cd49015a20a2016c02d0bbe34cc6d78299031a0324667809d0f3608b410381ed07660ff2064c299031a36bc2ef8d331f2a188c03e807b00fe185c15782070f3608b404e81ed019207dc7078e3f0986074a064c79b00f603220fbc07b0aba157c73541ed810201ec3b98e48831b2f642e68eee805b0634006808100fe07b401a889d01c6223c66086d10dc2165c538879b005a22220f6c1ed0c6e201a0f9c6370fa907b67ca807d00f618dc3ea87a719821b4c34884a515d2214a0c6c5df1a6503f64668637112d025604a805301c102560f980e103da03f43058095031a23920f6c1ed06b9025631a81f30c7202545d5418d8c16078c2bc863904b609740c6905101c507ce006863501c2041c029860b1272078c355876916d2079a0f6c00d0c7218d40b3829f020e07b45d78c870e7e1b04292860b00a614fc01a81eb1e5615ac08680e301b63a746da41ed8c7218d40ef8167053e014c05b80e303da2eac005873f0d8245d4006803483db18e430580b701c6077c0b3829f00a614fc6b785350446003401a81eb1d2e04340a18e5705ad079e08380530c2a34fc2d88bf683af03843a541cf863a329a0dec637143d06de81c83bc809f10f40278cd8836727cc21b8b80831f10fc49484ed031d06c60fd8fb4835717e41b640f983c20cf413d86bd0d7e1a9c07c41a9845618dc02441a788fa30ba0cecb7b14ea2d5c580840108fa0b0448f4137826204dc622819c834b252c06d8b56833f18dc5b5419da1be1b220cbc33b0a89065631b8034832718dc01b41718d6e41cc23d408788f2175456b8087090a064c167819502e203340cb4171830605c20cbc07103d5065656b84fb0ba9064e56b85d510de2084053915a810f2b5c2ea8193059e021c41041938baa03840388c7c831f139449b418d81c229a20c5c0530832294a013c027002e07a20c4c63701c5061e291850103c20f6a069c1e104fe0a9c06986be830733fc072417d89c206043cb90df1f0a316c24f8c4482f709cc17941778af6094a00fc2d5003d05be16786fe82db0b6c25388d880731884311803917fd05a60388db282b7014c03882c1081e18dc51d415980e2263a0a7c14f00a628dc00682c113ad053e0a78a8312ee00344eb82b1075a28dc60d814f1506189415885df15fa25dc006863715de409c56286bd057a332c40d8a2d1221053e0a7800d13ad053e158814f1b5e28da0a7cafd051a053c15882dd0c6e2bbc16d8dfa829f0ac416d89110562053c8ba86b715fa09740ac8a370d860bec667829b15f1056657e8df5211a11e41688309197e2b441728346829f09cc665897682972a7c5344149872e00da01ac03500a626f415f8939141625646678a071a9227c44ea836307e62814103849110b900d601a8a070292281449c802d1415052649c8a0b006a281c325895903be352425289d513e200dc0a3c5890c75050619c85891c7a270c7bf40358ab224e45058daf137a081c0fd8034827b09740f191750d7a1adc370912f196a18bc379412d85820d32071c0e31cb1047619c858903c23afc280410983c20bb2071c2db001a27246678aa71b5e289406ec207019f0b040fd8006819308dc73a40c5875e24aa05fcd1b06fe343a05cc3bf021902de82880e080e3178412a80708167014c30440ad866e0d1a048c94d126a0e7448d407187f601c425180910aa6154406380be812301c42e883a480e302e406385cb0c3202e406380ad003a14b41198ed70a3e031400d84d709b602dc1fd807101ca155c8cf9103025e04dc76682cf04060ab2038c0b9018e02b400e852d04663b5c2ec851f018a006400d84d709b60fec03882f1016e015c02d823b01da04dc2c782bf0166000c16180908167004c0598635021219a2063d0230aa5031600e80170036079c0718cc30aa502e605c8551015a147c26b83fb183202fe00681da817302b428f84d707f6306429980a0816f02b41fd85e121ea154c2ab85d10bb2172c027886f047902ce3f58a1d15a60c8448940ad815a0fec03890a50bc214640a080470c5502b603883fb214a02b424d80150106005c013800d03d2039443f883511821f443d185cf0f6902b605480a70a19028600681e8813310ac4e24091950e2c0c4bd89d90a4e344a043c63510cd01de119903b0652155203ac5310aa901c61fd82cd17b901962f08752808b134c6078044809334c44d481dd1425011602284d30091017e1498c9e808b188c2698727008a0fdc42282ea80b30a4c7ba4049802e1f1415d40458c46134c02483b100b218ac2e38a2720de011202cc623098218ac2f2815a8093134c68185c509a60564022c3f7105d0106029800d138900f6029836a806f00dc4c2403b840e3d8a01bcdb5006e36bc5224037806e2d145678589001a27a40ef828d183645ec35e8b490d4e0abc6198b46806f00dc00689e8806f36d40168db51b5e29141608227040e00d616d8006805b36bc014c34f1d31009650582c114d1007e01680250056215a003c0071e81003e1e0805c800f00a400f8f9b00923e7c00383e1032202040078e41006a00dc6ca805f0602442a01ac0b7019d003e0078029003e3e6c0248f9f000e0f840c88081006a3a9405a83c10296024201bc00f00923e7c86f811c801f01247cf801f1f36001c01a8ea51f42) (q (ReplayFast.packedGroup 6 0x18e4049407d807a3e5402982bf00e202ac3f88313052a1fba039c6371431017602989b5058a0c8a01ec479007a02ac02e8323052602d4508895f0b1201cc05d849913d60cec27f8ed900f901ce251849d00e627aa05ac03d01560174149832300a60b045368589016a00f4055805d00a6035e16080bd8d8a009205dc0530156009414981eb00c603f427285f080bb018c02982bf1a92017205ac4a3093a2924039c63b01f900f6029803d093e12741fc802500e60b0402986c480e700f424f849d07f2014c05a403d807a01c41fc403d817601cc038803c817701cc05cc05305820b1403880b5837a0092049c05301b229a2039c06300a60afc02ec4a7199e1cc4049805d00e627e40678cfd09d213c4527405d816a084c105805d1f1902d67e08219043a3d8487a8da081270afc6678053040d018e03182c1058a00340c68f95094e00d4046c6370065007e00c801e80c7014c0318a5f058e00344dd406380a60afc7ca8ccf14b600cc0318a591466352425384a5149a295c13b8a4280c700cc02982bf199e296c038861b1f52295c2e585ff148615445268a33065e083202ec2bf21ea085a028c9fb14b2033c5c6403395da00cc0288b9d0b1601740df87692126018c5c8800d140607848ba80b71549018e0318051173a162c019805d037e1da4849800d1406306c4cd406380ba01445ce858b00660034501806301ca023449b83210aea2d0a046c0510029018e0068a0314c201445ce858b006601740df8769212607648ba9051154901760288b9d00a60b1453040519e0600cc5cb8051172201745308053196e0b4c5c58c6f16ce05dc1b18b1900c212941a280d680c30d8c2fb8033032e2d0a02ec05117222e5c0068a0302121d0c4428d4916cd01465cb8daf1a92081c5308b6709220d9a019c051173a122c2c5848d090a2d0c5c58b67141e1e0c14e8a030166035419780331da6266a028c4791f2900ce0388b90805b3bfc1db4017864a0cb42bb400fa1be397481c909f00963f8475e80171fde003c7f380510d3200b47f6812103363d446cc81ae805b0c5c20f837b0bce3d42007c0171fde40e4025909f21ea437c019800f02ce00b2007cfe11d7a3fb420f8e5d1ea20644289805d001e0efc05c8feb2082187c6028358806740e40258ebd003a437c72e81211de63d44335843f093a443c33d912101fe22da016c02d002e3fbc81c804b1d7a427c7f090f51eea00cc00e90df1cba03ac1b983710fb210fc0038063037601847f681211de6066c7a880bb221e1db433d91210cea22dc19a80de80c339747f784791ea204c40c88513021e1c7c41790b2802f40e4025801d002e3f9c3bc846708aa04c200bd0f521be427c81c804b00c2005c5cd8ebd1fc23dd40468fed21fa446a046c479083e0dec6e289d103ba25c2030cd991d79005e016903900963af484f8fe121ea3dd4019801d002e006c1f7808d1fce0dc423384551ef2120c7798fed1ebe1f6403080bb083e1d744908007121219cc0dd83330c79023681c909f1fc200cc00c90df1cba0c5c7a880b5011a3cb40d1815f0cf212ac7f583df07820de41d1408d805a437c72e90390036427c7f0804b1d7a3d4405a831721ea3dd401980bd02fe3fb4090911b1de60efc0468093051a197c6328201000d05fe23c841f06f6187c43480b9122903ae81c804b21be05fc81c804b1d7a427c7f0801721be39741f68fe701d60fac7f78feb0782014433188b71ea1014688490ed15723fb409080511de5070688b827e83333fbc2af8fe4831b014c52f82c11401062e02989e1058228fa07ec413031503ae1f78598819332042298a5c815b08e465240818afa3c4203fc9e111d6023c4af407d93d60704500402d810200b403e807f0192038405b80530c6a201c74b800d0fa90206056802d010207640168635225a03240f087d4819300b431a88ab015b01c401686350c722272040c0e10c6a22aa03dd05b187900b6016887100f60324453407b80f622fc3d98a710ea21ad45ea407b8f6600b404087cf0c4201ec03f8c9d09ae213407586b30492077c07e40818f66063431080ad0f4200b403e808100f618ac12a84d710fa1c84426418d80f601fc2f285e30bc21f3c42688a701d61acc64b40eb815a1e84016807d010201ec34886ed15d2288c3e7841b10f90326038802c815b032445f87b3015a00b407580fd80e2229a075c07b00fe2af2064c02d0332229c3d981df0c4201ec03f82470d5e1bdc40e8cd509fe2132056c00d0f9d00b601680c901fa00340568637110502b67ca84a505b6352423c85df00fa020403d818d0e561a4c36a80eb1982074c0f6883d1d662ba405689970f1907b6272840905b635247ca84a5031a1c9437c8479199e1e6c8488637104503ae0c687250df21f043de80eb0f7d074e0c687250df21fe43fd87f701d713940758ccf0f35063603e80811446407441e40c9805a225c4358d4910b6102403e8081001a12d401a872b0daa3304071889d075a1f8c0648d4910b503262fa8f9508f201f4040840909e212dc392870d0df212942258813006e0d8c8328e770f360cbc3888888805b01f403d80fd0bbe3e54016800d019200d46a484a510b6204c01b8d2d1a66134c3c9882d15d241ec7c040c9805a00342ef80c91a6618dc3d340c99a5a3c0426981f3019218dc42940c99f2a) (ReplayFast.packedGroup 6 0x25c5ef40dd86fa0e145ed40b1982a302c1c28bc280bf014c167805e808b00f402282cf008a33c4083805f8bc2177c2f281eb00bd020619d800a808b24342e180451e1a02c42f085e503d62d841578081002606a46594081801617842f281eb0b8616fc2ef85e3052602042b78201107e19145e7838b194902062f085df0bca0b7a022c5e10bbe17940f588b31966010e05d82928017002c438800b1e06010c0228b008087002c014800d00163e5402186370102129c01a4081829e010c31b803d0a9202040c3873f0d8245d40058f95094e038c1d68a34808700f44ed814f001602040c3873f14761b041d68042815b156406e404b807a3cac35b912f02c9011631b8af080871e2c181400b82d2053c00580e102d2002c854804d0ed2041c0068053029e1aac621400b801641440b4814f12f628e458385f500862bac00689d904b6078c0228b030a4a012c56482a902060d1c0568ad502ea36ca056c5250806432a025c169029e25ec0228b030a4a00344ec81e31472096c58385f50016010c5758e9d151a2b5448a840301b61d22022c169029e00344ec8a39030e0abc001400b92f62a1c00689d9009601140b4814f160e078c09e917516061af4353800b0b0a000a022c15905c5010e075897b026e045c0a781e3027e36cc0ab804500860a041a990a1015a0aca021c0450bc6010c3fa413f92f6045c0a781e304e6012c54382e3160e36cc09e8b031be207ac1678c9e822f04dc26a8116826f05a448a813700a625ec0a781e3160e36cc09f8a8722ea04f435e8b030d4e0af400583fb00062b241ab8d6e827f414409bc97b029e078c51c82e3008a2b240bd8d070243374c35e40eb801a2762043c48b010d003e095800e80b307ac02c40dfa026405c2568f3481b318e43b480351936375a051c0ab01cd019e01a917501c500a600682db00520a64038861b0b9a172c2ff904707de154403384d1014500a601e8f95027e36bc6a48c451f52003416d861b0b96154c8c485510b92031c090835521de1f0c1e381d900ce00a41ba820708f201c4003833f026e066407588e901b2037c47c413f9f52003416d861b0b96154c8c485510b92031c090835521de1f0c8614039877a0c4401c4137831e24a40ff892c8243007485190f905563062051c82b014504260fd89c481ff15d425440f998be0daa075cb7b033e21c4001863516f5037e12d819305ca24ea06cc1a50339035e01a8bad134204fc07140bd869201d205cc9391ace02e205dc6350091021e2468036809b0134043849d010e013416783fb03e2236487a810c809b021c31c86350c16227c4d18095182e02ec23c8b69059e003402681828177182c31c810700a618d44d18095182e414405d86150bd62eac74c902118aa1c1c11482cf1f8d021e31c810700a618d40438b710bda175430a408780a6041c05e8635010e18542f6899301ae00344fb40d783c6079a065c2a303f102f6038863516ea17b430a8485029d02ee31a80bb001a273a05dc6350c72038c0388ab3017602f454e8485151102f631c85e901c502ee0f081e6817318e407140b5965e26041148a8e81273f846828fe680fb0cf40f0803d01f216e42dd854b1db21092039d12f20e6050c1488aa080bb29a452984811471012e02989d902b60b8a020cd510f0e0baa01ec00d0082017403e82c500a60afc0258ccf142207ac149895f055e0c8c01e87eb0b1231d439a912f143e05944e6804503160c3c147802300fe0502025c053040e010402e807d058a0afc01e81eb00960c8c1498003179a351a025c1eb082a40e402590df0bbe30dc699803500e607ec049857d0b06053a049c1eb1ec6393c755890f1e8d01f6006803d057e01f47d4806680fb003405c8041801a010402e80531369018e038893880bb0b1c0314041808221c4006807d00a6017431a89c480fb003402989c70166018a020c0530082182c031807d001a271a03ec0410c16018c02982bf001a3e5401a849f094a00f466789b9136e019c4e08277137d010602e8041001a024a02ec2c700b9018e02e82c104e6014c15f8d491f5200f4033806314de292c51d8a5503c2051a033c5df0c3634cc2e685cb0aa6154406390a3231207a48c9835507ce0114269882b02b9018e31b8273007a3e5416080531a923ea4253803714d6258c0ee82c100a628d452786231f2a11e415f8ccf14ca360c0318a3d008a43bc56182e511ed018e2c185f3066e3e04740870f0c5a1ac436e8211049d0176160805312ce014c1608273017a0b0402981dd04e60afc0388a6d00c601745248323067613fc2c48f3b0c7610ac0e480fc80c709cc01e405d819a014c15f828f01ad00f601e8f95016a03f403e82c100ba0b1406c89eb08fa018c05d88eb0bf6102402982bf026e035483f87090e2a287c2788067089902ee03e803d1f2a02d416282c1057e236402e80151422162405d40b5807a3e5403e82c1058a02d44759085002a3e5415f88d91ac600d44f5805d00c628442c4833b019634a480087eb06c20b2a05ac03d1f2a01f416282c10b2200f47ca807d058a0b0450f807d058a00f47ca818b0582017406c89eb066e059c15f80b500e20d4c03f811303d60a4c71a40d9807a3e5403e82c505821f4415f8a1f104202d603e82c1032901f601e8f9500a602d403e80bc816b00f47ca807d0127)))) (q (q (ReplayFast.packedGroup 6 0xcdc005401f8a6e3012002c03d182e013c0028c7b169d001660b804f09b600145588bbb029e29b417d801f015e00cc12e8403014a41e409c812703020a2c0a940a5982e013c05784db09c6027c5a9404f803e00145588bbb1286013c5a780db019200cc0a18403007a029431885408193305c06486a116e5032601e8943003e013c5a780db000a2ac488286bf0dd2069c005404f800a2ac44a180c90066050c4d38c17094621bc68888a907f6002c593809d011e3874027832f071228a469d80f52071013e04784a309ae1a3c70b80d50ec2013c8ae40c9982e128c0028c2d14fa0f2c666401f801a2842002c157000a1894454816f14da0324131875b003e184c16a863305fe03cc01e90af038e001c01881fb027903260028033115203244a18c1701a2114c04f40c98192305a068ca1109ae13645a78403169e00140b78a6d007a0522002c625134e00148288a6d182e04fc093812d09b62c9c4a1815b142203440908c1a82b70b542da4005800a250c0648020800b001427d8c16800b0014508815716a618945a780db182e414401e812d14da05c43ce415988fa002a002c15704c61d6c3098633000a03cc4434157827e305a057ca150c4603240578ab082a7035420340c98eb628440a789a714da306c35f86e90191053e02984db134e039409b8ab10c422edc145814f05920d34508414f8c42014c8628cd6815f136c093812d029e2edc4d3822905ba2eec0578153218a11fc21c8c890342068c7e486311fa1053e4548754827b04f4001414985021a6a064c625025a2c9c63d8b4f00163e045b9849d0191029606d880e81230134020405f801616240f0833900be3dfc84f8d9080bf14fc0f0800b0b120efc19c80550a9a0244052873f0d821a9c3b7803d070634fc0a486a5043e07d47bf8353094a3e3c2b8805e8293002c052838303c216247c540a5801607842c4833900aa3e0c048c77f1efd01560f0800b0b120ce42a6873d0dca1b8c29f8055001616240f08339029e3dfa02ac3bf00160d7c0a4838f08f23dfc1a991570e76073c20580a500aa30340bc90b1206a057c08683c311de06e486c8090829f14fc0f0827303d6002c2c483bf0672053c1a981e10016162419c854d0e7a1b9457390850082047447e813b12cd053e44881d0829340ec7bf414783c609fa00ec01d03a9050600e826a827f007412a413d803a277209bc01d145904b600e9026824f0074165411f803a320a008c01d0021045e00e90a081f700744a740e5803a340a05cc01d209902ce00e862a815700742ee4097943e097455f4041811a0034043860b001601c4020801500a2004c037c60b0c7223940a4835c80b7134c0194051810e01443ab83cb17b901460438041001a0394028805b03b501463ab80868083021c0068a67008214b41578e990e22004c013918910c2071485c836901f6105a020c08721f200340058089004e46240378233008243d42eb854f10e6163c11a85108083021c006808900de416c87c8233002607647f98071011a002c2a890b906d2014402080b9091a038c01a863514d6268c0968bae80a3007404683110c5601442168fec80df14bc1418b09059901460468087001611e40378050811b00340594087810e0fec0eb4087801a028a037c00b08f201c404390f5030501862c5800a80a3099448b8381071a36da019c03d00c201bc0198fa9011a00da019c03300160cdc20e83bf001a01bc05582db012e0d4c66781eb040e01442a18f6c80c301bc0b68060806701bc030816d001a01bc0148f9500c202ac16d8ccf040e07ac02885430066045c0be90ef024e0e7a08bc637162902ae6d7806e812f00a4037c06f1e92266408b8aa3003a00cc03084db001a280404b8b8f023e04f4055411f801a063208bc00b003a045c5a08061012e2e3c15a847908fa03245b2411798f60182081c3390015037600e899680c3018403780dc816335cc5a6852f081613743d2859480c302c400682d102063ea46a4800b022e018401a411782063ea400580b11f2a11e41d68053011a24bc01b80e3005220c45c14103996e02c2075c5890015037605882691546037404b8b8e81bb03740018999001a2804058805303c6101206ec999001a2804058805320a200cc5518f4900e22e3c2c2813d173102fe19e8ba1084902c603780dd017e02c45c780b114be03ac005811d07f62c5a075c0b11e91037603780b1012d02fe00680b100de2802058cf95094e02c2030c9ef13ce00a466789fb13fa0cec1068060816302347d48d490016003401a892f14ae00dc5af825b01b6069c38986c1007a09e2055c2cb1731025e0388f4880df18d4019405f8ac2000a022c383001500be1c4800a803b00bc00580450bc2177c2f2805f11662fac69a909f2072343c00d801d04060dd46688d1b0ac20dec0018d29015604ac678405f805e01142f085c30b7e177c2f2856f1e6e190c2cd805f17d6004c0f58293179d017e81c801d0fb100be03780450bc2170c2df85e50cd635a401780970ade0804051805e812f178c02285df001601bc3bf80eb01ba0fec254406f80de002c02286290bc2177c2f1809706a60f5401e83bf016202fc68d8cf1070634a4254851b0a1e04a46978c932342047a05fc5e10bbe3cdc459409780de025c05f40eb871a0e2468740dd9a160e2c694409781ba) (ReplayFast.packedGroup 6 0x2c2053c0f72159025e0d38637030e1a22049c03d04fd01a65e98ae707ea0b3c2f4806919d605fc6e1819080d3126403485e917a62b9c1fa908502de344416781110b560d441a481310126420c2198097014e055a049c069001a181c205862105b202e40f44069801a11cc0f5809300d205fc26f8607081605bc0b081630e5211c4061842d08d9024e03484dd09be024c4e1917108d9024e03484df09ae12ec03484d70ffe001404981e311c9024e03484dd02fe02d43dc80530126125205ac05302860b3c787406998d601a204bc053036e0502034c16f035a33ac24c8ae7065e073c1fd814911ca1ffc002805303c618dc04b80b10d060eac03488b28113461c02440698b0a012201ac06901b60222011c39d0169005e00a801680430afc4cf401781ba00d408b8005033603bc00b90510042008c0c1818b033e057412d8105072623bc0c38002820b053439286bb02c900d608b8005033603bc0f18273002e41440108c09004600dc09e818308020c1c0cf81eb006a3df4001810511dd03be08b875b11c9005e08b802120a203bc301853501ba35bc4778183039a005c6f781ef1df103be08b90850eb6414401080050006037409381830316100c01a80ef021218dc0d3c187014903be08b90850042081c1b080ef02723eba01ac6891aea00d20cdc1170ffd062e08b8db4830718940c180b283031adc38c406f80de023c0a2414783c62fdc0a3414f811a09e2049c091011e024a04fc0810ad102666a7819b1d6d011e04380db00c500660c5809e8013069c004800d10e200f403880050086053c0f580eb07f60d4c09c854d1eda1cf439f82cf0dca1b0404c8d07123204ec762400989b6049c06a818110ee3f140048019016633d402341a781aa457c51441a59bce17046be415b82b630220d1c1990005067e42480ab09ca02ba027c04f1b690676762807102060012005c38f0015066e1bf800a8333160c0054197870e002a0cac38d0015064e243800a832312ac284418f89560eea0b1c4ab02c500ce2658032831b0ec4019418b89f200ca0c1c4d5006505fe268803282fb133c019417b8c4600ca033c05300cd05e601e8296805b0fac016402580a600920bbc03d035505d601e834c82e300f41eb416d807a08820b4c7ab0735059e014801482cb00f47b441578a161f942844115801a04520a0c1410a0d04ae76281570f39003e1b1800a800f36bc84f8f950256002c81c90f5199e006c37a8205007a003c0038d39041e0df47b7408d84ba096c046415f9e7643942a587130b721d3a00fc3bf07260e740198777003d004e31b801282bb18dc052406b80d61374799401380264632002c0130009025e009809682b7004c5fc41098026042206bc01301ad01660098058816b004c05a407f802601fa0abc0130315055600983588133004c04c405d802601720a9c0130365052e009814a818b004c0624025802600920a7c01305ed000e00980028293004c0da413f80262cd209ec01306dd04e600982808247004c144411d80263baa086c0131069041e0098a5281f7004c54d40f380262c42076c0131399039e00989c481b3004c52440d18026261a065c0131365031e00987b48177004c59940b180262afa057c013170102ae0098bb0814b004c53d409580262d72049c013151d0246009896c811b004c515408980262a52043c013143d01be009896680d3004c482406380262542030c01313210146009895e809b004c47e40498e0e004c00687eb135e012400281e3009a2aec01e91750d7a1a9c1fd8b2f111a002a026c00d00990126009804900e22eb2026c01300922eb40388013009a253400287eb135e01245d68625025a2cbc047800b0026047419c858914ee24f4874404d802607ac00287eb151a017c5974049802618dc5e04013819637ac0094041801604a400782330125004e04a800d0082004c3654041801a004c031403f80e22392009c013008202443b490930c6a0122009c041002602548354013801a01040f5810d01221da484980870c1601a44598095002602340ee8f2b1ed2096474e800b045a2abc7c18363007e2a62020c071014a01040ee8013001a023402880d9009901060388061021a0764006808d01ce0102030c013011a01c4020804d20a21da414390930e46018426e834b01622f743388ee1015e0e4c257803280c30034005807100c202340374049801a023404a8a130246012413f4069811201a404340a389b20392034c06904c2022405183fb015501a603480130c0a41440e540ab811202ea034c013015614d431084c90c7218d400980890c4202545d28069009a1da4849808d012a0124509917504fe2acc08b81228157004c29a80fb0c421814055801311de0fac1954089802614d474c8d6f018e00348c94013811a01040658013001a02240ec80d101cf01343b4909301ce029682880408027003406580d1002602346f580a481cf18e403340e1a312172c299839101d9034603880cb811a032c1fd80ba8197003407340bb8c16025460b40b7980a00ca04ac63501c201343b4909300a614fc04a80b712de02ec024917512c102ee05d80951362038429f80cb22590256006809501c2014c0aa40bb81c201343b48737020e14fc63a81d9225a02ea064c80b006500fe01f81c2815f00cc65784e913190296037800a809f)) (q (ReplayFast.packedGroup 6 0x40540118fd8802322cc01e80110016000c00285230086151c39f86c103d6000c000801d1ad200ec7c18109001e341c083401180a6002c16788b300b1002e0668001804a0044000800b059e1ffc0098049002a001404b800311de04cc0934013802e004c31b81750161004e05586890096038a000c0110016003400080d5059e04a43d480250ffe36d40099171026a00640ee8e1f1c7601f428b800505de3a64102814b1c5d0096006801111c900060068011101200040198013801a002c15f801111ca009402d80e5029e1afc37486b7225e1b0c6da87ff005e108c21385b7065e020400280370e2201240098175024500be0088a2f03262da40718171009600e2012c00d002223946da80f9005e0092019c2cf0015000600680111012004400c809d000100663ff84bb011e04d2008c3fb002201c400681eb0086002400c8c21026d0066005812900e2003400581eb0086049409c83531ef6362c0ca8f7e80230fec038800d001607ac021800500120afc09c83531d4245c409281291c6a362c7bd815500fe0654069400b801a002c00881ea8027012435e86e10b2601343ff40118022002c038803f0026006403d80f9215e02b400184170e210066038905101f202b415780028023002c00680450f5201c401f81d900661adc3ff8db508b612ec01e804f17ba00440718047031a1e246c68134802301c40068045007e002c0ec80330f5236d422d803d009e40842978b390006033c61484bb0ffe1adc85180350c6e02bc05880a50c0e011c08888af023e004401b8477118a0062027c7ff00923fe40268eac808b002c006801503d500fe006803f001a07ac005c00d00162394005804503ba1ffa022c03d1942011402784e10165013e022800b007a00346da84bb08b63a7c4998e33009e3ce40b58f0f102e1e640d08f731ed6145431880aa809f004c072805b033e0c1c7b94045801600f400680450ffe36d409a84bb08b6023c3814045802a002c09a8db5002e00f4002807d067a03547b682090626319c5fd400b801a01c4021804f0016072402a800b001a01c4021803d093a0fec089807f1c65002e027803d001a01c40218ca100123a7c002805f0e8e01940248137191e2464005813f06b63db2005c00d00e2010c00280a301da0564022800a80cb013c00680710086002402f87470802001413383fb1d89017e0068071008601560388005001203ac04f404f801a3864038800500be0fec328404d823a08a40c44047a25e100c0a18073011101164778393031a050c51187250dee0204075854c807338940018c610091002e002808120c61c3c35880031166003c0054037831a2f7201ac1c1223207740484033807a45d401a827e8033026475a4013802e004c051801300e200140b7803904e600740048019006e051432880bb0256096c20185f50d6e19248ce8525000600cc0244037801201c4002801d006e01f406840378012001400e81e3006e096c06c833d02bd00de00281e30012007401b827d0242373201bc33d04fa3cec35f86e9017d004e0098039003a05bc07c87ff097604d460d804f09d5004e01c801d0c4a05bc07c80b300b6004c0128f33005f064c01e8c78804b09cc6cf8037004a100c3ce8c790d361af48be802e802709cc0098044805f0cbc04082710326065c017800503ba05b4388814a808b011c04a4039801a189400e8051123238644728009025a0064762819d02a24392019d051055d00660be8018803b224400e800501d6007401980cd03d500ce0068033210a224400e800500d200b414e832f0072014402a91368073002400280430a9a1cf439f86e50d8200e44f2813b00fe308c0264039828a308c762402d8ffe04d401684bb0206371a019c4dd01ca1374448801d000a01a46dc81ad065e03541fd87ff11ca00b4711808d1e7900c6472808d19b900b647281e30ffd007e037804c803b00b4236849906a20074301802d0f0643e45f4817f0062189c20580b9014100760168be90f0643e41a8817f0062153c85c812f005a1e0c87c835117d205fc4488c010062189c085810f003a0ff40bf80151aa643e411980030a9e42e40ec8351083a02a48278185038e417c2ce803d0332035c166804900d6037c0d2801f008a401a00ec01d209e0642018ce990aa608cc29984350ada3b5c827810f032100b62d5807519d600b401e854f217201a401c80b2805b3a6403b802d093215d40388c8508e900b684280db018201d403480f519d60d240168d73006205a429e402d81ea15d4060807511220124016853310e60214019402d80ea036c6758349021e03d424c80c1081601940428bed08d200b440840659122012403a806901b633ac1a480f5023203dc24c85750c4a0304080840b006609bc7d6806508d211ac4e180030192063c036808300f224640bb804c81073b140bb814480f30e740478e6d1a8a0114733406d912221bc3ff403399d60d24448840b0f0a2144086806d00660e7406380790106023c737407580d210cc06180a70aaa01d42ec853301ba0a8447a40dda12e120a053c4df02fe029c06180db823601a40878c7681872244217856d086615540bf84df0186029e053802b805609bc82f81c70972354a061c4330aaa137c26e81d902fe135c06a80a703ca23943ff81350976024c04786bf0d2205cc0a180b58312) (q (ReplayFast.packedGroup 5 0x34014800303d6333c6d782070829000e0038001801e000426b800302f602ca001c0110812003c00180cb0be6002c028800109ae004c048812700e20014004800b0092149402188590301004e03880050016014400084d700123a7409391370092010c01e80128007000400784d70012002c0388005002a000c74e812700921494021803d002e067403f84291d89000e0078015001601c400884090012000c000801d003223bc0e580430726181400d80930d6e41cc77b84b500c6050c058401b8812021c076891901ce13c427a4019801e00540058071000a004420480090092010c00c808701da2464278814320d21c9437b80eb18e9006603880050a4a000400e801700a6054c0468748802f01c4002852501d6051a00acc7b000100460078001003a0184000801d00161d1c26b800900e200140f1801101f63a7409380f301fa0124009c10318550046000801d00161d1c038800503c6002438c86bd0dc2135c093804907f63234079400f8006002c000801d002221b474e800f0c0a072c024800501d623940bc80b4801f1ffc00180010022002c74e8013009223bc1c9818d001e102401188e4802700040058003002221b402180051d3a00f407580308023004400280eb001600440008015002e004c26f81270086012400287ff18ea1cfc35a86c100ce0064124808b0ac9006631b811c802b0044002800b0029004e0058011000a004c00ac0eb0059004e00880010016010c0f5801d000a137c00b812700421594078804921be319c04d8c571af602dc00d84bf033e080410d80308023000c0008e99003a04544328710801f000400e815a8007002c00081a30026003c851803d000610c40204003801600440388001001e004c0b38015007a30d48568025003a428c1ba80032162412c40b80c9033e007c167802a802b003c009800b0022015c013918910e62c24000400f802201c4000801d001e03fc67f400f8022000400a801d017a0dd40098071000645c40ad800f00161ffc47281dd003238da00fc001003a067c183800300020074103801f1ce239340fd805c803f000400e80c5003e003c0d8402b800200747f28e5b001e0312011c001003a067c25787250d7602340b240138016004c013802a8027002c00880010346008c1a88a670aa62aa4299823b040640e420a853b002500ae00880010016068c011801506a220ec8c48861170a464c85c802500260b3414140138022068c009402581ca00ac0bf401386d2000441d90f900e2004c0bf80b280270124000801d0025008e000883b14ce43e4038801d0aae15443ab80b7004e416c07480e10092004e0c7819f060e) (ReplayFast.packedGroup 0 0x82db0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35468 : (runProg 6 (evenMask 217) (s35468,get4 s35468 0) p35468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h88 h94 h96 h100 h104 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u104 (R u88 Z2914 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2920 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2923 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2924 88) 104) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s35468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4408,(R Z7813 u116 116),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5395,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),Z6052,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1322,(R Z5524 u100 100),Z1322,Z1322⟩,⟨Z2247,(R Z6300 u80 80),Z2247,Z2247⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩,⟨⟨Z493,Z4971,Z493,Z493⟩,⟨(R Z1577 u32 32),(R (R Z5701 u100 100) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2440,Z6592,Z2440,Z2440⟩,⟨Z3674,(R Z7297 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5266 u86 86),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1826,(R Z5816 u127 127),Z1826,Z1826⟩,⟨(R u20 Z2675 20),(R Z6783 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z4060,Z7548,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4510 u100 100) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z994 20),(R Z5419 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6116,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6933 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4674,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1367,Z5562,Z1367,Z1367⟩,⟨Z2280,Z6364,Z2280,Z2280⟩,⟨Z3505,Z7087,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z581 76),Z5015,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1694 65),(R Z5737 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6660,Z2507,Z2507⟩,⟨Z3733,Z7333,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R Z5296 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1888,Z5839,Z1888,Z1888⟩,⟨(R Z2770 u118 118),Z6815,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4115,Z7593,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R Z5463 u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2194,(R Z6176 u80 80),Z2194,Z2194⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1396 20),(R Z5654 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨Z3570,Z7145,Z3570,Z3570⟩⟩,⟨⟨Z606,(R Z5041 u127 127),Z606,Z606⟩,⟨Z1734,Z5766,Z1734,Z1734⟩,⟨Z2563,Z6721,Z2563,Z2563⟩,⟨Z3784,(R Z7413 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z825 1),Z5322,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,(R Z5871 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z6847 u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4279,(R Z7630 u116 116),Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5487 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,(R Z6234 u80 80),Z2228,Z2228⟩,⟨Z3373,Z7006,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4936 u86 86) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5676 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3632,Z7203,Z3632,Z3632⟩⟩,⟨⟨Z649,(R (R Z5207 u86 86) u127 127),Z649,Z649⟩,⟨Z1770,Z5791,Z1770,Z1770⟩,⟨Z2632,Z6754,Z2632,Z2632⟩,⟨Z3840,Z7498,Z3840,Z3840⟩⟩,⟨⟨(R u20 Z879 20),Z5371,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1992 7),Z6004,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4342,(R Z7746 u116 116),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4420 u127 127),(R Z7822 u119 119),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z5399,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2095 57),Z6072,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6901,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1339 u94 94),(R (R Z5531 u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2254,(R Z6320 u80 80),Z2254,Z2254⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),(R Z4992 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1582 96),Z5710,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2451 u127 127),Z6604,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3707,(R Z7303 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z705,(R (R Z5276 u86 86) u127 127),Z705,Z705⟩,⟨Z1833,Z5821,Z1833,Z1833⟩,⟨(R u20 Z2682 20),Z6796,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4082,Z7561,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5427,Z1032,Z1032⟩,⟨Z2169,Z6132,Z2169,Z2169⟩,⟨(R u126 Z3205 126),(R Z6939 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,Z5568,Z1376,Z1376⟩,⟨(R Z2289 u100 100),Z6376,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z588 76),Z5022,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),(R Z5742 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),(R Z6694 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3739,Z7355,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5302 u86 86) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5845,Z1897,Z1897⟩,⟨Z2839,Z6820,Z2839,Z2839⟩,⟨(R Z4120 u127 127),Z7599,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5471,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2207,Z6188,Z2207,Z2207⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4720 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1421 96),(R Z5661 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2345,Z6434,Z2345,Z2345⟩,⟨Z3579,Z7155,Z3579,Z3579⟩⟩,⟨⟨Z620,Z5049,Z620,Z620⟩,⟨Z1746,Z5770,Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z6732,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3801,(R Z7428 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z845 65),Z5333,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5964,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6857,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4295,Z7654,Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4622,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6248,Z2234,Z2234⟩,⟨Z3382,(R Z7020 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z473,Z4947,Z473,Z473⟩,⟨Z1490,(R Z5683 u100 100),Z1490,Z1490⟩,⟨Z2404,Z6536,Z2404,Z2404⟩,⟨Z3645,Z7220,Z3645,Z3645⟩⟩,⟨⟨Z653,(R (R Z5221 u86 86) u127 127),Z653,Z653⟩,⟨Z1790,Z5796,Z1790,Z1790⟩,⟨Z2655,Z6760,Z2655,Z2655⟩,⟨Z3859,Z7506,Z3859,Z3859⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5375,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R (R Z6883 u116 116) u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4352,(R Z7753 u119 119),Z4352,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4486 u100 100),(R (R Z7832 u116 116) u119 119),(R u1 Z17 1)⟩,⟨(R u20 Z978 20),Z5406,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u121 Z2119 121),Z6090,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3089 64),Z6920,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z268,Z4660,Z268,Z268⟩,⟨Z1347,(R Z5541 u127 127),Z1347,Z1347⟩,⟨(R Z2265 u12 12),(R Z6340 u80 80),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3456,(R Z7069 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z529 76),(R Z4996 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5723,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u64 Z2460 64),(R Z6628 u119 119),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3713,Z7314,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z714 7),(R Z5283 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1842,(R Z5827 u127 127),Z1842,Z1842⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6804 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4092,Z7568,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4535,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z5445 u100 100),Z1046,Z1046⟩,⟨Z2177,Z6144,Z2177,Z2177⟩,⟨(R u64 Z3221 64),Z6947,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z4702,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1386,Z5575,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6392,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z7114,Z3531,Z3531⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5031,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1714,(R Z5749 u127 127),Z1714,Z1714⟩,⟨(R u121 Z2541 121),(R Z6704 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,Z7370,Z3756,Z3756⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5309 u86 86) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1905,(R Z5852 u127 127),Z1905,Z1905⟩,⟨(R u57 Z2939 57),(R Z6827 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4246 u86 86),Z7612,(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4586 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5477,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2215,Z6204,Z2215,Z2215⟩,⟨Z3339,Z6972,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R Z4921 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z5666 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2380 126),(R Z6442 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R Z7168 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z628,(R Z5056 u127 127),Z628,Z628⟩,⟨Z1758,(R Z5778 u127 127),Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u118 118),Z6740,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3809,(R (R Z7451 u80 80) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z853 65),(R Z5353 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z5976,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6862 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4308,Z7675,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4630,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u121 Z1280 121),Z5499,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z6266,Z2238,Z2238⟩,⟨Z3388,Z7031,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z479 76),(R Z4954 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1498 u94 94),(R Z5688 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2413,(R Z6562 u116 116),Z2413,Z2413⟩,⟨Z3653,Z7251,Z3653,Z3653⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5248 u86 86) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1813 u100 100),(R Z5801 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6766,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,⟨Z3864,Z7525,Z3864,Z3864⟩⟩,⟨⟨(R Z915 u86 86),Z5383,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6887,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4364,(R (R Z7768 u116 116) u119 119),Z4364,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4496 u100 100),(R (R Z7851 u116 116) u119 119),(R u65 Z21 65)⟩,⟨(R u20 Z985 20),(R Z5411 u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6925,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z4668,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,Z5553,Z1359,Z1359⟩,⟨(R u76 Z2272 76),Z6352,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3471,(R Z7076 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z574 76),Z5005,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1666 1),(R Z5731 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),Z6644,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3725,Z7324,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z722 7),(R Z5290 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1876,Z5833,Z1876,Z1876⟩,⟨Z2764,Z6810,Z2764,Z2764⟩,⟨Z4102,Z7588,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4552 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5452 u100 100),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2186,(R Z6162 u116 116),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6953,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z387,(R Z4707 u127 127),Z387,Z387⟩,⟨Z1391,(R Z5580 u127 127),Z1391,Z1391⟩,⟨Z2325,Z6410,Z2325,Z2325⟩,⟨Z3564,Z7131,Z3564,Z3564⟩⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨Z1724,Z5757,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7401 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z811,Z5318,Z811,Z811⟩,⟨Z1921,(R Z5859 u127 127),Z1921,Z1921⟩,⟨(R u57 Z2946 57),Z6842,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4251 u86 86) u127 127),(R Z7617 u119 119),(R (R Z4251 u86 86) u127 127),(R (R Z4251 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨Z3353,Z6995,Z3353,Z3353⟩⟩,⟨⟨Z457,(R Z4930 u86 86),Z457,Z457⟩,⟨(R u76 Z1436 76),(R Z5672 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2388 126),Z6460,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z7174,Z3609,Z3609⟩⟩,⟨⟨Z641,(R Z5201 u86 86),Z641,Z641⟩,⟨(R Z1762 u100 100),Z5784,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3830,Z7489,Z3830,Z3830⟩⟩,⟨⟨Z864,(R Z5361 u100 100),Z864,Z864⟩,⟨Z1968,Z5996,Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z6867 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4313,(R Z7685 u116 116),Z4313,Z4313⟩⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5505 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2242,(R Z6288 u116 116),Z2242,Z2242⟩,⟨Z3422,Z7047,Z3422,Z3422⟩⟩,⟨⟨Z483,Z4961,Z483,Z483⟩,⟨Z1565,(R Z5693 u100 100),Z1565,Z1565⟩,⟨Z2428,Z6576,Z2428,Z2428⟩,⟨Z3663,(R Z7276 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z685,(R (R Z5253 u86 86) u100 100),Z685,Z685⟩,⟨Z1817,Z5809,Z1817,Z1817⟩,⟨Z2668,Z6773,Z2668,Z2668⟩,⟨Z3881,Z7540,Z3881,Z3881⟩⟩,⟨⟨(R u20 Z922 20),Z5390,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6040,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4383,Z7800,Z4383,Z4383⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R Z7815 u116 116),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5396 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6056,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z6898,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4647 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1328,(R Z5526 u100 100),Z1328,Z1328⟩,⟨Z2248,(R Z6304 u80 80),Z2248,Z2248⟩,⟨Z3441,Z7056,Z3441,Z3441⟩⟩,⟨⟨(R Z514 u12 12),Z4975,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1578 u32 32),(R Z5703 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2448 u127 127),(R Z6596 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3675,(R Z7298 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5267 u86 86) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1827,Z5817,Z1827,Z1827⟩,⟨(R u20 Z2676 20),(R Z6786 u80 80),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4064,(R Z7550 u116 116),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4511 u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5423,Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),Z6118,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6934 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4676,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,Z5564,Z1369,Z1369⟩,⟨(R u76 Z2281 76),Z6368,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3512,Z7089,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z582 76),Z5019,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6664,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z7337,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5297 u86 86) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨Z2836,(R Z6816 u116 116),Z2836,Z2836⟩,⟨Z4116,Z7594,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5465,Z1082,Z1082⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨Z3320,Z6962,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4717 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,(R Z5656 u100 100),Z1398,Z1398⟩,⟨Z2339,Z6424,Z2339,Z2339⟩,⟨Z3572,Z7148,Z3572,Z3572⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨Z1735,(R Z5767 u127 127),Z1735,Z1735⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3786,(R Z7416 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z827 1),Z5323,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5954,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6850,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4284,(R (R Z7632 u116 116) u119 119),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1268 121),Z5488,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R Z6236 u80 80),Z2230,Z2230⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z469 76),Z4941,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5678 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3633,Z7209,Z3633,Z3633⟩⟩,⟨⟨Z650,(R Z5215 u86 86),Z650,Z650⟩,⟨Z1773,Z5792,Z1773,Z1773⟩,⟨Z2635,Z6756,Z2635,Z2635⟩,⟨Z3841,(R Z7499 u116 116),Z3841,Z3841⟩⟩,⟨⟨Z882,(R Z5372 u127 127),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6878,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4343,Z7750,Z4343,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4470 u100 100),Z7827,(R u1 Z14 1)⟩,⟨(R u20 Z972 20),Z5401,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u121 Z2112 121),Z6074,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩,⟨⟨Z247,Z4654,Z247,Z247⟩,⟨(R Z1340 u94 94),Z5534,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2256,(R Z6324 u80 80),Z2256,Z2256⟩,⟨Z3451,Z7064,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z523 76),(R Z4993 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u96 Z1585 96),Z5712,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2452 u127 127),Z6614,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3708,Z7307,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),(R Z5277 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R Z5822 u127 127),Z1834,Z1834⟩,⟨(R u20 Z2686 20),Z6798,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4086,(R Z7562 u116 116),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z5429,Z1038,Z1038⟩,⟨Z2171,Z6134,Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6940 u80 80),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4691 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,Z5570,Z1379,Z1379⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),Z5027,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R Z6696 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3741,Z7356,Z3741,Z3741⟩⟩,⟨⟨(R Z754 u80 80),(R Z5305 u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1899,(R Z5846 u127 127),Z1899,Z1899⟩,⟨Z2840,Z6821,Z2840,Z2840⟩,⟨(R Z4224 u86 86),Z7605,(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4582,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5472 u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2210,Z6196,Z2210,Z2210⟩,⟨Z3324,Z6967,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R Z4730 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1423 76),(R (R Z5662 u100 100) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2346,Z6436,Z2346,Z2346⟩,⟨Z3589,(R Z7156 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z621,(R Z5050 u127 127),Z621,Z621⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6733 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,(R Z7444 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),Z5336,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1951 104),Z5968,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4296,Z7661,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5493 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨Z3384,(R Z7021 u119 119),Z3384,Z3384⟩⟩,⟨⟨Z476,Z4950,Z476,Z476⟩,⟨(R Z1495 u94 94),(R Z5685 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2406,Z6544,Z2406,Z2406⟩,⟨Z3647,Z7221,Z3647,Z3647⟩⟩,⟨⟨Z654,(R Z5231 u86 86),Z654,Z654⟩,⟨Z1791,Z5797,Z1791,Z1791⟩,⟨Z2659,(R Z6762 u116 116),Z2659,Z2659⟩,⟨Z3860,Z7522,Z3860,Z3860⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5380,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6022 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4354,(R Z7757 u116 116),Z4354,Z4354⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4487 u100 100),(R Z7838 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),(R Z5407 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u121 Z2121 121),Z6092,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3091,Z6922,Z3091,Z3091⟩⟩,⟨⟨Z269,Z4665,Z269,Z269⟩,⟨Z1349,Z5547,Z1349,Z1349⟩,⟨(R Z2267 u12 12),(R (R Z6342 u80 80) u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3458,(R Z7070 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z535,(R Z4998 u100 100),Z535,Z535⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5724 u127 127),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2461,Z6632,Z2461,Z2461⟩,⟨Z3715,Z7317,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5284 u86 86) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6806,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4095,Z7571,Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z35,Z4546,Z35,Z35⟩,⟨Z1047,(R Z5446 u100 100),Z1047,Z1047⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨Z3231,Z6949,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5576 u127 127),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6394 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3533,(R Z7116 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z596 76),Z5032,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1715,(R Z5752 u127 127),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z6708 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7386 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5312 u86 86) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R u57 Z2940 57),(R Z6828 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4247 u86 86),Z7614,(R Z4247 u86 86),(R Z4247 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4587 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5479,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4922 u86 86),Z436,Z436⟩,⟨(R u76 Z1430 76),(R Z5668 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2382 126),(R Z6444 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,(R Z7170 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z629,(R (R Z5196 u86 86) u100 100),Z629,Z629⟩,⟨(R Z1759 u100 100),Z5779,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6741,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3822,(R Z7455 u80 80),Z3822,Z3822⟩⟩,⟨⟨(R u65 Z854 65),(R Z5354 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1961 104),Z5980,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2959 121),Z6863,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4310 u127 127),(R Z7676 u116 116),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4631,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3412,(R Z7032 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z480 76),Z4955,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1499,(R Z5689 u100 100),Z1499,Z1499⟩,⟨Z2423,(R Z6564 u116 116),Z2423,Z2423⟩,⟨Z3656,(R Z7255 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5249 u86 86) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1814 u100 100),Z5805,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2663 u116 116),Z6767,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3866,Z7528,Z3866,Z3866⟩⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z5386,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R u71 Z2018 71),Z6032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z6888,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4366 u127 127),Z7773,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4506 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),Z5413,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2128 121),Z6106,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6926,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4670 u127 127),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨Z2274,Z6354,Z2274,Z2274⟩,⟨Z3472,(R Z7078 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z575 76),Z5010,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),(R Z6646 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3727,Z7325,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5291 u86 86) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1877,(R Z5834 u127 127),Z1877,Z1877⟩,⟨(R (R Z2766 u118 118) u119 119),Z6811,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z4103,Z7589,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4554,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5453 u100 100) u127 127),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2187,(R Z6164 u116 116),Z2187,Z2187⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6955,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4708 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5582,Z1392,Z1392⟩,⟨Z2330,Z6412,Z2330,Z2330⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩,⟨⟨Z602,Z5037,Z602,Z602⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,(R Z7404 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),Z5319,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,(R Z5862 u127 127),Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z6844,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4252 u86 86) u127 127),(R Z7621 u116 116),(R (R Z4252 u86 86) u127 127),(R (R Z4252 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z5483,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R Z6226 u116 116),Z2223,Z2223⟩,⟨Z3355,Z6998,Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z4931 u86 86),Z459,Z459⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5673 u100 100),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2390 126),Z6464,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z7182,Z3610,Z3610⟩⟩,⟨⟨Z644,(R Z5202 u86 86),Z644,Z644⟩,⟨Z1763,(R Z5785 u127 127),Z1763,Z1763⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩,⟨Z3833,Z7491,Z3833,Z3833⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5362 u100 100) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1975 u118 118),Z5998,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6868 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4316,Z7741,Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u58 58),(R Z5508 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2243,(R Z6292 u119 119),Z2243,Z2243⟩,⟨Z3424,(R Z7051 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z484,Z4962,Z484,Z484⟩,⟨Z1566,(R Z5696 u100 100),Z1566,Z1566⟩,⟨Z2432,Z6578,Z2432,Z2432⟩,⟨Z3665,(R Z7293 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z687,(R (R Z5256 u86 86) u100 100),Z687,Z687⟩,⟨Z1820,(R Z5810 u127 127),Z1820,Z1820⟩,⟨Z2669,Z6775,Z2669,Z2669⟩,⟨Z3887,Z7542,Z3887,Z3887⟩⟩,⟨⟨(R u20 Z926 20),Z5391,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6044 u80 80),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4387,(R Z7801 u116 116),Z4387,Z4387⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R (R Z7817 u116 116) u119 119),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5397,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2091 57),Z6064,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z6899 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1336 u94 94),(R Z5527 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2250,(R Z6312 u80 80),Z2250,Z2250⟩,⟨Z3443,Z7058,Z3443,Z3443⟩⟩,⟨⟨(R Z515 u12 12),Z4977,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1579,(R (R Z5704 u100 100) u127 127),Z1579,Z1579⟩,⟨Z2449,(R Z6600 u119 119),Z2449,Z2449⟩,⟨Z3677,(R Z7300 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z703 u94 94),(R Z5270 u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨Z2680,(R Z6787 u80 80),Z2680,Z2680⟩,⟨Z4068,Z7554,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4512 u100 100) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5424,Z1025,Z1025⟩,⟨(R (R Z2161 u46 46) u58 58),Z6120,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6936 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5565 u127 127),Z1372,Z1372⟩,⟨(R u76 Z2284 76),Z6370,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3515,Z7097,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z586 76),(R Z5020 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z6672 u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z7353,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R Z5299 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,(R Z5842 u127 127),Z1894,Z1894⟩,⟨Z2837,(R Z6817 u119 119),Z2837,Z2837⟩,⟨(R Z4118 u127 127),(R Z7595 u116 116),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5466,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨Z3321,Z6963,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4718 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1403 20),(R Z5657 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨Z3574,(R Z7150 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z615,(R Z5046 u127 127),Z615,Z615⟩,⟨Z1743,Z5768,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z6725,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3789,(R Z7417 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),Z5325,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5956,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6855 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4288,Z7646,Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4618 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1270 121),Z5489,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,Z6240,Z2232,Z2232⟩,⟨Z3376,(R Z7014 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z470 76),Z4945,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5679 u100 100) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z6488 u116 116),Z2402,Z2402⟩,⟨Z3642,Z7212,Z3642,Z3642⟩⟩,⟨⟨Z651,(R Z5218 u86 86),Z651,Z651⟩,⟨Z1787,Z5794,Z1787,Z1787⟩,⟨Z2637,Z6757,Z2637,Z2637⟩,⟨Z3854,Z7502,Z3854,Z3854⟩⟩,⟨⟨Z899,Z5373,Z899,Z899⟩,⟨(R u7 Z1995 7),Z6014,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6879 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4344,Z7751,Z4344,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4478 u100 100),(R Z7828 u116 116),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R Z5402 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2115 121),Z6076,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3077 64),Z6918,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z259,Z4655,Z259,Z259⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨Z2259,(R Z6326 u80 80),Z2259,Z2259⟩,⟨Z3454,(R Z7067 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z525 76),(R Z4994 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1591,Z5715,Z1591,Z1591⟩,⟨(R Z2453 u127 127),Z6620,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3710,Z7308,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z710 7),(R Z5278 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,Z5823,Z1838,Z1838⟩,⟨Z2719,Z6799,Z2719,Z2719⟩,⟨Z4087,(R Z7564 u116 116),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z5430 u127 127),Z1041,Z1041⟩,⟨Z2173,Z6136,Z2173,Z2173⟩,⟨(R u64 Z3219 64),(R Z6942 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4692 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z5571 u127 127),Z1384,Z1384⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,⟨Z3524,Z7108,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5028 u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1704 65),(R Z5746 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6700 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3752,(R Z7360 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z773,(R (R Z5306 u86 86) u127 127),Z773,Z773⟩,⟨Z1900,Z5848,Z1900,Z1900⟩,⟨Z2842,Z6822,Z2842,Z2842⟩,⟨(R Z4232 u86 86),Z7609,(R Z4232 u86 86),(R Z4232 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4583,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5473,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨Z3325,Z6968,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4731 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1424,(R Z5663 u100 100),Z1424,Z1424⟩,⟨Z2347,Z6438,Z2347,Z2347⟩,⟨Z3591,(R Z7161 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z623,Z5052,Z623,Z623⟩,⟨Z1756,(R Z5773 u127 127),Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),Z6735,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3806,(R Z7446 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),Z5338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1952 104),(R Z5972 u80 80),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4306,(R Z7665 u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),Z5497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨Z3385,Z7023,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z477 76),(R Z4951 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1496 u94 94),(R (R Z5686 u100 100) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2407,Z6548,Z2407,Z2407⟩,⟨Z3649,(R Z7225 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z5233 u86 86),Z657,Z657⟩,⟨Z1805,Z5798,Z1805,Z1805⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6764 u80 80),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3861,Z7523,Z3861,Z3861⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5381 u127 127),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6024 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3021 57),Z6885,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4356,(R Z7764 u116 116),Z4356,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4490 u100 100),(R Z7840 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),Z5408,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2123 121),(R Z6094 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3095 u58 58),Z6923,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z291,Z4666,Z291,Z291⟩,⟨Z1352,Z5549,Z1352,Z1352⟩,⟨Z2269,(R (R Z6344 u80 80) u116 116),Z2269,Z2269⟩,⟨Z3469,(R Z7072 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z538,(R Z5000 u100 100),Z538,Z538⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨(R u64 Z2464 64),Z6638,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z719 7),(R Z5285 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),Z6808,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4096,Z7572,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5447 u100 100),Z1049,Z1049⟩,⟨Z2183,Z6158,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6951,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,Z5577,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6400 u119 119),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z7129,Z3534,Z3534⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5034,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1717,Z5754,Z1717,Z1717⟩,⟨(R u121 Z2544 121),(R (R Z6710 u116 116) u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3775,(R Z7393 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5315 u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6840,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4248 u86 86),Z7615,(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4588 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5480 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,Z6208,Z2220,Z2220⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4928 u86 86),Z440,Z440⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5670 u100 100),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2384 126),(R Z6448 u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,(R (R Z7172 u116 116) u119 119),Z3596,Z3596⟩⟩,⟨⟨Z631,(R Z5197 u86 86),Z631,Z631⟩,⟨(R Z1760 u100 100),Z5781,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2611 u118 118),Z6742,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3823,(R (R Z7466 u80 80) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z856 65),(R Z5356 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1963 104),Z5984,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2960 121),Z6865,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4311 u127 127),Z7682,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4632,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1302,(R Z5502 u127 127),Z1302,Z1302⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨Z3413,(R (R Z7036 u116 116) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z481 76),Z4958,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,(R Z5691 u100 100),Z1553,Z1553⟩,⟨Z2425,(R Z6568 u119 119),Z2425,Z2425⟩,⟨Z3658,(R Z7270 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5251 u86 86) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),(R Z5806 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6770,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,⟨Z3868,(R Z7529 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z917,Z5388,Z917,Z917⟩,⟨(R u71 Z2021 71),Z6036,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6889,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4368 u127 127),(R Z7785 u116 116),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4507 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R Z5414 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6928,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4671 u127 127),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1364,(R Z5558 u127 127),Z1364,Z1364⟩,⟨(R u76 Z2275 76),Z6356,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3501,(R (R Z7081 u80 80) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z576 76),(R Z5011 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),Z5734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2491 104),(R Z6648 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3729,Z7326,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z725 7),(R Z5292 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5837 u127 127),Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u119 119),Z6812,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z4108,Z7590,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4555,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u86 86) u87 87),Z5457,(R (R Z1073 u86 86) u87 87),(R (R Z1073 u86 86) u87 87)⟩,⟨Z2188,(R Z6168 u119 119),Z2188,Z2188⟩,⟨Z3317,(R Z6957 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),Z4714,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5583 u127 127),Z1393,Z1393⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3568,(R Z7135 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z603,Z5038,Z603,Z603⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z6716 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3782,(R Z7405 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z817 1),Z5320,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6845,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4267 u100 100),(R Z7622 u119 119),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨Z88,Z4596,Z88,Z88⟩,⟨(R u57 Z1242 57),Z5484,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z6228 u116 116),Z2224,Z2224⟩,⟨Z3359,(R Z6999 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z461 u12 12),(R Z4933 u86 86),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1447,(R Z5674 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6468,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7196 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z646,(R Z5204 u86 86),Z646,Z646⟩,⟨(R Z1764 u100 100),(R Z5788 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2620,Z6751,Z2620,Z2620⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩,⟨⟨(R u20 Z875 20),Z5366,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6870,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4332,Z7744,Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5521 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,(R Z6294 u80 80),Z2244,Z2244⟩,⟨Z3425,(R Z7053 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z485,Z4964,Z485,Z485⟩,⟨(R Z1574 u32 32),(R (R Z5697 u100 100) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2434,Z6580,Z2434,Z2434⟩,⟨Z3666,(R Z7294 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z696,(R (R (R Z5257 u86 86) u100 100) u127 127),Z696,Z696⟩,⟨Z1821,Z5812,Z1821,Z1821⟩,⟨(R u20 Z2670 20),(R Z6777 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3898,Z7543,Z3898,Z3898⟩⟩,⟨⟨Z943,Z5392,Z943,Z943⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6046,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4392,(R Z7806 u116 116),Z4392,Z4392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4419 u127 127),(R Z7821 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5398,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),(R Z6900 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4650,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1337 u94 94),(R Z5530 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2253,(R Z6316 u80 80),Z2253,Z2253⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩,⟨⟨Z519,(R Z4978 u127 127),Z519,Z519⟩,⟨(R u96 Z1580 96),(R (R Z5707 u100 100) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2450 u127 127),Z6602,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3679,(R Z7301 u80 80),Z3679,Z3679⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5275 u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1832,Z5819,Z1832,Z1832⟩,⟨(R u20 Z2681 20),Z6793,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z4076 u100 100),(R Z7555 u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4514,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,Z5426,Z1027,Z1027⟩,⟨(R (R Z2162 u46 46) u58 58),Z6124,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6937 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,Z5567,Z1375,Z1375⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,Z7100,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z587 76),Z5021,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6692,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,Z7354,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),(R Z5301 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1895,Z5843,Z1895,Z1895⟩,⟨Z2838,Z6819,Z2838,Z2838⟩,⟨(R Z4119 u127 127),(R Z7596 u119 119),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4571,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1099 u24 24) u54 54),Z5469,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2206,Z6184,Z2206,Z2206⟩,⟨Z3322,Z6964,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4719 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1409 20),(R Z5658 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨Z3575,Z7154,Z3575,Z3575⟩⟩,⟨⟨Z618,Z5047,Z618,Z618⟩,⟨Z1744,Z5769,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6731,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3792,(R (R Z7421 u80 80) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z843 65),(R Z5326 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5962,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6856,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4292,(R Z7650 u116 116),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4620 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1271 121),Z5490,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6244,Z2233,Z2233⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩,⟨⟨Z472,Z4946,Z472,Z472⟩,⟨Z1487,(R Z5680 u100 100),Z1487,Z1487⟩,⟨Z2403,(R Z6492 u119 119),Z2403,Z2403⟩,⟨Z3644,Z7217,Z3644,Z3644⟩⟩,⟨⟨Z652,(R Z5220 u86 86),Z652,Z652⟩,⟨Z1788,(R Z5795 u127 127),Z1788,Z1788⟩,⟨Z2638,Z6758,Z2638,Z2638⟩,⟨Z3858,Z7503,Z3858,Z3858⟩⟩,⟨⟨Z910,Z5374,Z910,Z910⟩,⟨(R u7 Z1996 7),Z6016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6881 u116 116),Z3018,Z3018⟩,⟨Z4348,(R Z7752 u116 116),Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4484 u100 100),(R Z7830 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z974 20),Z5404,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z6919,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z267,Z4659,Z267,Z267⟩,⟨Z1346,Z5540,Z1346,Z1346⟩,⟨(R Z2264 u12 12),(R Z6328 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3455,(R Z7068 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z526 76),(R Z4995 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5716 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2454,(R Z6622 u116 116),Z2454,Z2454⟩,⟨Z3712,Z7310,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z713 7),(R Z5281 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1839 u40 40),Z5826,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2735,Z6803,Z2735,Z2735⟩,⟨Z4090,(R (R Z7566 u116 116) u119 119),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4530,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5444 u100 100),Z1044,Z1044⟩,⟨Z2175,Z6142,Z2175,Z2175⟩,⟨(R u64 Z3220 64),Z6946,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4696,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,Z5572,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z6390,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3530,Z7112,Z3530,Z3530⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5029,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z6702 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,Z7364,Z3754,Z3754⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5308 u86 86),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1903,(R Z5849 u127 127),Z1903,Z1903⟩,⟨Z2851,Z6823,Z2851,Z2851⟩,⟨(R Z4236 u86 86),(R Z7610 u116 116),(R Z4236 u86 86),(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4584,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5474,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨Z3326,(R Z6969 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4732 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5665 u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 Z2377 126),Z6440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩,⟨⟨Z625,(R Z5053 u127 127),Z625,Z625⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨Z2596,Z6738,Z2596,Z2596⟩,⟨Z3808,(R Z7447 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z851 65),(R Z5339 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1954 104),Z5974,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4307,(R Z7671 u116 116),Z4307,Z4307⟩⟩⟩,⟨⟨⟨Z141,Z4628,Z141,Z141⟩,⟨(R u121 Z1279 121),(R Z5498 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z6264,Z2237,Z2237⟩,⟨Z3386,(R Z7025 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z478 76),Z4952,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1497 u94 94),(R Z5687 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2412,Z6560,Z2412,Z2412⟩,⟨Z3651,Z7232,Z3651,Z3651⟩⟩,⟨⟨Z663,(R (R Z5234 u86 86) u127 127),Z663,Z663⟩,⟨Z1808,Z5800,Z1808,Z1808⟩,⟨(R (R Z2661 u116 116) u119 119),Z6765,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3862,Z7524,Z3862,Z3862⟩⟩,⟨⟨(R Z914 u84 84),Z5382,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6028 u119 119),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3022 57),(R Z6886 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4362,(R Z7766 u116 116),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4495 u100 100),(R Z7849 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),Z5410,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u121 Z2125 121),(R Z6100 u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3107,Z6924,Z3107,Z3107⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4667,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1358,(R Z5550 u127 127),Z1358,Z1358⟩,⟨Z2271,(R (R Z6348 u80 80) u119 119),Z2271,Z2271⟩,⟨Z3470,(R Z7073 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z545,(R (R Z5001 u100 100) u127 127),Z545,Z545⟩,⟨(R u1 Z1663 1),Z5730,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),Z6640,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3719,Z7322,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z720 7),(R Z5288 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1874,(R Z5831 u127 127),Z1874,Z1874⟩,⟨(R Z2745 u61 61),Z6809,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4098,(R Z7576 u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4550 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z5448 u100 100),Z1067,Z1067⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6952,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4706 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z5579,Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z6404,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,Z7130,Z3563,Z3563⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5035 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1723,Z5755,Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R (R Z6712 u116 116) u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R Z7399 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5317,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1920,Z5858,Z1920,Z1920⟩,⟨(R u57 Z2945 57),Z6841,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4250 u86 86) u127 127),(R Z7616 u116 116),(R (R Z4250 u86 86) u127 127),(R (R Z4250 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4590,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),Z5481,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2221,Z6212,Z2221,Z2221⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩,⟨⟨Z446,(R Z4929 u86 86),Z446,Z446⟩,⟨(R u96 Z1433 96),(R (R Z5671 u100 100) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2386 126),Z6456,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,(R Z7173 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z635,(R Z5200 u86 86),Z635,Z635⟩,⟨(R Z1761 u100 100),(R Z5782 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6744,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3824,(R (R Z7484 u80 80) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z859,(R Z5357 u100 100),Z859,Z859⟩,⟨(R u104 Z1965 104),Z5992,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4312 u127 127),(R Z7683 u116 116),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4633,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5504,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨Z3415,Z7037,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z482 76),Z4959,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1564,(R (R Z5692 u100 100) u127 127),Z1564,Z1564⟩,⟨Z2427,Z6572,Z2427,Z2427⟩,⟨Z3661,Z7275,Z3661,Z3661⟩⟩,⟨⟨Z683,(R (R Z5252 u86 86) u100 100),Z683,Z683⟩,⟨(R Z1816 u100 100),Z5807,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2665 u119 119),Z6772,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3875,Z7533,Z3875,Z3875⟩⟩,⟨⟨(R u20 Z919 20),(R Z5389 u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6038,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3032 57),Z6891,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4375 u100 100),Z7799,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4508 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z5417 u127 127),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2151,(R Z6112 u80 80),Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6932 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4672 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1365,Z5561,Z1365,Z1365⟩,⟨(R u76 Z2278 76),Z6362,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3503,Z7085,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z580 76),Z5014,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6652 u119 119),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3732,(R Z7331 u119 119),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z742 71),(R Z5294 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,Z5838,Z1885,Z1885⟩,⟨(R (R Z2769 u118 118) u119 119),Z6814,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z4114,Z7591,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4556,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),Z5462,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨Z3318,Z6959,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z5586 u127 127),Z1394,Z1394⟩,⟨Z2334,Z6420,Z2334,Z2334⟩,⟨Z3569,Z7139,Z3569,Z3569⟩⟩,⟨⟨Z605,Z5040,Z605,Z605⟩,⟨Z1730,Z5761,Z1730,Z1730⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3783,(R Z7411 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z823 1),Z5321,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z5868 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6846 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4275,(R Z7628 u116 116),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),Z5486,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R Z6232 u119 119),Z2226,Z2226⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨(R Z462 u12 12),(R Z4935 u86 86),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,(R Z5675 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R (R Z7200 u80 80) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z647,(R Z5206 u86 86),Z647,Z647⟩,⟨Z1765,Z5789,Z1765,Z1765⟩,⟨Z2623,Z6752,Z2623,Z2623⟩,⟨Z3837,Z7495,Z3837,Z3837⟩⟩,⟨⟨(R u20 Z877 20),Z5369,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1990 7),Z6002,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6871,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4340,Z7745,Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5523 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2245,(R Z6296 u80 80),Z2245,Z2245⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩,⟨⟨Z491,(R Z4965 u127 127),Z491,Z491⟩,⟨(R Z1576 u32 32),(R Z5700 u100 100),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2438,Z6588,Z2438,Z2438⟩,⟨Z3671,(R Z7295 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5261 u86 86),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1822,(R Z5813 u127 127),Z1822,Z1822⟩,⟨Z2674,(R Z6781 u80 80),Z2674,Z2674⟩,⟨Z3899,(R Z7544 u116 116),Z3899,Z3899⟩⟩,⟨⟨Z958,Z5393,Z958,Z958⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4404,Z7812,Z4404,Z4404⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35468 ok35468)
